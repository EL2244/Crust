//! One party's directory: its configuration, keys and presignatures.

use crate::backend::SECURITY_LEVELS;
use crate::options::Options;
use crate::report::Report;
use crate::reuse::{self, RULES, Rule};
use crate::store::FileStore;
use crate::{Backend, Result};
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::net::{SocketAddr, TcpListener};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::time::Instant;
use tf_mpc::{Abb, Security};
use tf_net::Net;
use tf_net::meter::{Cost, process_cpu_time};
use tf_tcp::Profile;
use tf_threshold::{KeyShare, MAX_PARTIES, PartyId, PartySet, keygen};

pub struct Home {
    directory: PathBuf,
    pub me: PartyId,
    addresses: Vec<SocketAddr>,
    /// Old holders that take part in a resharing and then leave. They are numbered after the new parties.
    guests: Vec<SocketAddr>,
    /// The names of the parties and then of the guests.
    names: Vec<String>,
    /// The backend that [`fit_backend`](Self::fit_backend) picked. Commands that run no MPC have none.
    backend: Option<Backend>,
    /// The backend that the configuration names, if it names one.
    preferred: Option<Backend>,
    pub security: Security,
    reuse_rule: Option<Rule>,
    pub network: Profile,
    pub report: Report,
    /// Bound by the first session and kept, so that a peer that is a session ahead can already call.
    listener: Option<TcpListener>,
}

/// A guest, written `NAME@IP:PORT`.
struct Guest {
    name: String,
    address: SocketAddr,
}

impl std::str::FromStr for Guest {
    type Err = Box<dyn std::error::Error>;

    fn from_str(text: &str) -> Result<Self> {
        let (name, address) = text.rsplit_once('@').ok_or("a guest needs a name")?;
        Ok(Self { name: name.into(), address: address.parse()? })
    }
}

impl Home {
    /// Reads the options `--home` and `--report`, and the configuration file.
    pub fn open(options: &mut Options) -> Result<Self> {
        Self::new(options.required("home")?, options.optional("report")?, Vec::new())
    }

    /// Like [`open`](Self::open), and also reads `--guests`. This party may be one of them.
    pub fn open_with_guests(options: &mut Options) -> Result<Self> {
        Self::new(options.required("home")?, options.optional("report")?, options.optional_list("guests")?)
    }

    /// A further directory of this party, for which no costs are reported.
    pub fn at(directory: PathBuf) -> Result<Self> {
        Self::new(directory, None, Vec::new())
    }

    fn new(directory: PathBuf, report: Option<PathBuf>, guests: Vec<Guest>) -> Result<Self> {
        let mut config = Options::from_text(&String::from_utf8(read(&directory.join("config"))?)?)?;
        let addresses: Vec<SocketAddr> = config.list("addresses")?;
        let mut names: Vec<String> = config.list("members")?;
        if names.len() != addresses.len() {
            return Err("members must have one name for each address".into());
        }
        names.extend(guests.iter().map(|guest| guest.name.clone()));
        if names.iter().enumerate().any(|(i, name)| name.is_empty() || names[..i].contains(name)) {
            return Err("every member and guest needs a name of its own".into());
        }
        let home = Self {
            directory,
            me: config.required("party")?,
            addresses,
            guests: guests.iter().map(|guest| guest.address).collect(),
            names,
            backend: None,
            preferred: config.optional("backend")?,
            security: config.choice("security", SECURITY_LEVELS)?.unwrap_or(Security::Malicious128),
            reuse_rule: config.choice("reuse-rule", RULES)?,
            network: config.optional("network")?.unwrap_or_default(),
            report: Report::open(report)?,
            listener: None,
        };
        config.finish()?;
        if home.addresses.len() + home.guests.len() > MAX_PARTIES {
            return Err(format!("there can be at most {MAX_PARTIES} parties").into());
        }
        home.address(home.me)?;
        Ok(home)
    }

    pub fn everyone(&self) -> PartySet {
        PartySet::all(self.addresses.len())
    }

    /// The names of the parties and then of the guests.
    pub fn names(&self) -> &[String] {
        &self.names
    }

    pub fn is_guest(&self) -> bool {
        !self.everyone().contains(self.me)
    }

    pub fn address(&self, id: PartyId) -> Result<SocketAddr> {
        let address = self.addresses.iter().chain(&self.guests).nth(id.into());
        address.copied().ok_or_else(|| format!("party {id} has no address").into())
    }

    /// Fails if the configuration names no rule.
    pub fn reuse_rule(&self) -> Result<Rule> {
        Ok(self.reuse_rule.ok_or(reuse::MISSING)?)
    }

    /// Picks the backend for `committee`, which must have an honest majority.
    pub fn fit_backend(&mut self, committee: PartySet, threshold: usize) -> Result<()> {
        if committee.len().div_ceil(2) < threshold {
            return Err(
                "a committee of fewer than 2T - 1 has no honest majority. A key can be made or reshared \
                        with --helpers, who hold no share but count towards the T - 1 cheaters"
                    .into(),
            );
        }
        self.backend = Some(self.preferred.unwrap_or(Backend::for_committee(committee.len())));
        Ok(())
    }

    fn backend(&self) -> Backend {
        self.backend.expect("every command picks a backend before it runs an MPC")
    }

    /// Checks that all of `members` exist.
    pub fn party_set(&self, members: &[PartyId]) -> Result<PartySet> {
        match members.iter().find(|&&id| !self.everyone().contains(id)) {
            Some(id) => Err(format!("party {id} has no address").into()),
            None => Ok(PartySet::new(members.iter().copied())),
        }
    }

    /// Runs `protocol` over fresh channels to `parties` and reports its costs.
    pub fn with_channels<T>(
        &mut self,
        parties: PartySet,
        purpose: &str,
        protocol: impl FnOnce(&mut Net) -> Result<T>,
    ) -> Result<T> {
        let (mut net, connecting) = self.connect(parties, purpose)?;
        let output = protocol(&mut net)?;
        self.report.write(self.me, [connecting].into_iter().chain(net.meter().take()))?;
        Ok(output)
    }

    /// [`with_channels`](Self::with_channels) among all parties and guests. `protocol` may run other
    /// sessions in the meantime.
    pub fn with_guests(
        &mut self,
        purpose: &str,
        protocol: impl FnOnce(&mut Self, &mut Net) -> Result<()>,
    ) -> Result<()> {
        let (mut net, connecting) =
            self.connect(PartySet::all(self.addresses.len() + self.guests.len()), purpose)?;
        protocol(self, &mut net)?;
        self.report.write(self.me, [connecting].into_iter().chain(net.meter().take()))
    }

    /// Runs `protocol` in a fresh black box among `parties` and reports its costs.
    pub fn with_black_box<T>(
        &mut self,
        parties: PartySet,
        purpose: &str,
        protocol: impl FnOnce(&mut dyn Abb) -> Result<T>,
    ) -> Result<T> {
        let (net, connecting) = self.connect(parties, purpose)?;
        let (output, costs) = self.run_black_box(net, protocol)?;
        self.report.write(self.me, [connecting].into_iter().chain(costs))?;
        Ok(output)
    }

    /// Runs `protocol` in a fresh black box over `net`, and also returns its costs.
    pub fn run_black_box<T>(
        &self,
        net: Net,
        protocol: impl FnOnce(&mut dyn Abb) -> Result<T>,
    ) -> Result<(T, Vec<Cost>)> {
        let mut abb = self.backend().start(net, self.security)?;
        let output = protocol(&mut *abb)?;
        Ok((output, abb.net().meter().take()))
    }

    /// The description of a session's channels. Only parties with the same members and settings can connect.
    pub fn channels(&self, parties: PartySet, purpose: &str) -> Result<tf_tcp::Config> {
        if !parties.contains(self.me) {
            return Err("the session's parties do not match the configuration".into());
        }
        let peer = |id: PartyId| -> Result<tf_tcp::Peer> {
            let key = read_array(&self.directory.join(format!("channel-{id}.key")))?;
            Ok(tf_tcp::Peer { address: self.address(id)?, key })
        };
        let peers =
            parties.iter().map(|id| (id != self.me).then(|| peer(id)).transpose()).collect::<Result<_>>()?;
        let terms = (&self.names, parties.to_bytes(), self.backend, self.security, self.reuse_rule);
        let context = format!("{} {purpose} {terms:?}", tf_threshold::SOURCE_CHECKSUM);
        Ok(tf_tcp::Config { profile: self.network, ..tf_tcp::Config::new(peers, context.as_bytes()) })
    }

    fn connect(&mut self, parties: PartySet, purpose: &str) -> Result<(Net, Cost)> {
        let (started, cpu_before) = (Instant::now(), process_cpu_time());
        let config = self.channels(parties, purpose)?;
        let address = self.address(self.me)?;
        let listener = match &self.listener {
            Some(listener) => listener,
            None => self.listener.insert(TcpListener::bind(address)?),
        };
        let mut net = tf_tcp::connect(listener, &config)?;

        // Wait until everyone is connected, so that a late starter is not charged to the protocol.
        net.exchange(&[0])?;
        let cost = Cost {
            stage: "connect",
            wall: started.elapsed(),
            cpu: process_cpu_time() - cpu_before,
            ..net.meter().take().remove(0)
        };
        Ok((net, cost))
    }

    /// Runs `protocol` among all parties and saves the share that it returns. The public key is written
    /// only once every party has confirmed that it saved its share.
    pub fn create_key(
        &mut self,
        purpose: &str,
        threshold: usize,
        protocol: impl FnOnce(&mut dyn Abb) -> tf_net::Result<KeyShare>,
    ) -> Result<()> {
        self.fit_backend(self.everyone(), threshold)?;
        self.prepare_for_share()?;
        let path = self.path("share.key");
        let key = self.with_black_box(self.everyone(), purpose, |abb| {
            let key = protocol(abb)?;
            abb.net().meter().stage("store");
            write_secret(&path, &key.to_bytes())?;
            keygen::confirm(abb.net(), &key).map_err(|error| {
                format!(
                    "{error}. Keep {}: other parties may have accepted the key. If the same key is then \
                     shared again, use fresh channel keys, and erase this directory afterwards with \
                     'tfaest confirm --old-homes'.",
                    path.display()
                )
            })?;
            Ok(key)
        })?;
        write(&self.directory.join("public.key"), &key.public_key().to_bytes())
    }

    /// Checks that the directory has never held a share, and makes room for presignatures.
    pub fn prepare_for_share(&self) -> Result<()> {
        if self.path("share.key").try_exists()? || self.path("store").try_exists()? {
            return Err(format!("{} already holds a key share, or once did", self.directory.display()).into());
        }
        Ok(fs::create_dir_all(self.presignatures())?)
    }

    /// The file called `name` in this directory.
    pub fn path(&self, name: &str) -> PathBuf {
        self.directory.join(name)
    }

    /// The key share and its one-time state, which stays locked until it is dropped.
    pub fn load_key(&self) -> Result<(KeyShare, FileStore)> {
        let key = KeyShare::from_bytes(&read(&self.directory.join("share.key"))?)?;
        if key.me() != self.me || key.parties() != self.everyone() {
            return Err("the key share does not match the configuration".into());
        }
        let store = FileStore::open(self.directory.join("store"), &key)?;
        Ok((key, store))
    }

    /// The directory with the public parts of the presignatures.
    pub fn presignatures(&self) -> PathBuf {
        self.directory.join("presignatures")
    }
}

/// Adds `path` to the message of an error.
pub fn naming<T>(path: &Path, result: std::io::Result<T>) -> Result<T> {
    result.map_err(|error| format!("{}: {error}", path.display()).into())
}

pub fn read(path: &Path) -> Result<Vec<u8>> {
    naming(path, fs::read(path))
}

pub fn read_array<const N: usize>(path: &Path) -> Result<[u8; N]> {
    read(path)?.try_into().map_err(|_| format!("{}: expected {N} bytes", path.display()).into())
}

/// Creates or replaces a file, but not through a link, which could lead to a key share.
pub fn write(path: &Path, bytes: &[u8]) -> Result<()> {
    const O_NOFOLLOW: i32 = 0o400_000;
    let file = OpenOptions::new().write(true).create(true).truncate(true).custom_flags(O_NOFOLLOW).open(path);
    naming(path, file.and_then(|mut file| file.write_all(bytes)))
}

/// Writes a new file in an untrusted directory. Neither may be a link, which could lead to a key share
/// or to a place from which programs are run.
pub fn create(directory: &Path, name: &str, bytes: &[u8]) -> Result<()> {
    if directory.is_symlink() {
        return Err(
            format!("{} must be a directory or a mount point, not a link", directory.display()).into()
        );
    }
    let path = directory.join(name);
    naming(&path, File::create_new(&path).and_then(|mut file| file.write_all(bytes)))
}

/// Durably creates a file that only its owner can read. It never replaces an existing one.
pub fn write_secret(path: &Path, bytes: &[u8]) -> Result<()> {
    naming(path, create_durably(path, bytes))
}

/// [`write_secret`], for callers that tell errors apart.
pub fn create_durably(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    let mut file = OpenOptions::new().write(true).create_new(true).mode(0o600).open(path)?;
    let mut save = || {
        file.write_all(bytes)?;
        file.sync_all()?;
        File::open(path.with_file_name("."))?.sync_all()
    };
    // After a failed `fsync`, the file can still be read and synced although it is not on the disk.
    save().inspect_err(|_| drop(fs::remove_file(path)))
}

pub fn hex(bytes: &[u8]) -> String {
    let digit = |nibble: u8| char::from(b"0123456789abcdef"[usize::from(nibble)]);
    bytes.iter().flat_map(|byte| [byte >> 4, byte & 15]).map(digit).collect()
}

pub fn unhex(text: &str) -> Option<Vec<u8>> {
    let digit = |byte: &u8| char::from(*byte).to_digit(16);
    text.as_bytes().chunks(2).map(|pair| Some((digit(&pair[0])? << 4 | digit(pair.get(1)?)?) as u8)).collect()
}
