//! One party's directory: its configuration, keys and presignatures.

use crate::store::FileStore;
use mqom_threshold::{KeyShare, PartyId, PartySet, Rule, SOURCES, SecretBytes};
use std::cell::OnceCell;
use std::fs::{self, File, OpenOptions};
use std::io::Write;
use std::net::{SocketAddr, TcpListener};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use tf_cli::{Backend, Result, options::Options};
use tf_core::shake::tagged_hash;
use tf_mpc::{Abb, Security};
use tf_net::Net;
use tf_net::meter::{Cost, process_cpu_time};

pub struct Home {
    directory: PathBuf,
    me: PartyId,
    addresses: Vec<SocketAddr>,
    names: Vec<String>,
    backend: Backend,
    /// The rule for single use of new presignatures. Each one keeps the rule that it was made under.
    rule: Option<Rule>,
    network: tf_tcp::Profile,
    /// How long to wait for a peer.
    timeout: Duration,
    /// Where the costs of each session are written, if anywhere.
    report: Option<File>,
    /// Bound by the first session and kept, so that a peer that is a session ahead can already call.
    listener: OnceCell<TcpListener>,
}

impl Home {
    /// Reads the options `--home` and `--report`, and the configuration file.
    pub fn open(options: &mut Options) -> Result<Self> {
        let directory = options.path("home")?;
        let report = options.optional::<PathBuf>("report")?;
        let mut config = Options::from_text(&String::from_utf8(read(&directory.join("config"))?)?)?;
        let (me, addresses): (PartyId, Vec<SocketAddr>) =
            (config.required("party")?, config.list("addresses")?);
        let names: Vec<String> = config.list("members")?;
        let repeated = names.iter().enumerate().any(|(i, name)| names[..i].contains(name));
        if names.len() != addresses.len()
            || repeated
            || names.iter().any(String::is_empty)
            || !(3..=32).contains(&names.len())
        {
            return Err("3 to 32 members must each have a name of their own and an address".into());
        }
        if usize::from(me) >= names.len() {
            return Err("this party has no address".into());
        }
        config.choice("security", [("malicious-128", ())])?;
        let home = Self {
            directory,
            me,
            backend: config.optional("backend")?.unwrap_or(Backend::for_committee(names.len())),
            rule: config.choice("reuse-rule", Rule::ALL)?,
            network: config.optional("network")?.unwrap_or_default(),
            timeout: Duration::from_secs(config.optional("timeout")?.unwrap_or(120)),
            report: report.map(|path| OpenOptions::new().append(true).create(true).open(path)).transpose()?,
            listener: OnceCell::new(),
            addresses,
            names,
        };
        config.finish().map(|()| home)
    }

    pub fn everyone(&self) -> PartySet {
        PartySet::all(self.addresses.len())
    }

    /// The parties that the option `name` lists.
    pub fn parties(&self, options: &mut Options, name: &str) -> Result<Option<PartySet>> {
        let members: Vec<PartyId> = options.optional_list(name)?;
        if members.iter().any(|&member| usize::from(member) >= self.addresses.len()) {
            return Err(format!("{name} lists a party that has no address").into());
        }
        Ok((!members.is_empty()).then(|| PartySet::new(members)))
    }

    pub fn path(&self, name: &str) -> PathBuf {
        self.directory.join(name)
    }

    pub fn rule(&self) -> Result<Rule> {
        Ok(self.rule.ok_or("config needs a reuse-rule")?)
    }

    /// The committee is fixed with the key, so the key file holds this digest.
    fn members(&self) -> [u8; 32] {
        tagged_hash("tmqom members", &self.names.iter().map(String::as_bytes).collect::<Vec<_>>()).bytes()
    }

    /// Durably writes a new key share.
    pub fn save_key(&self, key: &KeyShare) -> Result<()> {
        write_secret(
            &self.path("share.key"),
            &SecretBytes::from([&self.members()[..], &key.to_bytes()].concat()),
        )
    }

    /// The key share and its one-time state, which stays locked until it is dropped.
    pub fn load_key(&self) -> Result<(KeyShare, FileStore)> {
        let file = SecretBytes::from(read(&self.path("share.key"))?);
        let (members, key) = file.split_first_chunk().ok_or("share.key is damaged")?;
        let key = KeyShare::from_bytes(key)?;
        if key.me() != self.me || key.parties() != self.everyone() || *members != self.members() {
            return Err("the key share does not match the configuration".into());
        }
        let store = FileStore::open(&self.path("store"), &key)?;
        Ok((key, store))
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
        self.report(connecting, net.meter().take()).map(|()| output)
    }

    /// Runs `protocol` in a fresh black box among all parties and reports its costs.
    pub fn with_black_box<T>(
        &mut self,
        purpose: &str,
        protocol: impl FnOnce(&Self, &mut dyn Abb) -> Result<T>,
    ) -> Result<T> {
        let (net, connecting) = self.connect(self.everyone(), purpose)?;
        let mut abb = self.backend.start(net, Security::Malicious128)?;
        let output = protocol(self, &mut *abb)?;
        self.report(connecting, abb.net().meter().take()).map(|()| output)
    }

    /// Only parties with the same members and settings can connect.
    fn connect(&self, parties: PartySet, purpose: &str) -> Result<(Net, Cost)> {
        let (started, cpu_before) = (Instant::now(), process_cpu_time());
        if !parties.contains(self.me) {
            return Err("this party does not take part".into());
        }
        let peer = |id: PartyId| -> Result<tf_tcp::Peer> {
            let key = read(&self.path(&format!("channel-{id}.key")))?;
            let key = key.try_into().map_err(|_| "a channel key has 32 bytes")?;
            Ok(tf_tcp::Peer { address: self.addresses[usize::from(id)], key })
        };
        let peers = parties.iter().map(|id| (id != self.me).then(|| peer(id)).transpose());
        let context = format!("{purpose} {:?}", (SOURCES, &self.names, parties.to_bytes(), self.backend));
        let config = tf_tcp::Config::new(peers.collect::<Result<_>>()?, context.as_bytes());
        if self.listener.get().is_none() {
            drop(self.listener.set(TcpListener::bind(self.addresses[usize::from(self.me)])?));
        }
        let listener = self.listener.get().expect("set above");
        let mut net = tf_tcp::connect(
            listener,
            &tf_tcp::Config { profile: self.network, timeout: self.timeout, ..config },
        )?;

        // Wait until everyone is connected, so that a late starter is not charged to the protocol.
        net.exchange(&[0])?;
        let (wall, cpu) = (started.elapsed(), process_cpu_time() - cpu_before);
        let cost = Cost { stage: "connect", wall, cpu, ..net.meter().take().remove(0) };
        Ok((net, cost))
    }

    /// Appends one line of JSON. Times are in seconds and sizes in bytes.
    fn report(&mut self, connecting: Cost, costs: Vec<Cost>) -> Result<()> {
        let Some(file) = &mut self.report else { return Ok(()) };
        let entry = |Cost { stage, activity, wall, cpu, sent, received, rounds }| {
            format!(
                r#"{{"stage":"{stage}","activity":"{activity}","wall":{:.6},"cpu":{:.6},"sent":{sent},"received":{received},"rounds":{rounds}}}"#,
                wall.as_secs_f64(),
                cpu.as_secs_f64(),
            )
        };
        let costs: Vec<_> = [connecting].into_iter().chain(costs).map(entry).collect();
        let status = fs::read_to_string("/proc/self/status")?;
        let peak = status.split_once("VmHWM:").and_then(|(_, rest)| rest.split_whitespace().next());
        let peak = 1024 * peak.ok_or("cannot read the peak memory use")?.parse::<u64>()?;
        Ok(writeln!(file, r#"{{"party":{},"peak_memory":{peak},"costs":[{}]}}"#, self.me, costs.join(","))?)
    }
}

pub fn read(path: &Path) -> Result<Vec<u8>> {
    fs::read(path).map_err(|error| format!("{}: {error}", path.display()).into())
}

/// Durably creates a file that only its owner can read.
fn write_secret(path: &Path, bytes: &[u8]) -> Result<()> {
    let mut file = OpenOptions::new().write(true).create_new(true).mode(0o600).open(path)?;
    let mut save = || {
        file.write_all(bytes)?;
        file.sync_all()?;
        File::open(path.with_file_name("."))?.sync_all()
    };
    // After a failed `fsync`, the file can still be read although it is not on the disk.
    Ok(save().inspect_err(|_| drop(fs::remove_file(path)))?)
}

/// Writes a new file. It never replaces a file or follows a link, which could lead to a key share.
pub fn create(path: &Path, bytes: &[u8]) -> Result<()> {
    if path.parent().is_some_and(Path::is_symlink) {
        return Err(format!("{}: the directory must not be a link", path.display()).into());
    }
    let result = File::create_new(path).and_then(|mut file| file.write_all(bytes));
    result.map_err(|error| format!("{}: {error}", path.display()).into())
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// Inverse of [`hex`], which accepts no other spelling.
pub fn unhex<const N: usize>(text: &str) -> Option<[u8; N]> {
    let byte = |i| u8::from_str_radix(text.get(i..i + 2)?, 16).ok();
    let bytes = (0..text.len()).step_by(2).map(byte).collect::<Option<Vec<_>>>()?;
    bytes.try_into().ok().filter(|bytes: &[u8; N]| hex(bytes) == text)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::tests::SYNCED;

    #[test]
    fn secrets_are_written_durably_and_peers_get_two_minutes() {
        let name = format!("tmqom-home-{:x}", u128::from_le_bytes(tf_core::prg::os_random()));
        let directory = std::env::temp_dir().canonicalize().unwrap().join(name);
        fs::create_dir(&directory).unwrap();
        write_secret(&directory.join("secret"), &[1; 5]).unwrap();
        let synced = SYNCED.take();
        assert!(synced[0] == (directory.join("secret"), 5) && synced[1].0 == directory);
        let config = "party = 0\nmembers = a,b,c\naddresses = 127.0.0.1:1,127.0.0.1:2,127.0.0.1:3";
        fs::write(directory.join("config"), config).unwrap();
        let arguments = ["--home".into(), directory.display().to_string()];
        let home = Home::open(&mut Options::from_arguments(arguments.into_iter()).unwrap()).unwrap();
        assert_eq!(home.timeout, Duration::from_secs(120));
        fs::remove_dir_all(directory).unwrap();
    }
}
