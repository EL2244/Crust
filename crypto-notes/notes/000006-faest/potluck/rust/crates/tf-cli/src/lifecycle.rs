//! The commands that split a key, reshare it and retire old shares.
//!
//! Each sharing has its own directories, so resharing never overwrites anything. The old directory stays
//! usable until every new holder has confirmed that it has saved its share.

use crate::Result;
use crate::commands::{access, public_key, read_secret_key};
use crate::home::{Home, naming, read, write, write_secret};
use crate::options::Options;
use crate::store::FileStore;
use faest::PublicKey;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use tf_core::{ct, prg::os_random};
use tf_net::Net;
use tf_threshold::reshare::{self, Confirmed, Terms};
use tf_threshold::{KeyShare, MAX_PARTIES, keygen};

/// A share's name once the decision to erase it is on disk.
const RETIRED: &str = "share.retired";

/// Splits an existing key on this machine, writing one share into each party's directory.
pub fn split(mut options: Options) -> Result<()> {
    let secret = read_secret_key(&options.path("secret-key")?)?;
    let (access, directories) = (access(&mut options)?, options.list("homes")?);
    options.finish()?;
    let mut homes = directories.into_iter().map(Home::at).collect::<Result<Vec<_>>>()?;
    // A party whose list gave a cheater two places would hand over its share in the first session.
    if homes.iter().any(|home| home.names() != homes[0].names()) {
        return Err("the homes list different members".into());
    }
    for home in &mut homes {
        home.fit_backend(home.everyone(), access.threshold)?;
    }
    let shares = keygen::split(&secret, access, homes.len())?;
    for (home, share) in homes.iter().zip(&shares) {
        if (home.me, home.everyone()) != (share.me(), share.parties()) {
            return Err("homes must list the directories of all parties, in order".into());
        }
        home.prepare_for_share()?;
    }
    for (home, share) in homes.iter().zip(&shares) {
        write_secret(&home.path("share.key"), &share.to_bytes())?;
    }
    homes.iter().try_for_each(|home| write(&home.path("public.key"), &secret.public_key().to_bytes()))
}

/// Makes a new sharing of a shared key and retires the old one.
pub fn reshare(mut options: Options) -> Result<()> {
    let mut home = Home::open_with_guests(&mut options)?;
    let names_helpers = options.has("helpers");
    let (public_key, access) = (public_key(&mut options)?, access(&mut options)?);
    let (old, stale) = (options.optional("old-home")?, options.optional_list("also-erase")?);
    options.finish()?;
    home.fit_backend(home.everyone(), access.threshold)?;
    let old = old.map(|directory| Old::lock(predecessor(&home, directory)?, &public_key)).transpose()?;
    if !names_helpers && old.iter().any(|old| old.share.holders() != old.share.parties()) {
        return Err(
            "the old sharing has helpers, so --helpers is required; 0 gives every party a share".into()
        );
    }
    let stale = lock_or_finish_erasing(&home, stale, &public_key)?;
    if !home.is_guest() {
        home.prepare_for_share()?;
    }

    let terms = Terms { public_key, access, holders: home.everyone().len() };
    home.with_guests("hand over", |home, net| {
        let handover = reshare::hand_over(net, &terms, old.as_ref().map(|old| &old.share))?;
        if let Some(handover) = handover {
            // The box has its own channels, and so its own line in the report.
            net.meter().stage("black box");
            let share = home.with_black_box(home.everyone(), "reshare", |abb| Ok(handover.finish(abb)?))?;
            net.meter().stage("store");
            write_secret(&home.path("share.key"), &share.to_bytes())?;
        }
        let confirmed = confirm_saved(home, net, &public_key).map_err(|error| {
            format!(
                "{error}. Other parties may have erased their old shares, so delete nothing. Run \
                 'tfaest confirm' with --old-homes. If that fails, reshare again: from this attempt if any \
                 party has erased its old share, and otherwise from the old shares. List the other \
                 directory in --also-erase if it holds a share."
            )
        })?;
        retire(&confirmed, old.iter().chain(&stale))
    })
}

/// Repeats the last step of [`reshare()`], or of key generation, for parties that missed it.
pub fn confirm(mut options: Options) -> Result<()> {
    let mut home = Home::open_with_guests(&mut options)?;
    let public_key = public_key(&mut options)?;
    let directories = options.optional_list("old-homes")?;
    options.finish()?;
    let old = lock_or_finish_erasing(&home, directories, &public_key)?;
    home.with_guests("confirm", |home, net| retire(&confirm_saved(home, net, &public_key)?, old.iter()))
}

/// A share that is about to be replaced.
struct Old {
    home: Home,
    share: KeyShare,
    /// While this is held, no other process signs or presigns with the share, or confirms it.
    _lock: FileStore,
}

impl Old {
    fn lock(home: Home, public_key: &PublicKey) -> Result<Self> {
        let (share, _lock) = home.load_key()?;
        if share.public_key() != public_key {
            return Err(
                "the old share belongs to another public key, or needs other --params or --variant".into()
            );
        }
        Ok(Self { home, share, _lock })
    }
}

/// Opens a directory that `new` is to replace. A thief who robbed it must not be able to pose as `new`.
fn predecessor(new: &Home, directory: PathBuf) -> Result<Home> {
    // By the time of the erasure, a link could have been moved to the new directory.
    let old = Home::at(naming(&directory, directory.canonicalize())?)?;
    let in_use = channel_keys(new)?.iter().map(|path| read(path)).collect::<Result<Vec<_>>>()?;
    for path in channel_keys(&old)? {
        let key = read(&path)?;
        if in_use.iter().any(|other| ct::eq(&key, other)) {
            return Err(
                format!("the new directory needs fresh channel keys, but has {}", path.display()).into()
            );
        }
    }
    Ok(old)
}

/// The files with a directory's channel keys, including those for earlier guests and for a coordinator.
fn channel_keys(home: &Home) -> Result<Vec<PathBuf>> {
    let mut paths = Vec::new();
    for peer in (0..MAX_PARTIES).map(|id| id.to_string()).chain(["coordinator".into()]) {
        let path = home.path(&format!("channel-{peer}.key"));
        if path.try_exists()? {
            paths.push(path);
        }
    }
    Ok(paths)
}

/// Locks the share in each directory. If it is already retired, this finishes erasing it instead.
fn lock_or_finish_erasing(new: &Home, directories: Vec<PathBuf>, public_key: &PublicKey) -> Result<Vec<Old>> {
    let mut old = Vec::new();
    for directory in directories {
        let home = predecessor(new, directory)?;
        if home.path(RETIRED).try_exists()? && !home.path("share.key").try_exists()? {
            erase_secrets(&home)?;
        } else {
            old.push(Old::lock(home, public_key)?);
        }
    }
    Ok(old)
}

fn confirm_saved(home: &Home, net: &mut Net, public_key: &PublicKey) -> Result<Confirmed> {
    // Vouch only for what is on the disk. An earlier process may have died before it flushed the share.
    net.meter().stage("store");
    let new = (!home.is_guest()).then(|| home.load_key()).transpose()?;
    if new.is_some() {
        ["share.key", ".", ".."].iter().try_for_each(|name| sync(&home.path(name)))?;
    }
    let confirmed = reshare::confirm(net, public_key, home.everyone().len(), new.as_ref().map(|new| &new.0))?;

    net.meter().stage("erase");
    if new.is_some() {
        write(&home.path("public.key"), &public_key.to_bytes())?;
    }
    Ok(confirmed)
}

fn retire<'a>(confirmed: &Confirmed, old: impl Iterator<Item = &'a Old>) -> Result<()> {
    let retire_one = |Old { home, share, .. }: &Old| {
        let path = home.path("share.key");
        if !confirmed.replaces(share) {
            return Err(format!("it does not replace {}", path.display()).into());
        }
        if !ct::eq(&read(&path)?, &share.to_bytes()) {
            return Err(format!("{} is no longer the old share", path.display()).into());
        }
        naming(&path, fs::rename(&path, home.path(RETIRED)))?;
        erase_secrets(home)
    };
    // A failure in one directory must not spare the others.
    let errors: Vec<_> = old.filter_map(|old| retire_one(old).err()).map(|error| error.to_string()).collect();
    if errors.is_empty() {
        return Ok(());
    }
    Err(format!(
        "the new sharing is confirmed, but not everything was erased: {}. Correct this and run \
         'tfaest confirm' with --old-homes.",
        errors.join("; ")
    )
    .into())
}

/// Erases a retired share, its presignatures and its channel keys. Safe to repeat after a crash. Two zeroed
/// files stay, so that the directory is never used again.
fn erase_secrets(home: &Home) -> Result<()> {
    sync(&home.path("."))?;
    // A failure with one file must not spare the others.
    let mut results = Vec::from([RETIRED, "store"].map(|name| overwrite(&home.path(name), io::repeat(0))));
    // With these, a later thief could take this party's place in an MPC with a holder that has not erased
    // yet. They get random bytes, because zeros would be a key that everybody knows.
    for path in channel_keys(home)? {
        results.push(
            overwrite(&path, &os_random::<32>()[..]).and_then(|()| naming(&path, fs::remove_file(&path))),
        );
    }
    // These are public, and their directory may be a mount point, which cannot be removed.
    let _ = fs::remove_dir_all(home.presignatures());
    results.into_iter().collect()
}

fn sync(path: &Path) -> Result<()> {
    naming(path, File::open(path).and_then(|file| file.sync_all()))
}

/// This cannot reach the copies that a flash disk, a copy-on-write file system or a backup keeps.
fn overwrite(path: &Path, filler: impl Read) -> Result<()> {
    let overwritten = OpenOptions::new().write(true).open(path).and_then(|mut file| {
        io::copy(&mut filler.take(file.metadata()?.len()), &mut file)?;
        file.sync_data()
    });
    naming(path, overwritten)
}
