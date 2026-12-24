//! A web server's side of hardening_server.rs, one call per run. It speaks plain HTTP: use a secure tunnel.
//!
//! hardening_client init DIR | trust DIR URL KEY.. | count DIR | enrol|import|check|change|reset DIR URL TENANT USER
//!
//! KEY.. are the references of the live keys, newest first. Passwords (or the hash to import) are lines on
//! standard input, and the variable TOKEN holds the tenant's token. trust drops a key that records need only if LOSE is set.
//! DIR/local holds the decoy secret and the keys (keep it on another volume than DIR/records), DIR/failures this web server's count.
//! One call runs at a time.

use sylvanite::SysRng;
use std::{error::Error as Any, path::Path, time::Duration};
use sylvanite::{Suite, V192T};
use sylvanite::passwords::*;

#[cfg(not(test))]
#[global_allocator]
static ALLOCATOR: sylvanite::Wiping<std::alloc::System> = sylvanite::Wiping(std::alloc::System);

type Outcome<T> = std::result::Result<T, Box<dyn Any>>;

fn agent() -> ureq::Agent {
    let config = ureq::Agent::config_builder().http_status_as_error(false).max_redirects(0).proxy(None);
    config.timeout_global(Some(Duration::from_secs(30))).build().into()
}

/// A status is no verdict on a password.
pub fn post(url: &str, token: &str, route: Route, message: &[u8]) -> Result<Vec<u8>> {
    let path = if route == Route::Move { "/harden/move" } else { "/harden" };
    let sent = agent().post(format!("{url}{path}")).header("Authorization", format!("Bearer {token}")).send(message);
    let mut reply = sent.map_err(|_| Error::Unreachable)?;
    let wait = reply.headers().get("retry-after").and_then(|v| v.to_str().ok()?.parse().ok());
    match reply.status().as_u16() {
        200 => reply.body_mut().with_config().limit(1 << 12).read_to_vec().map_err(|_| Error::Unreachable),
        409 => Err(Error::UnknownKey),
        429 => Err(Error::Limited(wait.unwrap_or(0))),
        _ => Err(Error::Unreachable),
    }
}

pub fn init(dir: &Path) -> Outcome<()> {
    drop(Directory::create(dir.into())?);
    ["failures", "records"].iter().try_for_each(|name| Directory::create(dir.join(name)).map(drop))?;
    Ok(sylvanite::passwords::init(&Directory::create(dir.join("local"))?, &mut SysRng)?)
}

/// Fetches and validates the keys, and stores them one after the other.
pub fn trust(dir: &Path, url: &str, refs: &[&str], lose: bool) -> Outcome<()> {
    let (mut stored, mut keys) = (Vec::new(), Vec::new());
    for r in refs {
        let kref = (0..r.len() / 2).map(|i| u8::from_str_radix(r.get(2 * i..2 * i + 2)?, 16).ok()).collect::<Option<Vec<_>>>();
        let mut reply = agent().get(format!("{url}/.well-known/sylvanite/{r}")).call()?;
        if reply.status() != 200 {
            return Err("the service does not serve this key: restart it after rotate".into());
        }
        let public = reply.body_mut().with_config().limit(V192T::MAX_PUBLIC_KEY_LEN as u64).read_to_vec()?;
        keys.push(Key::validate::<V192T>(&public, &kref.ok_or("not hex")?)?);
        stored.extend(keys[keys.len() - 1].to_stored());
    }
    if !lose && under(dir, &keys)?[keys.len()] > 0 {
        return Err("records would no longer open".into());
    }
    let local = Directory::open(dir.join("local"))?;
    Ok(local.swap(b"keys", local.get(b"keys")?.as_deref(), Some(&[&[refs.len().try_into()?], &stored[..]].concat()))?)
}

fn trusted(local: &Directory) -> Outcome<Vec<Key>> {
    let stored = local.get(b"keys")?.filter(|s| s.len() > 256 && s[0] > 0).ok_or("no keys")?;
    Ok(stored[1..].chunks((stored.len() - 1) / stored[0] as usize).map(Key::from_stored).collect::<Result<_>>()?)
}

/// The records under each trusted key, then those that no longer open.
pub fn count(dir: &Path) -> Outcome<Vec<usize>> {
    under(dir, &trusted(&Directory::open(dir.join("local"))?)?)
}

fn under(dir: &Path, keys: &[Key]) -> Outcome<Vec<usize>> {
    let mut n = vec![0; keys.len() + 1];
    for record in Directory::open(dir.join("records"))?.values()? {
        let kref = key_of(&record?).unwrap_or_default();
        n[keys.iter().position(|k| k.key_ref() == kref).unwrap_or(keys.len())] += 1;
    }
    Ok(n)
}

pub fn call(verb: &str, dir: &Path, url: &str, token: &str, tenant: &str, user: &str, lines: &[&str]) -> Outcome<Secret> {
    let (rng, local, user) = (&mut SysRng, Directory::open(dir.join("local"))?, user.as_bytes());
    let (records, failures) = (Directory::open(dir.join("records"))?, Failures::new(Directory::open(dir.join("failures"))?));
    let door = Door::open(tenant.as_bytes(), trusted(&local)?, Stretch::default(), records, &local, failures)?;
    // For the time of a migration. Imported records that are left after it need a reset.
    let door = door.with_imports(Stretch::default());
    let first = match (verb, lines) {
        ("enrol", [password]) => door.enrol(user, password.as_bytes(), rng),
        ("import", [hash]) => door.import(user, hash, rng),
        ("check", [password]) => door.check(user, password.as_bytes(), rng),
        ("change", [password, new]) => door.change(user, password.as_bytes(), new.as_bytes(), rng),
        ("reset", [password]) => door.reset(user, password.as_bytes(), rng),
        _ => return Err("unknown call, or the wrong number of lines".into()),
    };
    let send = |route, message: &[u8]| post(url, token, route, message);
    let (key, stale) = door.finish(first?, send, rng)?;
    if let Some(Err(e)) = stale.map(|r| door.finish(door.renew(r, rng)?, send, rng)) {
        eprintln!("not renewed: {e}");
    }
    Ok(key)
}

#[cfg(not(test))]
fn main() -> Outcome<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(|a| &a[..]).collect::<Vec<_>>()[..] {
        ["init", dir] => init(dir.as_ref())?,
        ["trust", dir, url, ref refs @ ..] => trust(dir.as_ref(), url, refs, std::env::var_os("LOSE").is_some())?,
        ["count", dir] => println!("{:?}", count(dir.as_ref())?),
        [verb, dir, url, tenant, user] => {
            let input = std::io::read_to_string(std::io::stdin())?;
            call(verb, dir.as_ref(), url, &std::env::var("TOKEN")?, tenant, user, &input.lines().collect::<Vec<_>>())?;
            println!("passed")
        }
        _ => return Err("see the head of hardening_client.rs".into()),
    }
    Ok(())
}
