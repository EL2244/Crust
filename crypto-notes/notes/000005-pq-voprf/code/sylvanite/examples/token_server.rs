//! Issuer and origin in one process, over plain HTTP. Put it behind a proxy that does TLS, buffers requests and
//! limits connections. Run it without core dumps and without automatic restarts (writeup/USE.md, section 4).
//!
//! token_server init DIR BASE | rotate DIR START | list DIR | serve DIR ADDRESS SITE QUOTA | publish[-launch|-new|-again] DIR BASE FILE
//!
//! init makes a key of each type for 28 days. rotate adds one from START (seconds since 1970; two weeks ahead or more, and 2 to 21 days
//! before the old keys end) and drops ended keys; restart serve after it. Rotate within nine days of init and twelve of each START, or clients go without. All three write DIR/list, for trials.
//! publish is for a party that the issuer does not control: it checks the directory in FILE and writes the DIR/list
//! that is bundled with clients. Run it daily. A file OFF beside keys (stolen, or after a fault) makes the origin refuse their tokens
//! from the next start; the issuer still answers, and without another key serve does not start.
//! QUOTA is tokens per client and day, counted in memory. Clients are the lines of DIR/clients (bearer secrets); without it,
//! addresses, which is for trials: behind a proxy all clients share one quota.

use sylvanite::SysRng;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{IpAddr, Shutdown, TcpListener, TcpStream};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::{collections::HashMap, error::Error as Any, fs, path::{Path, PathBuf}, sync::Mutex, time::Duration};
use sylvanite::tokens::*;

#[cfg(not(test))]
#[global_allocator]
static ALLOCATOR: sylvanite::Wiping<std::alloc::System> = sylvanite::Wiping(std::alloc::System);

type Result<T> = std::result::Result<T, Box<dyn Any>>;
const TYPES: [&str; 3] = ["V192", "V192T", "B192"];
const DAY: u64 = 86400;

fn save(path: &Path, data: &[u8]) -> Result<()> {
    let new = path.with_file_name(format!("{}.new", path.file_name().ok_or("name")?.display()));
    let mut f = fs::File::options().write(true).create(true).truncate(true).mode(0o600).open(&new)?;
    f.write_all(data)?;
    f.sync_all()?;
    fs::rename(new, path)?;
    Ok(fs::File::open(path.with_file_name("."))?.sync_all()?)
}

/// The files START/TYPE.secret and .public, newest first.
fn keys(dir: &Path) -> Result<Vec<IssuerKey>> {
    let mut all = Vec::new();
    for set in fs::read_dir(dir.join("keys"))? {
        for f in fs::read_dir(set?.path())? {
            let path = f?.path();
            if path.extension().is_some_and(|e| e == "secret") {
                all.push(IssuerKey::from_bytes(&fs::read(&path)?, fs::read(path.with_extension("public"))?)?);
            }
        }
    }
    all.sort_by_key(|k| (u64::MAX - k.valid().start, k.key_ref()[0]));
    Ok(all)
}

/// One command at a time writes to the directory.
fn lock(dir: &Path) -> Result<fs::File> {
    let f = fs::File::open(dir)?;
    f.try_lock()?;
    Ok(f)
}

fn store(dir: &Path, out: Published) -> Result<()> {
    save(&dir.join("history"), &out.state)?;
    out.list.map_or_else(|| Ok(eprintln!("no list for eight days")), |list| save(&dir.join("list"), &list))
}

fn check(dir: &Path, keys: Vec<IssuerKey>, history: History, now: u64) -> Result<Published> {
    Ok(publish(history, &fs::read_to_string(dir.join("base"))?, &Issuer::new("/token-request", keys)?.directory(), now)?)
}

pub fn relist(dir: &Path, now: u64) -> Result<()> {
    let _lock = lock(dir)?;
    store(dir, check(dir, keys(dir)?, History::State(&fs::read(dir.join("history"))?), now)?)
}

pub fn publisher(dir: &Path, base: &str, directory: &[u8], verb: &str, now: u64) -> Result<()> {
    if let "publish-launch" | "publish-new" = verb {
        let first = publish(if verb == "publish-new" { History::New } else { History::Launch }, base, directory, now)?;
        fs::DirBuilder::new().mode(0o700).create(dir)?;
        fs::File::open(dir.join(".."))?.sync_all()?;
        return store(dir, first);
    }
    let (_lock, state) = (lock(dir)?, fs::read(dir.join("history"))?);
    store(dir, publish(if verb == "publish" { History::State(&state) } else { History::Again(&state) }, base, directory, now)?)
}

/// Writes nothing if the new directory breaks the rules of publish. Keys go first, all at once: after a crash, list takes them up.
fn add(dir: &Path, start: u64, launch: bool, now: u64) -> Result<()> {
    let (_lock, mut files, mut all) = (lock(dir)?, Vec::new(), Vec::new());
    for name in TYPES {
        let key = IssuerKey::generate(TokenType::from_name(name)?, start..start + 28 * DAY, &mut SysRng)?;
        files.push((dir.join("new").join(name), key.to_bytes(), key.public_key().to_vec()));
        all.push(key);
    }
    let (live, ended): (Vec<_>, Vec<_>) = keys(dir)?.into_iter().partition(|k| k.valid().end > now);
    if live.iter().take(TYPES.len()).any(|k| k.valid().end < start + 2 * DAY) {
        eprintln!("late: clients will have no key for some days");
    }
    all.extend(live);
    let state = if launch { None } else { Some(fs::read(dir.join("history"))?) };
    let out = check(dir, all, state.as_deref().map_or(History::Launch, History::State), now);
    let out = out.map_err(|e| format!("{e}: try again, or with another START"))?;
    let _ = fs::remove_dir_all(dir.join("new"));
    fs::create_dir(dir.join("new"))?;
    for (path, secret, public) in files {
        save(&path.with_extension("public"), &public)?;
        save(&path.with_extension("secret"), &secret)?;
    }
    fs::rename(dir.join("new"), dir.join(format!("keys/{start}")))?;
    // The keys of one start share a directory.
    for old in ended.iter().map(|k| dir.join(format!("keys/{}", k.valid().start))).filter(|d| d.exists()) {
        fs::remove_dir_all(old)?;
    }
    fs::File::open(dir.join("keys"))?.sync_all()?;
    store(dir, out)
}

pub fn init(dir: &Path, base: &str, now: u64) -> Result<()> {
    fs::DirBuilder::new().mode(0o700).create(dir)?;
    fs::File::open(dir.join(".."))?.sync_all()?;
    fs::create_dir(dir.join("keys"))?;
    save(&dir.join("base"), base.as_bytes())?;
    TYPES.iter().try_for_each(|t| SpentFiles::create(&dir.join(t)))?;
    add(dir, now / DAY * DAY - 2 * DAY, true, now)
}

pub fn rotate(dir: &Path, start: u64, now: u64) -> Result<()> {
    if start < now + 14 * DAY {
        return Err("give two weeks' notice".into());
    }
    add(dir, start, false, now)
}

/// Records a fault durably. Threads may call it at once.
pub fn record(dir: &Path) -> std::io::Result<()> {
    fs::File::create(dir.join("FAULT"))?.sync_all()?;
    fs::File::open(dir)?.sync_all()
}

/// A fault can also end a call in a panic, which aborts a release build: every panic is recorded as a fault.
/// A crash without a panic is not recorded, so no supervisor may restart the server.
pub fn record_panics(dir: PathBuf) {
    std::panic::set_hook(Box::new(move |p| eprintln!("panic at {:?}, recorded: {}", p.location(), record(&dir).is_ok())));
}

pub struct Server {
    issuer: Issuer,
    origins: Vec<(String, Origin)>,
    clients: Option<Vec<String>>,
    quota: usize,
    /// The day, and the tokens of each client in it.
    used: Mutex<(u64, HashMap<String, usize>)>,
}

pub fn open(dir: &Path, site: &str, quota: usize) -> Result<Server> {
    if dir.join("FAULT").try_exists()? {
        return Err("a fault was recorded: replace the machine, rotate, mark the old keys OFF and remove FAULT".into());
    }
    let (keys, base, mut origins) = (keys(dir)?, fs::read_to_string(dir.join("base"))?, Vec::new());
    for name in TYPES {
        let on = |k: &&IssuerKey| matches!(dir.join(format!("keys/{}/OFF", k.valid().start)).try_exists(), Ok(false));
        let all = keys.iter().filter(on).map(|k| OriginKey::from_bytes(&k.origin_key())).collect::<std::result::Result<_, _>>()?;
        let names = (base.split_once("://").ok_or("base")?.1, site);
        let origin = Origin::new(TokenType::from_name(name)?, names, all, vec![vec![0, 0]], SpentFiles::open(dir.join(name))?)?;
        origins.push((format!("/protected/{name}"), origin));
    }
    let clients = if dir.join("clients").try_exists()? { Some(fs::read_to_string(dir.join("clients"))?) } else { None };
    let clients: Option<Vec<String>> = clients.map(|c| c.lines().map(Into::into).collect());
    if clients.iter().flatten().any(|c| c.len() < 16 || c.contains(char::is_whitespace)) {
        return Err("clients: one secret of 16 bytes or more on each line".into());
    }
    Ok(Server { issuer: Issuer::new("/token-request", keys)?, origins, clients, quota, used: Mutex::default() })
}

impl Server {
    fn take(&self, client: String, n: usize) -> bool {
        let mut used = self.used.lock().unwrap();
        if now() / DAY > used.0 {
            *used = (now() / DAY, HashMap::new());
        }
        let count = used.1.entry(client).or_default();
        let fits = n <= self.quota - *count;
        *count += if fits { n } else { 0 };
        fits
    }

    fn faulted(&self) -> bool {
        self.issuer.faulted() || self.origins.iter().any(|o| o.1.faulted())
    }

    /// Status, header lines and body.
    fn answer(&self, r: &mut impl BufRead, peer: IpAddr) -> Result<(u16, String, Vec<u8>)> {
        let head: Vec<String> = r.take(8192).lines().map_while(|l| l.ok().filter(|l| !l.is_empty())).collect();
        let field = |name: &str| head.iter().skip(1).find_map(|l| Some(l.split_once(':').filter(|f| f.0.eq_ignore_ascii_case(name))?.1.trim()));
        let status = |code| Ok((code, "Cache-Control: no-store\r\n".to_string(), Vec::new()));
        let data = |code, media: &str, cache: &str, body| Ok((code, format!("Content-Type: {media}\r\nCache-Control: {cache}\r\n"), body));
        match head.first().ok_or("no request")?.split(' ').collect::<Vec<_>>()[..] {
            ["OPTIONS", ..] => Ok((204, "Access-Control-Allow-Headers: Authorization, Content-Type\r\n".into(), Vec::new())),
            ["GET", DIRECTORY_PATH, _] => data(200, "application/private-token-issuer-directory", "max-age=86400", self.issuer.directory()),
            ["POST", "/token-request", _] => {
                let secret = field("authorization").and_then(|t| t.strip_prefix("Bearer ")).unwrap_or("").as_bytes();
                let equal = |c: &&String| c.len() == secret.len() && c.bytes().zip(secret).fold(0, |d, (a, b)| d | (a ^ b)) == 0;
                let client = match (&self.clients, peer.to_canonical()) {
                    (Some(all), _) => all.iter().find(equal).cloned(),
                    (None, IpAddr::V6(a)) => Some((a.to_bits() >> 64).to_string()),
                    (None, a) => Some(a.to_string()),
                };
                let Some(client) = client else { return status(403) };
                let media = field("content-type").unwrap_or("");
                let Some(most) = Issuer::max_request(media) else { return status(415) };
                let Some(length) = field("content-length").and_then(|n| n.parse().ok()) else { return status(411) };
                if length > most {
                    return status(413);
                }
                let mut body = vec![0; length];
                r.read_exact(&mut body)?;
                let reply = self.issuer.answer(media, &body, &[vec![0, 0]], now(), |n| self.take(client, n));
                data(reply.status, &reply.content_type, "no-store", reply.body)
            }
            [method, path, _] => match (self.origins.iter().find(|o| Some(&o.0[..]) == path.split('?').next()), self.issuer.public_key(path)) {
                (Some((_, o)), _) => match (o.redeem(field("authorization").unwrap_or("").as_bytes(), now()), o.challenge(now())) {
                    (Ok(()), _) => data(200, "text/plain", "no-store", b"token accepted\n".to_vec()),
                    (Err(Error::Store), _) | (_, Err(_)) => status(503),
                    (_, Ok(c)) => Ok((401, format!("WWW-Authenticate: {c}\r\nCache-Control: no-store\r\n"), Vec::new())),
                },
                (_, Some(pk)) if method == "GET" => data(200, "application/octet-stream", "max-age=31536000, immutable", pk.to_vec()),
                _ => status(404),
            },
            _ => Err("malformed".into()),
        }
    }

    fn connection(&self, dir: &Path, mut stream: TcpStream) -> Result<()> {
        stream.set_read_timeout(Some(Duration::from_secs(10)))?;
        stream.set_write_timeout(Some(Duration::from_secs(10)))?;
        let reply = self.answer(&mut BufReader::new(&stream), stream.peer_addr()?.ip())?;
        let (status, head, body) = if self.faulted() { (record(dir), (503, String::new(), Vec::new())).1 } else { reply };
        let cors = "Access-Control-Allow-Origin: *\r\nAccess-Control-Expose-Headers: WWW-Authenticate\r\n";
        let head = format!("HTTP/1.1 {status} \r\n{head}{cors}Content-Length: {}\r\nConnection: close\r\n\r\n", body.len());
        stream.write_all(&[head.as_bytes(), &body].concat())?;
        // A refused body may still be arriving; closing now would lose the reply.
        stream.shutdown(Shutdown::Write)?;
        stream.set_read_timeout(Some(Duration::from_secs(1)))?;
        Ok(std::io::copy(&mut stream.take(1 << 22), &mut std::io::sink()).map(drop)?)
    }

    /// After a fault of a key or a store it refuses all requests. It tries to record the fault before each reply, and
    /// stops once the record is durable.
    pub fn serve(&self, dir: &Path, listener: &TcpListener, stop: fn()) {
        let work = || {
            for stream in listener.incoming().flatten() {
                let _ = self.connection(dir, stream);
                if self.faulted() && record(dir).is_ok() {
                    stop()
                }
            }
        };
        std::thread::scope(|s| (0..32).for_each(|_| drop(s.spawn(work))))
    }
}

#[allow(dead_code)]
fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(|a| &a[..]).collect::<Vec<_>>()[..] {
        ["init", dir, base] => init(dir.as_ref(), base, now()),
        ["rotate", dir, start] => rotate(dir.as_ref(), start.parse()?, now()),
        ["list", dir] => relist(dir.as_ref(), now()),
        [verb @ ("publish" | "publish-launch" | "publish-new" | "publish-again"), dir, base, file] => publisher(dir.as_ref(), base, &fs::read(file)?, verb, now()),
        ["serve", dir, at, site, quota] => {
            let (server, listener) = (open(dir.as_ref(), site, quota.parse()?)?, TcpListener::bind(at)?);
            println!("listening on http://{}", listener.local_addr()?);
            record_panics(dir.into());
            Ok(server.serve(dir.as_ref(), &listener, || std::process::exit(2)))
        }
        _ => Err("see the head of token_server.rs".into()),
    }
}
