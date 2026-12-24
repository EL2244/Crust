//! A hardening service for one tenant over plain HTTP. Put it behind a proxy that does TLS, buffers requests and
//! limits connections. Run it without core dumps and without automatic restarts (writeup/USE.md, section 4).
//!
//! hardening_server init DIR | rotate DIR | serve DIR TENANT ADDRESS
//!
//! init prints the tenant's token. Both it and rotate print the reference of the new key, for the operator of the
//! web server. To retire key N, delete N.secret and N.public and restart.

use sylvanite::SysRng;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::{error::Error as Any, fs, path::{Path, PathBuf}, time::Duration};
use sylvanite::{V192T, rand_core::TryRng};
use sylvanite::passwords::{Error, Quota, Route, SecretKey, Service};

#[cfg(not(test))]
#[global_allocator]
static ALLOCATOR: sylvanite::Wiping<std::alloc::System> = sylvanite::Wiping(std::alloc::System);

type Result<T> = std::result::Result<T, Box<dyn Any>>;

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|b| format!("{b:02x}")).collect()
}

fn save(path: &Path, data: &[u8]) -> Result<()> {
    let mut f = fs::File::options().write(true).create_new(true).mode(0o600).open(path)?;
    f.write_all(data)?;
    f.sync_all()?;
    Ok(fs::File::open(path.with_file_name("."))?.sync_all()?)
}

/// The numbers of the keys, newest first.
fn keys(dir: &Path) -> Result<Vec<u32>> {
    let number = |e: fs::DirEntry| e.file_name().to_str()?.strip_suffix(".secret")?.parse().ok();
    let mut all: Vec<u32> = fs::read_dir(dir)?.collect::<std::io::Result<Vec<_>>>()?.into_iter().filter_map(number).collect();
    all.sort_by(|a, b| b.cmp(a));
    Ok(all)
}

/// Adds a key. Returns its reference.
pub fn rotate(dir: &Path) -> Result<String> {
    let n = keys(dir)?.first().map_or(1, |n| n + 1);
    let (secret, public) = SecretKey::generate::<V192T>(&mut SysRng)?;
    save(&dir.join(format!("{n}.public")), &public)?;
    save(&dir.join(format!("{n}.secret")), &secret.to_bytes())?;
    Ok(hex(secret.key_ref()))
}

/// Returns the token.
pub fn init(dir: &Path) -> Result<String> {
    fs::DirBuilder::new().mode(0o700).create(dir)?;
    fs::File::open(dir.join(".."))?.sync_all()?;
    Quota::start_journal(&dir.join("quota"))?;
    Quota::start_journal(&dir.join("moves"))?;
    let mut token = [0; 32];
    SysRng.try_fill_bytes(&mut token)?;
    save(&dir.join("token"), hex(&token).as_bytes())?;
    Ok(hex(&token))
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
    service: Service,
    token: Vec<u8>,
    /// Public keys by path.
    public: Vec<(String, Vec<u8>)>,
}

pub fn open(dir: &Path, tenant: &str) -> Result<Server> {
    if dir.join("FAULT").try_exists()? {
        return Err("a fault was recorded: replace the keys and the machine, then remove FAULT".into());
    }
    let (mut secrets, mut public) = (Vec::new(), Vec::new());
    for n in keys(dir)? {
        let key = SecretKey::from_bytes(&fs::read(dir.join(format!("{n}.secret")))?)?;
        public.push((format!("/.well-known/sylvanite/{}", hex(key.key_ref())), fs::read(dir.join(format!("{n}.public")))?));
        secrets.push(key);
    }
    let token = Some(fs::read(dir.join("token"))?).filter(|t| t.len() == 64).ok_or("the token is damaged")?;
    let quota = Quota::accounts().with_journal(&dir.join("quota"))?;
    let moves = Quota::moves().with_journal(&dir.join("moves"))?;
    Ok(Server { service: Service::new(tenant.as_bytes(), secrets, quota, moves)?, token, public })
}

impl Server {
    fn answer(&self, r: &mut impl BufRead) -> Result<(u16, u64, Vec<u8>)> {
        let head: Vec<String> = r.take(4096).lines().map_while(|l| l.ok().filter(|l| !l.is_empty())).collect();
        let field = |name: &str| head.iter().find_map(|l| Some(l.split_once(':').filter(|f| f.0.eq_ignore_ascii_case(name))?.1.trim()));
        let route = match head.first().ok_or("no request")?.split(' ').collect::<Vec<_>>()[..] {
            ["GET", path, _] => return Ok(self.public.iter().find(|p| p.0 == path).map_or((404, 0, vec![]), |p| (200, 0, p.1.clone()))),
            ["POST", "/harden", _] => Route::Evaluate,
            ["POST", "/harden/move", _] => Route::Move,
            _ => return Ok((404, 0, vec![])),
        };
        let token = field("authorization").and_then(|t| t.strip_prefix("Bearer ")).unwrap_or("").as_bytes();
        if token.len() != self.token.len() || token.iter().zip(&self.token).fold(0, |d, (a, b)| d | (a ^ b)) != 0 {
            return Ok((403, 0, vec![]));
        }
        let length = field("content-length").ok_or("no length")?.parse()?;
        if length > self.service.max_message() {
            return Ok((413, 0, vec![]));
        }
        let mut body = vec![0; length];
        r.read_exact(&mut body)?;
        Ok(match self.service.answer(route, &body) {
            Ok(answer) => (200, 0, answer),
            Err(Error::UnknownKey) => (409, 0, vec![]),
            Err(Error::Limited(seconds)) => (429, seconds, vec![]),
            Err(Error::Storage | Error::Oprf(sylvanite::Error::Fault)) => (500, 0, vec![]),
            Err(_) => (400, 0, vec![]),
        })
    }

    fn connection(&self, dir: &Path, mut stream: TcpStream) -> Result<()> {
        stream.set_read_timeout(Some(Duration::from_secs(10)))?;
        stream.set_write_timeout(Some(Duration::from_secs(10)))?;
        let (status, wait, body) = self.answer(&mut BufReader::new(&stream))?;
        if self.service.faulted() {
            let _ = record(dir);
        }
        let head = format!("HTTP/1.1 {status} \r\nContent-Length: {}\r\nRetry-After: {wait}\r\nConnection: close\r\n\r\n", body.len());
        Ok(stream.write_all(&[head.as_bytes(), &body].concat())?)
    }

    /// After a fault of a key it evaluates nothing. It tries to record the fault before each reply, and stops once the record is durable.
    pub fn serve(&self, dir: &Path, listener: &TcpListener, stop: fn()) {
        let work = || {
            for stream in listener.incoming().flatten() {
                let _ = self.connection(dir, stream);
                if self.service.faulted() && record(dir).is_ok() {
                    stop()
                }
            }
        };
        std::thread::scope(|s| (0..16).for_each(|_| drop(s.spawn(work))))
    }
}

#[cfg(not(test))]
fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(|a| &a[..]).collect::<Vec<_>>()[..] {
        ["init", dir] => println!("token {}\nkey {}", init(dir.as_ref())?, rotate(dir.as_ref())?),
        ["rotate", dir] => println!("key {}", rotate(dir.as_ref())?),
        ["serve", dir, tenant, at] => {
            let (server, listener) = (open(dir.as_ref(), tenant)?, TcpListener::bind(at)?);
            record_panics(dir.into());
            server.serve(dir.as_ref(), &listener, || std::process::exit(2))
        }
        _ => return Err("init DIR | rotate DIR | serve DIR TENANT ADDRESS".into()),
    }
    Ok(())
}
