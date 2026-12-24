mod common;
use common::*;
use std::{cell::{Cell, RefCell}, rc::Rc};
use sylvanite::*;

/// A record that outlives clients, with faults: reads fail, writes fail after taking effect or without.
#[derive(Clone, Default)]
struct Disk(Rc<RefCell<(Vec<u8>, bool, Option<bool>)>>);

impl Store for Disk {
    fn lock(&mut self) -> bool {
        true
    }
    fn release(&mut self) {}
    fn read(&mut self) -> Option<Vec<u8>> {
        let d = self.0.borrow();
        (!d.1).then(|| d.0.clone())
    }
    fn swap(&mut self, old: &[u8], record: &[u8]) -> bool {
        let mut d = self.0.borrow_mut();
        assert_eq!(d.0, old);
        if d.2 != Some(false) {
            d.0 = record.to_vec();
        }
        d.2.is_none()
    }
}

impl Disk {
    fn count(&self) -> u8 {
        self.0.borrow().0.get(8).copied().unwrap_or(0)
    }
    fn faults(&self, read: bool, write: Option<bool>) {
        let mut d = self.0.borrow_mut();
        (d.1, d.2) = (read, write);
    }
}

fn session<S: Suite>() {
    let rng = &mut Rng::new(1);
    let (server, pk) = Server::<S>::generate(rng).unwrap();
    let (r, info) = (server.key_ref(), if S::TAGGED { &b"tag"[..] } else { b"" });
    let inputs: Vec<_> = (0..S::OUTPUTS).map(|i| vec![i as u8; 5]).collect();
    let mut c = Client::<S, _>::open(MemoryStore::default(), Limits::default(), &[r.as_bytes()]).unwrap();
    assert_eq!(c.validate(&pk), Ok(vec![]));
    let trusted = |s| Client::<S, _>::open_trusted(s, Limits::default(), &[Validated::from_protected_storage(r.as_bytes())]).unwrap();
    let mut c = trusted(c.into_store());
    let short = c.validate(&pk).unwrap();
    assert_eq!(short, PublicKey::<S>::shorten(&pk).unwrap());
    let mut c = trusted(c.into_store());
    c.load(&short).unwrap();
    let (request, job) = c.blind(&refs(&inputs), info, 1000, rng).unwrap();
    let out = c.finalize(&job, &server.blind_evaluate(&request, info).unwrap(), 1000).unwrap();
    assert!(out.len() == S::OUTPUTS && out.iter().zip(&inputs).all(|(y, x)| *y == server.evaluate(x, info).unwrap()));
}
each_suite!(session);

#[test]
fn limit_list_and_faults() {
    use ClientError::*;
    let (rng, disk) = (&mut Rng::new(3), Disk::default());
    let (server, pk) = Server::<P192T>::generate(rng).unwrap();
    let r = &server.key_ref().as_bytes()[..].to_vec();
    let limits = |limit, burst, period| Limits { limit, burst, period };
    let open = || Client::<P192T, _>::open_trusted(disk.clone(), limits(2, 2, 100), &[Validated::from_protected_storage(r)]).unwrap();
    for l in [limits(1025, 1, 1), limits(1, 2, 1), limits(1, 1, 0)] {
        assert!(Client::<P192T, _>::open(disk.clone(), l, &[r]).is_none());
    }
    assert!(Client::<P192T, _>::open(disk.clone(), limits(2, 2, 100), &[]).is_none());
    let (mut c, short) = (open(), PublicKey::<P192T>::shorten(&pk).unwrap());
    let loaded = || {
        let mut c = open();
        c.load(&short).unwrap();
        c
    };
    assert_eq!(Client::<P192T, _>::open(disk.clone(), limits(2, 2, 100), &[r]).unwrap().load(&short), Err(Unknown));
    assert_eq!(Client::<P192T, _>::open(disk.clone(), limits(2, 2, 100), &[&r[1..], r]).unwrap().validate(&pk), Err(Key));
    assert_eq!((c.validate(&pk[1..]), c.validate(&vec![0; 1 << 20])), (Err(Key), Err(Key)));
    assert_eq!(c.blind(&[b"x"], b"", 500, rng).err(), Some(Unknown));
    c.load(&short).unwrap();
    assert_eq!(c.validate(&[]), Ok(vec![]));
    assert_eq!(c.blind(&[b"x", b"y"], b"", 500, rng).err(), Some(Input));
    // A refused response counts; open, cancelled and good jobs do not.
    let (_, job) = c.blind(&[b"x"], b"", 500, rng).unwrap();
    assert_eq!((disk.count(), c.finalize(&job, b"", 500).err(), disk.count()), (0, Some(Verify), 1));
    assert_eq!((c.finalize(&job, b"", 500).err(), c.cancel(job)), (Some(Unknown), Err(Unknown)));
    let (_, job) = c.blind(&[b"x"], b"", 500, rng).unwrap();
    c.cancel(job).unwrap();
    let (request, job) = c.blind(&[b"x"], b"", 500, rng).unwrap();
    let response = server.blind_evaluate(&request, b"").unwrap();
    // No check without a durable count; the job stays open.
    disk.faults(true, None);
    assert_eq!(c.finalize(&job, b"", 500).err(), Some(Store));
    assert_eq!((c.finalize(&job, &response, 500).err(), c.blind(&[b"x"], b"", 500, rng).err()), (Some(Store), Some(Store)));
    disk.faults(false, None);
    c.finalize(&job, &response, 500).unwrap();
    assert_eq!(disk.count(), 1);
    for fault in [false, true] {
        let mut c = loaded();
        let (_, job) = c.blind(&[b"x"], b"", 500, rng).unwrap();
        disk.faults(false, Some(fault));
        assert_eq!(c.finalize(&job, b"", 500).err(), Some(Store));
        disk.faults(false, None);
    }
    // A restart and an earlier clock keep the count; a later period resets it, and the burst.
    let mut c = loaded();
    assert_eq!(c.blind(&[b"x"], b"", 599, rng).err(), Some(Limit));
    assert_eq!(c.blind(&[b"x"], b"", 0, rng).err(), Some(Limit));
    for now in [600, 600, 700] {
        let (_, job) = c.blind(&[b"x"], b"", now, rng).unwrap();
        assert_eq!(c.finalize(&job, b"", now).err(), Some(Verify));
    }
    assert_eq!(disk.count(), 1);
    assert_eq!(c.blind(&[b"x"], b"", 800, &mut Fixed(vec![0; 8])).err(), Some(Blind));
    assert_eq!(c.blind(&[b"x"], b"", 800, &mut Fixed(vec![])).err(), Some(Blind));
    let (_, foreign) = c.blind(&[b"x"], b"", 800, rng).unwrap();
    assert_eq!(open().cancel(foreign), Err(Unknown));
}

/// A lock that fails at once if it is held.
struct Flag(Rc<Cell<bool>>, MemoryStore);

impl Store for Flag {
    fn lock(&mut self) -> bool {
        !self.0.replace(true)
    }
    fn release(&mut self) {
        self.0.set(false)
    }
    fn read(&mut self) -> Option<Vec<u8>> {
        self.1.read()
    }
    fn swap(&mut self, old: &[u8], new: &[u8]) -> bool {
        self.1.swap(old, new)
    }
}

#[test]
fn failed_lock_is_not_released() {
    let (rng, held) = (&mut Rng::new(4), Rc::new(Cell::new(true)));
    let (server, pk) = Server::<P192T>::generate(rng).unwrap();
    let mut c = Client::<P192T, _>::open(Flag(held.clone(), MemoryStore::default()), Limits::default(), &[server.key_ref().as_bytes()]).unwrap();
    c.validate(&pk).unwrap();
    let (request, job) = c.blind(&[b"x"], b"", 0, rng).unwrap();
    let response = server.blind_evaluate(&request, b"").unwrap();
    assert_eq!((c.finalize(&job, &response, 0).err(), held.get()), (Some(ClientError::Store), true));
    held.set(false);
    assert_eq!((c.finalize(&job, &response, 0).err(), held.get()), (None, false));
}

/// Finalize reads and writes under one lock, and a job serves no other client.
#[test]
fn one_lock_for_read_and_write() {
    struct Log(String, MemoryStore);
    impl Store for Log {
        fn lock(&mut self) -> bool {
            (self.0.push('('), true).1
        }
        fn release(&mut self) {
            self.0.push(')')
        }
        fn read(&mut self) -> Option<Vec<u8>> {
            (self.0.push('r'), self.1.read()).1
        }
        fn swap(&mut self, old: &[u8], new: &[u8]) -> bool {
            (self.0.push('w'), self.1.swap(old, new)).1
        }
    }
    let rng = &mut Rng::new(4);
    let (server, pk) = Server::<P192T>::generate(rng).unwrap();
    let mut c = Client::<P192T, _>::open(Log(String::new(), MemoryStore::default()), Limits::default(), &[server.key_ref().as_bytes()]).unwrap();
    c.validate(&pk).unwrap();
    let (request, job) = c.blind(&[b"x"], b"", 0, rng).unwrap();
    let mut other = Client::<P192T, _>::open(MemoryStore::default(), Limits::default(), &[server.key_ref().as_bytes()]).unwrap();
    other.validate(&pk).unwrap();
    assert_eq!(c.cancel(other.blind(&[b"x"], b"", 0, rng).unwrap().1), Err(ClientError::Unknown));
    c.finalize(&job, &server.blind_evaluate(&request, b"").unwrap(), 0).unwrap();
    assert_eq!(c.into_store().0, "r(rww)");
}

#[test]
fn file_store() {
    let dir = std::env::temp_dir().join(format!("sylvanite-client-{}", std::process::id()));
    let mut s = FileStore::open(dir.clone()).unwrap();
    assert!(s.lock() && s.read() == Some(vec![]));
    std::os::unix::fs::symlink(dir.join("other"), dir.join("record.tmp")).unwrap();
    assert!(s.swap(b"", b"ab") && !dir.join("other").exists() && !s.swap(b"", b"x") && s.swap(b"ab", b"abc"));
    s.release();
    assert!(!s.swap(b"abc", b"x"));
    // Stores on one directory, under any name, lose no write.
    let add = |d: std::path::PathBuf| std::thread::spawn(move || {
        let mut s = FileStore::open(d).unwrap();
        for _ in 0..20 {
            assert!(s.lock());
            let old = s.read().unwrap();
            assert!(s.swap(&old, &[&old[..], b"."].concat()));
            s.release();
        }
    });
    for t in [add(dir.clone()), add(dir.join("."))] {
        t.join().unwrap();
    }
    assert!(s.lock() && s.read().unwrap().len() == 43 && s.swap(&[&b"abc"[..], &[b'.'; 40]].concat(), b"abc"));
    drop(s);
    assert_eq!(FileStore::open(dir.clone()).unwrap().read(), Some(b"abc".to_vec()));
    std::fs::write(dir.join("record"), b"").unwrap();
    let mut s = FileStore::open(dir.clone()).unwrap();
    assert!(s.lock() && s.read().is_none() && !s.swap(b"", b"x"));
    std::fs::set_permissions(&dir, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();
    assert!(FileStore::open(dir.clone()).is_err());
    // A directory that is missing holds no record, not an empty one.
    std::fs::remove_dir_all(dir).unwrap();
    assert_eq!(s.read(), None);
    let mut m = MemoryStore::default();
    assert!(m.swap(b"", b"a") && !m.swap(b"", b"b") && m.read() == Some(b"a".to_vec()));
}
