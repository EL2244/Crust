//! The password host's small duties: file names and contents, keys of other suites, lengths and counts.
mod common;
use common::{Fixed, Rng};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering::SeqCst};
use sylvanite::passwords::*;
use sylvanite::{P192T, Suite, V192, V192T, add_check};
use sylvanite_pw::hashing::frame;

thread_local!(static SHORT: Cell<bool> = const { Cell::new(false) });

/// Has no block of Argon2id's size while memory is short.
struct Tight;
unsafe impl GlobalAlloc for Tight {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if SHORT.get() && l.size() >= 19 << 20 { std::ptr::null_mut() } else { unsafe { System.alloc(l) } }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) }
    }
}
#[global_allocator]
static A: Tight = Tight;

/// Counts the steps that draw at one time, and their maximum. A step waits for as many as are expected, then a moment more.
struct Slow<'a>(&'a [AtomicU32; 2], u32);
impl sylvanite::vectors::Unmixed for Slow<'_> {}
impl sylvanite::Coins for Slow<'_> {
    fn coins(&mut self, _: &mut [u8]) -> std::result::Result<(), sylvanite::Error> {
        self.0[1].fetch_max(self.0[0].fetch_add(1, SeqCst) + 1, SeqCst);
        _ = (0..500).find(|&i| (std::thread::sleep(std::time::Duration::from_millis(10)), i >= 20 && self.0[1].load(SeqCst) >= self.1).1);
        self.0[0].fetch_sub(1, SeqCst);
        Err(sylvanite::Error::Rng)
    }
}

#[test]
fn the_files_of_a_directory() {
    let dir = std::env::temp_dir().join(format!("pw-files-{}", std::process::id()));
    let d = Directory::create(dir.clone()).unwrap();
    assert!(Directory::create(dir.clone()).is_err() && Directory::open(dir.clone()).is_err());
    d.swap(b"ann", None, Some(b"record")).unwrap();
    std::fs::write(dir.join("other"), b"").unwrap();
    let mut names: Vec<_> = dir.read_dir().unwrap().map(|f| f.unwrap().file_name().into_string().unwrap()).collect();
    names.sort();
    let filler = format!("{:0>64}", "filler");
    assert_eq!(names, [filler.clone(), hex::encode(frame(b"file").put(b"ann").hash(32)), "in-use.lock".into(), "other".into()]);
    assert_eq!(std::fs::read(dir.join(filler)).unwrap(), [0; 256]);
    assert_eq!(d.values().unwrap().map(Result::unwrap).collect::<Vec<_>>(), [b"record"]);
    // Leftovers from a crash do not stop a write, and a record that goes during a read is absent.
    let file = dir.join(&names[1]);
    std::fs::write(file.with_extension("tmp"), b"").unwrap();
    d.swap(b"ann", Some(b"record"), Some(b"new")).unwrap();
    std::thread::scope(|t| {
        let churn = t.spawn(|| (0..20_000).for_each(|_| std::fs::remove_file(&file).and_then(|()| std::fs::write(&file, b"")).unwrap()));
        while !churn.is_finished() {
            d.get(b"ann").unwrap();
        }
    });
    drop(d);
    std::fs::remove_file(dir.join(&names[0])).unwrap();
    assert!(Directory::open(dir.clone()).is_err());
    std::fs::remove_dir_all(dir).unwrap();
}
type Result<T> = std::io::Result<T>;

#[test]
fn keys_lengths_and_counts() {
    let rng = &mut Rng::new(1);
    let (sk, pk) = SecretKey::generate::<P192T>(rng).unwrap();
    assert_eq!(SecretKey::generate::<V192>(rng).err(), Some(Error::UnknownKey));
    assert_eq!(Key::validate::<V192T>(&pk, sk.key_ref()).err(), Some(Error::UnknownKey));
    assert_eq!(SecretKey::from_bytes(&add_check(&[9; 60]).unwrap()).err(), Some(Error::Malformed));
    let service = |keys| Service::new(b"shop", keys, Quota::accounts(), Quota::moves());
    assert_eq!(service(vec![sk.clone(), sk.clone()]).err(), Some(Error::Malformed));
    assert_eq!(service(vec![]).unwrap().max_message(), 6000);
    let s = service(vec![sk.clone(), SecretKey::generate::<V192T>(rng).unwrap().0]).unwrap();
    assert_eq!(s.max_message(), 2 * P192T::MAX_REQUEST_LEN.max(V192T::MAX_REQUEST_LEN) + 6000);
    let message = |kref: &[u8], n: usize| [&[0; 32][..], &[kref.len() as u8], kref, &(n as u32).to_be_bytes(), &vec![0; n]].concat();
    assert_eq!([(1 << 23) - 38, (1 << 23) - 37].map(|n| s.answer(Route::Evaluate, &message(b"", n))), [Err(Error::UnknownKey), Err(Error::Malformed)]);
    // A move that both quotas refuse waits for the earlier one.
    for waits in [[5000, 9000], [9000, 5000]] {
        let [a, b] = waits.map(|every_ms| Quota::new([Rate { burst: 0, every_ms }; 2], 9));
        let s = Service::new(b"shop", vec![sk.clone()], a, b).unwrap();
        assert_eq!(s.answer(Route::Move, &message(sk.key_ref(), P192T::MIN_REQUEST_LEN)), Err(Error::Limited(5)));
    }

    let (key, local, ledger) = (Key::validate::<P192T>(&pk, sk.key_ref()).unwrap(), Memory::default(), Arc::new(Memory::default()));
    let open = |keys| Door::open(b"shop", keys, Stretch::MIN, Memory::default(), &local, Failures::new(ledger.clone()).with_rate(Rate { burst: 1, every_ms: 5000 }, || 0));
    assert_eq!(open(vec![key.clone()]).err(), Some(Error::Storage));
    assert_eq!([init(&local, rng), init(&local, rng)], [Ok(()), Err(Error::Conflict)]);
    assert_eq!(open(vec![]).err(), Some(Error::UnknownKey));
    let d = open(vec![key.clone()]).unwrap();
    assert_eq!((d.stopped(), d.retired()), (None, 0));
    let long = vec![0; 1 << 20];
    assert_eq!([d.check(&long, b"", rng).err(), d.check(b"a", &long, rng).err(), d.change(b"a", b"", &long, rng).err()], [Some(Error::Malformed); 3]);
    d.records().swap(b"old", None, Some(&[2, 0])).unwrap();
    assert_eq!([d.reset(&long, b"", rng).err(), d.check(b"old", &long, rng).err(), d.change(b"old", b"", &long, rng).err()], [Some(Error::Malformed); 3]);
    // A first step holds no unit of the count while it computes.
    for slots in [1, 2] {
        let roomy = Failures::in_memory().with_rate(Rate { burst: 2, every_ms: 1 }, || 0);
        let (d, inside) = (Door::open(b"shop", vec![key.clone()], Stretch::MIN, Memory::default(), &local, roomy).unwrap().with_slots(slots), Default::default());
        std::thread::scope(|t| (0..3).for_each(|_| _ = t.spawn(|| d.check(b"a", b"", &mut Slow(&inside, slots as u32)).is_err())));
        assert_eq!(inside[1].load(SeqCst), slots as u32);
    }
    let d = d.with_imports(Stretch::MIN);
    SHORT.set(true);
    assert_eq!(d.check(b"a", b"", rng).err(), Some(Error::Memory));
    ledger.swap(b"failures", ledger.get(b"failures").unwrap().as_deref(), Some(&5000u64.to_be_bytes())).unwrap();
    assert_eq!(d.stopped(), Some(5));
}

/// Calls that begin while a last step holds a unit, also the only one, wait rather than being refused. A change is not a move.
#[test]
fn steps_take_and_leave_the_unit() {
    let rng = &mut Rng::new(2);
    let (sk, pk) = SecretKey::generate::<P192T>(rng).unwrap();
    let (key, local) = (Key::validate::<P192T>(&pk, sk.key_ref()).unwrap(), Memory::default());
    init(&local, rng).unwrap();
    for burst in [1, 3] {
        let units = Failures::in_memory().with_rate(Rate { burst, every_ms: 1000 }, || 0);
        let d = Door::open(b"shop", vec![key.clone()], Stretch::MIN, Memory::default(), &local, units).unwrap().with_slots(2);
        let s = Service::new(b"shop", vec![sk.clone()], Quota::accounts(), Quota::moves()).unwrap();
        std::thread::scope(|t| {
            let work = t.spawn(|| {
                let mut routes = vec![];
                let mut service = |r, m: &[u8]| (routes.push(r), s.answer(r, m)).1;
                d.finish(d.enrol(b"a", b"p", rng).unwrap(), &mut service, rng).unwrap();
                d.finish(d.change(b"a", b"p", b"q", rng).unwrap(), &mut service, rng).unwrap();
                d.finish(d.check(b"a", b"q", rng).unwrap(), &mut service, rng).unwrap();
                assert_eq!(routes, [Route::Evaluate; 4]);
            });
            while !work.is_finished() {
                assert_eq!(d.check(b"b", b"", &mut Fixed(vec![])).err(), Some(Error::Oprf(sylvanite::Error::Rng)));
            }
        });
    }
}
