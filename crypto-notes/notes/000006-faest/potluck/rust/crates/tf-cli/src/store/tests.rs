use super::*;
use faest::{EM_128F, Scheme, SecretKey, Variant};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::sync::{PoisonError, RwLock, RwLockReadGuard};
use tf_core::Prg;
use tf_threshold::keygen;

const SCHEME: Scheme = Scheme { params: EM_128F, variant: Variant::Prime };
const SIDS: [Sid; 2] = [[1; 32], [2; 32]];

fn record(number: u8) -> (Sid, SecretBytes) {
    ([number; 32], vec![0xa0 + number; 200].into())
}

fn is_refused<T>(result: &Result<T>) -> bool {
    matches!(result, Err(Error::Refused(_)))
}

/// Damaged copies of `valid`: cut short, extended, or with one byte changed.
fn mutations(valid: &[u8]) -> impl Iterator<Item = Vec<u8>> {
    let mut prg = Prg::new([7; 32]);
    (0..1000).map(move |case| {
        let mut bytes = valid.to_vec();
        let at = usize::from_le_bytes(prg.bytes()) % valid.len();
        let change = prg.bytes::<1>()[0].max(1);
        match case % 4 {
            0 => bytes.truncate(at),
            1 => bytes.resize(valid.len() + usize::from(change), change),
            _ => bytes[at] ^= change,
        }
        bytes
    })
}

/// Keeps the test that forks from inheriting, and so prolonging, another test's file lock.
static OPEN_FILES: RwLock<()> = RwLock::new(());

/// A store file that holds records 1 and 2.
struct Fixture {
    path: PathBuf,
    key: KeyShare,
    _open_file: RwLockReadGuard<'static, ()>,
}

impl Fixture {
    fn new() -> Self {
        let name = format!("tf-store-{:x}", u128::from_le_bytes(tf_core::prg::os_random()));
        let _open_file = OPEN_FILES.read().unwrap_or_else(PoisonError::into_inner);
        let key = keygen::split(&SecretKey::generate(SCHEME), 2, 2).unwrap().remove(0);
        let fixture = Self { path: std::env::temp_dir().join(name), key, _open_file };
        fixture.open().insert(&[1, 2].map(record)).unwrap();
        fixture
    }

    fn open(&self) -> FileStore {
        FileStore::open(&self.path, &self.key).unwrap()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_file(&self.path).unwrap();
    }
}

#[test]
fn a_discarded_secret_is_gone_from_the_file() {
    let fixture = Fixture::new();
    let store = fixture.open();
    assert_eq!(store.ready(), SIDS);
    assert_eq!(*store.read(SIDS[0]).unwrap(), *record(1).1);
    store.discard(&SIDS[..1]).unwrap();
    assert!(!fs::read(&fixture.path).unwrap().windows(8).any(|bytes| bytes == [0xa1; 8]));
    assert_eq!(fs::metadata(&fixture.path).unwrap().permissions().mode() & 0o077, 0);
}

#[test]
fn erasure_survives_a_restart() {
    let fixture = Fixture::new();
    fixture.open().discard(&SIDS[..1]).unwrap();
    let store = fixture.open();
    assert!(is_refused(&store.read(SIDS[0])));
    for repeated in [&[record(2)][..], &[3, 3].map(record)] {
        assert!(is_refused(&store.insert(repeated)));
    }
    assert_eq!(store.ready(), SIDS[1..]);
}

#[test]
fn a_store_opens_only_once_and_only_for_its_own_share() {
    let fixture = Fixture::new();
    let store = fixture.open();
    assert!(is_refused(&FileStore::open(&fixture.path, &fixture.key)));
    drop(store);
    let secret = SecretKey::generate(SCHEME);
    let [shares, other_split] = [(); 2].map(|_| keygen::split(&secret, 2, 2).unwrap());
    fs::remove_file(&fixture.path).unwrap();
    FileStore::open(&fixture.path, &shares[0]).unwrap();
    assert!([&shares[1], &other_split[0]].iter().all(|key| is_refused(&FileStore::open(&fixture.path, key))));
}

/// The child inherits the records and the lock, so it could otherwise use each presignature again.
#[test]
fn a_forked_process_cannot_use_the_store() {
    unsafe extern "C" {
        fn fork() -> i32;
        safe fn _exit(status: i32) -> !;
        safe fn waitpid(child: i32, status: &mut i32, options: i32) -> i32;
    }
    let store = Fixture::new().open();
    let _no_open_files = OPEN_FILES.write();
    // SAFETY: the child takes no lock but the allocator's, which glibc resets, and then exits.
    let child = unsafe { fork() };
    if child == 0 {
        _exit(store.read(SIDS[0]).is_ok().into());
    }
    let mut status = -1;
    assert_eq!((waitpid(child, &mut status, 0), status), (child, 0));
    assert!(store.read(SIDS[0]).is_ok());
}

#[test]
fn an_interrupted_discard_loses_only_its_own_record() {
    let fixture = Fixture::new();
    let before = fs::read(&fixture.path).unwrap();
    fixture.open().discard(&SIDS[..1]).unwrap();
    let after = fs::read(&fixture.path).unwrap();
    for cut in 512..1024 {
        for torn in [[&after[..cut], &before[cut..]].concat(), [&before[..cut], &after[cut..]].concat()] {
            fs::write(&fixture.path, &torn).unwrap();
            assert_eq!(fixture.open().ready(), SIDS[usize::from(torn != before)..]);
        }
    }
}

#[test]
fn an_interrupted_insert_leaves_a_usable_store() {
    let fixture = Fixture::new();
    let whole = fs::read(&fixture.path).unwrap();
    fs::write(&fixture.path, &whole[..whole.len() - 100]).unwrap();
    drop(fixture.open());
    assert!(fs::read(&fixture.path).unwrap()[whole.len() - SLOT..].iter().all(|&byte| byte == 0));
    fixture.open().insert(&[record(3)]).unwrap();
    assert_eq!(fixture.open().ready(), [SIDS[0], [3; 32]]);
}

#[test]
fn a_binding_survives_a_restart_and_an_interrupted_repeat() {
    let fixture = Fixture::new();
    fixture.open().bind(SIDS[0], [0; 32]).unwrap();
    assert_eq!(fixture.open().ready(), SIDS[1..]);
    fixture.open().bind(SIDS[0], [0; 32]).unwrap();
    let whole = fs::read(&fixture.path).unwrap();
    for damaged in mutations(&whole).chain([whole.clone()]) {
        fs::write(&fixture.path, damaged).unwrap();
        let store = FileStore::open(&fixture.path, &fixture.key);
        assert!(store.and_then(|store| store.bind(SIDS[0], [1; 32])).is_err());
    }
}

/// The record is no longer listed, so nobody could discard it.
#[test]
fn an_interrupted_binding_leaves_no_secret_behind() {
    let fixture = Fixture::new();
    let before = fs::read(&fixture.path).unwrap();
    fixture.open().bind(SIDS[0], [1; 32]).unwrap();
    fs::write(&fixture.path, [&fs::read(&fixture.path).unwrap()[..600], &before[600..]].concat()).unwrap();
    assert_eq!(fixture.open().held(), SIDS[1..]);
    assert!(!fs::read(&fixture.path).unwrap().windows(8).any(|bytes| bytes == [0xa1; 8]));
}

#[test]
fn one_of_many_racing_messages_wins() {
    let fixture = Fixture::new();
    let store = &fixture.open();
    let winners = std::thread::scope(|scope| {
        let racers: Vec<_> = (0..16).map(|i| scope.spawn(move || store.bind(SIDS[0], [i; 32]))).collect();
        racers.into_iter().flat_map(|racer| racer.join().unwrap()).count()
    });
    assert_eq!(winners, 1);
}

#[test]
fn the_file_does_not_grow_with_the_number_of_signatures() {
    let fixture = Fixture::new();
    for i in 3..40 {
        let store = fixture.open();
        store.insert(&[record(i)]).unwrap();
        store.discard(&[[i; 32]]).unwrap();
    }
    assert_eq!((fs::read(&fixture.path).unwrap().len(), fixture.open().held()), (4 * 512, SIDS.to_vec()));
}

#[test]
fn a_copied_record_cannot_escape_its_binding() {
    let fixture = Fixture::new();
    let before = fs::read(&fixture.path).unwrap();
    fixture.open().bind(SIDS[0], [1; 32]).unwrap();
    fs::write(&fixture.path, [&fs::read(&fixture.path).unwrap(), &before[512..1024]].concat()).unwrap();
    assert!(is_refused(&FileStore::open(&fixture.path, &fixture.key)));
}

#[test]
fn damage_never_revives_a_record() {
    let fixture = Fixture::new();
    fixture.open().discard(&SIDS[..1]).unwrap();
    for damaged in mutations(&fs::read(&fixture.path).unwrap()) {
        fs::write(&fixture.path, damaged).unwrap();
        assert!(
            !FileStore::open(&fixture.path, &fixture.key).is_ok_and(|store| store.ready().contains(&SIDS[0]))
        );
    }
}

#[test]
fn nothing_is_released_once_a_write_has_failed() {
    // The first device fails the write, and the second fails only the flush.
    for (device, repeated) in [("/dev/full", false), ("/dev/null", false), ("/dev/null", true)] {
        let fixture = Fixture::new();
        let store = fixture.open();
        if repeated {
            store.bind(SIDS[0], [7; 32]).unwrap();
        }
        let device = OpenOptions::new().write(true).open(device).unwrap();
        let file = std::mem::replace(&mut store.state().file, device);
        assert!(matches!(store.bind(SIDS[0], [7; 32]), Err(Error::Io(_))));
        store.state().file = file;
        assert!(store.bind(SIDS[0], [7; 32]).is_err() && store.read(SIDS[0]).is_err());
        assert!(store.read(SIDS[1]).is_err() && store.owner().is_err());
    }
}

#[test]
fn a_secret_must_fit_in_its_slot() {
    let fixture = Fixture::new();
    let insert = |length| fixture.open().insert(&[([3; 32], vec![3; length].into())]);
    assert!(is_refused(&insert(MAX_SECRET + 1)));
    let pair = [([3; 32], vec![3; 1].into()), ([4; 32], vec![4; MAX_SECRET + 1].into())];
    assert!(is_refused(&fixture.open().insert(&pair)));
    insert(MAX_SECRET).unwrap();
    assert_eq!(*fixture.open().read([3; 32]).unwrap(), [3; MAX_SECRET]);
}

#[test]
fn nothing_is_bound_in_a_file_that_an_equal_copy_has_replaced() {
    for keep_original in [false, true] {
        let fixture = Fixture::new();
        let (store, original) = (fixture.open(), fixture.path.with_extension("original"));
        fs::rename(&fixture.path, &original).unwrap();
        fs::copy(&original, &fixture.path).unwrap();
        if !keep_original {
            fs::remove_file(&original).unwrap();
        }
        assert!(is_refused(&store.bind(SIDS[0], [7; 32])) && store.read(SIDS[0]).is_err());
        fixture.open().bind(SIDS[0], [8; 32]).unwrap();
        assert_eq!(fs::remove_file(&original).is_ok(), keep_original);
    }
}

#[test]
fn used_presignatures_are_counted_until_they_are_discarded() {
    let fixture = Fixture::new();
    let store = fixture.open();
    store.bind(SIDS[0], [0; 32]).unwrap();
    assert_eq!(store.count(), 2);
    store.discard(&SIDS).unwrap();
    assert_eq!(store.count(), 0);
}

#[test]
fn an_erased_slot_is_used_again_without_a_restart() {
    let fixture = Fixture::new();
    let (store, length) = (fixture.open(), || fs::metadata(&fixture.path).unwrap().len());
    let before = length();
    store.discard(&SIDS[..1]).and(store.insert(&[record(3)])).unwrap();
    assert_eq!(length(), before);
}

#[test]
fn a_record_from_another_shares_store_is_erased() {
    let key = keygen::split(&SecretKey::generate(SCHEME), 2, 2).unwrap().remove(0);
    let fixture = Fixture::new();
    let records = fs::read(&fixture.path).unwrap().split_off(512);
    fs::remove_file(&fixture.path).unwrap();
    drop(FileStore::open(&fixture.path, &key).unwrap());
    fs::write(&fixture.path, [fs::read(&fixture.path).unwrap(), records].concat()).unwrap();
    assert!(FileStore::open(&fixture.path, &key).unwrap().held().is_empty());
}
