//! Code common to the fuzz targets of this workspace and of note 000008.

pub mod bits;
pub mod cheaters;
pub mod disk;
pub mod group;
mod input;
pub mod keys;
pub mod primitives;

pub use input::Input;

// The private parts of tf-cli and tf-tcp, under the names that they use for each other.
#[path = "../../crates/tf-cli/src/backend.rs"]
pub mod backend;
#[path = "../../crates/tf-cli/src/commands.rs"]
pub mod commands;
#[path = "../../crates/tf-tcp/src/gcm.rs"]
mod gcm;
#[path = "../../crates/tf-cli/src/home.rs"]
pub mod home;
#[path = "../../crates/tf-cli/src/options.rs"]
pub mod options;
#[path = "../../crates/tf-cli/src/report.rs"]
pub mod report;
#[path = "../../crates/tf-cli/src/reuse.rs"]
pub mod reuse;
#[path = "../../crates/tf-cli/src/store.rs"]
pub mod store;
#[path = "../../crates/tf-tcp/src/sys.rs"]
#[expect(dead_code)]
mod sys;
#[path = "../../crates/tf-cli/src/service"]
pub mod service {
    pub mod coordinator;
    pub mod party;
    mod remote;
    mod stock;
    pub mod wire;

    fn lock<T>(mutex: &std::sync::Mutex<T>) -> std::sync::MutexGuard<'_, T> {
        mutex.lock().unwrap()
    }

    pub fn parse(call: &[u8]) -> Option<wire::Call<'_>> {
        wire::Call::from_bytes(call)
    }
}
pub use backend::Backend;
pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// The FAEST team's library and a signer that breaks rules.
#[path = "../../crates/tf-core/tests/support/differential.rs"]
pub mod differential;
#[path = "../../crates/faest/tests/support/reference.rs"]
pub mod reference;
#[path = "../../crates/faest/tests/support/signer.rs"]
pub mod signer;

use faest::{PublicKey, Scheme, Variant};
use std::path::PathBuf;
use std::sync::OnceLock;

/// One of the eight schemes. The short sets take ten times as long and are drawn less often.
pub fn scheme(input: &mut Input) -> (usize, Scheme) {
    let choice = usize::from(input.byte());
    let index = choice % 4 + if choice < 240 { 0 } else { 4 };
    (index, Scheme::all().nth(index).unwrap())
}

/// Our verdict, which for FAEST v3 must agree with the library at `FAEST_LIBRARY`, if that is set.
pub fn verify(key: &PublicKey, message: &[u8], signature: &[u8]) -> bool {
    static THEIRS: [OnceLock<Option<reference::Reference>>; 9] = [const { OnceLock::new() }; 9];
    let Scheme { params, variant } = key.scheme;
    let load = || std::env::var("FAEST_LIBRARY").ok().map(|path| reference::Reference::load(&path, &params));
    let ours = key.verify(message, signature);
    if let (Variant::V3, Some(theirs)) = (variant, THEIRS[usize::from(params.id())].get_or_init(load)) {
        assert_eq!(ours, theirs.verify(&key.to_bytes(), message, signature), "our verdict and theirs");
    }
    ours
}

/// Makes the system calls of tf-tcp that pass pointers.
pub fn system_calls() {
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let stream = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    assert!(sys::await_connection(&listener, std::time::Duration::from_secs(9)));
    sys::request_keepalive(&stream);
    sys::request_reno(&stream);
    assert_eq!(sys::write_without_waiting(&stream, &[1; 99]).unwrap(), 99);
}

/// Repeats `open` while it finds a file locked. A process that reads `/proc` can keep a closed file alive for a
/// moment, and its lock with it.
pub fn unlocked<T, E: ToString>(open: impl Fn() -> std::result::Result<T, E>) -> std::result::Result<T, E> {
    let locked = |error: &E| ["already open", "in use by"].iter().any(|text| error.to_string().contains(text));
    let pause = || std::thread::sleep(std::time::Duration::from_millis(1));
    (0..99).map(|_| open()).find(|result| !result.as_ref().is_err_and(locked) || (pause(), false).1).unwrap_or_else(open)
}

/// A directory of this process.
pub fn directory() -> PathBuf {
    let path = std::env::temp_dir().join(format!("tf-fuzz-{}", std::process::id()));
    std::fs::create_dir_all(&path).unwrap();
    path
}

/// Replaces the last `N` bytes by the checksum of the others.
pub fn repair<const N: usize>(bytes: &mut [u8], checksum: impl FnOnce(&[u8]) -> [u8; N]) {
    if let Some((body, sum)) = bytes.split_last_chunk_mut() {
        *sum = checksum(body);
    }
}
