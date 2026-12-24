//! What each command asks the kernel to put on the disk, and in which order.

use crate::home::{hex, write};
use crate::options::Options;
use crate::{Result, commands, lifecycle};
use std::cell::RefCell;
use std::ffi::{c_int, c_long};
use std::path::{Path, PathBuf};
use tf_core::prg::os_random;

thread_local! {
    static SYNCED: RefCell<Vec<PathBuf>> = const { RefCell::new(Vec::new()) };
}

unsafe extern "C" {
    safe fn syscall(number: c_long, fd: c_int) -> c_long;
}

/// These take the place of the C library's functions in the tests of this crate.
#[unsafe(no_mangle)]
extern "C" fn fsync(fd: c_int) -> c_int {
    SYNCED.with_borrow_mut(|synced| synced.extend(std::fs::read_link(format!("/proc/self/fd/{fd}"))));
    syscall(74, fd) as c_int
}

#[unsafe(no_mangle)]
extern "C" fn fdatasync(fd: c_int) -> c_int {
    fsync(fd)
}

/// The files and directories below `root` that this thread has synced since the last call.
pub fn synced(root: &Path) -> String {
    let names = SYNCED.take().into_iter().map(|path| path.strip_prefix(root).unwrap().display().to_string());
    names.collect::<Vec<_>>().join(" ")
}

/// The directories `name0` to `name2` of three parties.
fn homes(root: &Path, name: &str) {
    let [a, b, c] = os_random();
    let (host, keys) = (std::net::Ipv4Addr::new(127, 1 + a % 250, b, c), os_random::<96>());
    for i in 0..3 {
        let home = root.join(format!("{name}{i}"));
        std::fs::create_dir_all(&home).unwrap();
        let addresses = format!("addresses = {host}:4000, {host}:4001, {host}:4002");
        let config = format!("party = {i}\nmembers = a, b, c\n{addresses}\nreuse-rule = overlap");
        write(&home.join("config"), config.as_bytes()).unwrap();
        for j in (0..3).filter(|&j| j != i) {
            write(&home.join(format!("channel-{j}.key")), &keys[32 * (i + j - 1)..][..32]).unwrap();
        }
    }
}

/// Runs a command at three parties, and returns what the first one synced. `@` stands for the root and
/// `#` for the party.
fn together(root: &Path, command: fn(Options) -> Result<()>, arguments: &str) -> String {
    let mut logs = tf_net::memory::run(3, |net| {
        let arguments = arguments.replace('@', root.to_str().unwrap()).replace('#', &net.me().to_string());
        command(Options::from_arguments(arguments.split(' ').map(String::from)).unwrap()).unwrap();
        synced(root)
    });
    logs.remove(0)
}

#[test]
fn secrets_and_decisions_reach_the_disk_before_anything_relies_on_them() {
    let root = &std::env::temp_dir().canonicalize().unwrap().join(format!("tf-{}", hex(&os_random::<8>())));
    ["old", "new"].iter().for_each(|name| homes(root, name));
    assert_eq!(together(root, commands::keygen, "--home @/old# --threshold 2"), "old0/share.key old0");
    assert_eq!(together(root, commands::presign, "--home @/old#"), "old0/store old0 old0/store");

    let name = root.join("old0/presignatures").read_dir().unwrap().next().unwrap().unwrap().file_name();
    let sign =
        format!("--home @/old# --presignature {} --message @/old0/config --signature @/#", name.display());
    assert_eq!(together(root, commands::sign, &sign), "old0/store old0/store");

    let reshare = "--home @/new# --old-home @/old# --threshold 2 --public-key @/old#/public.key";
    let saved = "new0/share.key new0 new0/store new0 new0/share.key new0  ";
    let erased = "old0 old0/share.retired old0/store old0/channel-1.key old0/channel-2.key";
    assert_eq!(together(root, lifecycle::reshare, reshare), saved.to_string() + erased);
    std::fs::remove_dir_all(root).unwrap();
}
