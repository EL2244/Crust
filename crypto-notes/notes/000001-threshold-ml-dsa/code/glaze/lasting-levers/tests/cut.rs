//! A drop that is cut short. The test stands alone, since a new process holds the locks of other tests for a moment.
#[allow(dead_code)]
mod common;
use common::host::Disk;
use std::path::Path;

#[test]
fn a_drop_takes_the_name_before_it_overwrites() {
    let open = |path: &Path| Disk::folder(path, [0; 2]).expect("a folder");
    if let Some(path) = std::env::var_os("CUT_DROP") {
        return assert!(open(path.as_ref()).drop_store().is_err());
    }
    // This test runs again in a second process, which drops the store and can write no file past its first block.
    let (path, cut) =
        (harness::seed::folder("glaze-lasting-levers-cut"), "trap '' XFSZ; ulimit -f 1; exec \"$0\"");
    open(&path).write("marks", &[1; 36]).expect("a write");
    open(&path).write("store", &[1; 4096]).expect("a write");
    let mut again = std::process::Command::new("sh");
    again.args(["-c", cut]).arg(std::env::current_exe().expect("a path")).env("CUT_DROP", &path);
    let ended = again.output().expect("a process").status.success();
    let stand = ["store", "new", "marks"].map(|name| path.join(name).is_file());
    std::fs::remove_dir_all(&path).expect("a folder");
    assert_eq!((ended, stand), (true, [false, true, true]));
}
