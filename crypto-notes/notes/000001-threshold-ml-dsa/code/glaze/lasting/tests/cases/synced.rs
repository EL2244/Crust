//! The syncs of the sample host, for this crate and glaze-lasting-levers. The root of a test names keys, the load, the
//! round of the early test and the length of the file of counts.
use crate::common::host::{Ask, Disk, Making, Refused};
use crate::common::play::*;
use crate::common::{SMALL, hosts};
use crate::syncs::{fail_after, taken};
use crate::{COUNTS, EARLY, keys, load};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;
use own::coordinator::{Pool, commit_request};
use own::error::Abort;
use own::member::Member;
use own::setup;
use own::store::Store;
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;

/// The names in a folder with a store.
const ALL: &str = "(counts lock marks opens store)";

/// A folder for five parties, which goes when the test ends.
struct Folder(PathBuf);

impl Folder {
    fn new() -> Folder {
        let path = harness::seed::folder("glaze-synced-test");
        std::fs::create_dir(&path).expect("a folder");
        Folder(path)
    }

    fn of(&self, i: usize) -> PathBuf {
        self.0.join(i.to_string())
    }

    fn disk(&self, i: usize) -> Disk {
        Disk::folder(&self.of(i), [0; 2]).expect("a folder")
    }

    fn names(&self, i: usize) -> [bool; 2] {
        ["store", "marks"].map(|x| self.of(i).join(x).exists())
    }

    fn seen(&self) -> String {
        taken(&self.0).join(", ")
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn members() -> Vec<Member> {
    let (group, keys) = keys();
    keys.iter().map(|k| Member::of(&group, k).expect("a member")).collect()
}

fn stores() -> Vec<Store> {
    own::deal::stores(SMALL, &members(), &[1; 32]).0
}

fn kept() -> Folder {
    let folder = Folder::new();
    for (i, store) in stores().into_iter().enumerate() {
        let mut disk = folder.disk(i);
        disk.start_setup().and_then(|s| disk.keep(s, store)).expect("a store");
    }
    folder.seen();
    folder
}

fn play(folder: &Folder) -> Play {
    let (group, keys) = keys();
    let hosts = hosts(&group, (0..5).map(|i| folder.disk(i)).collect(), keys);
    Play::on((group, hosts), 1, 1)
}

fn disk_failed<T>(x: Result<T, Refused>) -> bool {
    matches!(x, Err(Refused::Disk(_)))
}

#[test]
fn a_file_is_synced_whole_before_it_takes_its_name_and_the_folder_after() {
    let (folder, size) = (Folder::new(), Store::size(&SMALL, 5));
    let mut disk = Disk::folder(&folder.of(0), [1, 1]).expect("a folder");
    assert_eq!(
        folder.seen(),
        format!("(0), (lock), new {COUNTS}, (counts lock), new 40, (counts lock opens)")
    );
    let started = disk.start_setup().expect("a start");
    assert_eq!(folder.seen(), format!("new {COUNTS}, (counts lock opens)"));
    disk.keep(started, stores().remove(0)).expect("a store");
    assert_eq!(folder.seen(), format!("new 68, (counts lock marks opens), new {size}, {ALL}"));
    let (group, mut keys) = keys();
    let host = load(disk, group, keys.remove(0)).expect("a store loads");
    assert_eq!(folder.seen(), format!("new 68, {ALL}"));
    // A drop takes the name first, then overwrites the bytes, and then removes the file.
    let disk = host.drop_store().expect("a drop").0;
    let store = format!("{ALL}, (counts lock marks new opens), new {size}*, (counts lock marks opens)");
    let marks = "(counts lock marks opens), (counts lock new opens), new 68*, (counts lock opens)";
    assert_eq!(folder.seen(), format!("{store}, {marks}"));
    // What a crash has left is overwritten at the next opening, and a rename that it left unsynced is synced.
    drop(disk);
    std::fs::write(folder.of(0).join("new"), b"left").expect("a file");
    let mut disk = Disk::folder(&folder.of(0), [1, 9]).expect("a folder");
    let bare = "(counts lock opens)";
    assert_eq!(folder.seen(), format!("(0), new 4*, {bare}, new {COUNTS}, {bare}, new 40, {bare}"));
    std::fs::write(folder.of(0).join("new"), b"left").expect("a file");
    disk.write("marks", b"m").expect("a write");
    assert_eq!(folder.seen(), "new 4*, (counts lock opens), new 33, (counts lock marks opens)");
}

#[test]
fn counts_and_marks_are_synced_before_a_message_leaves() {
    let folder = kept();
    let mut p = play(&folder);
    let (request, task, one) = (p.request.clone(), Pool::new(&p.request).1, folder.of(0));
    taken(&one);
    p.hosts[0].start(&request, &task, &[9; 64]).expect("a start");
    assert_eq!(taken(&one).join(", "), format!("new {COUNTS}, {ALL}"));
    p.again();
    p.upto(EARLY);
    let replies = p.close();
    taken(&one);
    p.hosts[0].round(&replies[0]).expect("the products");
    assert_eq!(taken(&one).join(", "), format!("new 68, {ALL}"));
}

#[test]
fn nothing_leaves_after_a_failed_sync() {
    for passed in 0..2 {
        let folder = kept();
        let mut p = play(&folder);
        let (request, task) = (p.request.clone(), Pool::new(&p.request).1);
        fail_after(&folder.of(1), passed);
        assert!(disk_failed(p.hosts[1].start(&request, &task, &[9; 64])));
        p.upto(EARLY);
        let replies = p.close();
        fail_after(&folder.of(0), passed);
        assert!(disk_failed(p.hosts[0].round(&replies[0])));
        let commit = commit_request(&p.hub.public(), 0);
        assert_eq!(p.one(0, Ask::Commit, &commit).err(), Some(Abort::Unwritten));
        assert_eq!(p.hosts[0].start(&request, &task, &[9; 64]).map_err(why).err(), Some(Abort::Unwritten));
        assert_eq!(p.hosts[0].loaded.marked(), Err(Abort::Unwritten));
        drop(p);
        let (disk, (group, mut keys)) = (folder.disk(0), keys());
        fail_after(&folder.of(0), passed);
        assert!(disk_failed(load(disk, group, keys.remove(0))));
    }
}

#[test]
fn a_failed_sync_leaves_no_store_without_marks() {
    let folder = Folder::new();
    for (i, store) in stores().into_iter().take(4).enumerate() {
        let mut disk = folder.disk(i);
        let started = disk.start_setup().expect("a start");
        fail_after(&folder.of(i), i);
        assert!(disk_failed(disk.keep(started, store)));
        assert_eq!(folder.names(i), [i == 3, i > 0]);
    }
    for passed in 0..8 {
        let folder = kept();
        let mut disk = folder.disk(0);
        fail_after(&folder.of(0), passed);
        assert!(disk.drop_store().is_err());
        assert_eq!(folder.names(0), [passed == 0, passed < 5]);
    }
    // An opening fails with each of its syncs, and so does the start of a set-up.
    for passed in 0..6 {
        let folder = Folder::new();
        fail_after(&folder.0, passed);
        assert!(Disk::folder(&folder.of(0), [0; 2]).is_err());
    }
    for passed in 0..2 {
        let mut disk = folder.disk(4);
        fail_after(&folder.of(4), passed);
        assert!(disk_failed(disk.start_setup()));
    }
}

#[test]
fn no_two_writes_of_marks_share_their_numbers() {
    let (folder, mut all) = (kept(), Vec::new());
    for _ in 0..2 {
        let mut disk = folder.disk(0);
        for (fails, name) in [(false, "marks"), (true, "new"), (false, "marks"), (true, "new")] {
            if fails {
                fail_after(&folder.of(0), 0);
            }
            assert_eq!(disk.write("marks", b"m").is_err(), fails);
            all.push(std::fs::read(folder.of(0).join(name)).expect("a file"));
        }
    }
    assert!(all.iter().all(|x| x.len() == 33 && all.iter().filter(|y| x[..16] == y[..16]).count() == 1));
}

#[test]
fn a_response_waits_for_the_marks() {
    let folder = kept();
    let mut p = play(&folder);
    p.ready();
    let parts = p.parts();
    let mut block = p.scored(&parts, 0);
    let request = p.proved(&mut block, 0).1;
    let each = p.weighed(&block, &request);
    taken(&folder.of(2));
    assert!(p.one(2, Ask::Answer, &each[2]).is_ok());
    assert_eq!(taken(&folder.of(2)).join(", "), format!("new 68, {ALL}"));
    for passed in 0..2 {
        fail_after(&folder.of(passed), passed);
        assert!(disk_failed(p.hosts[passed].block(Ask::Answer, &each[passed], &[7; 32])));
        assert_eq!(p.one(passed, Ask::Answer, &each[passed]).err(), Some(Abort::Unwritten));
    }
}

#[test]
fn new_folders_lifted_counts_and_the_end_of_a_set_up_need_their_syncs() {
    let folder = Folder::new();
    for passed in 0..3 {
        fail_after(&folder.0, passed);
        assert!(Disk::folder(&folder.0.join("a/b/c"), [0; 2]).is_err());
    }
    folder.seen();
    drop(Disk::folder(&folder.0.join("a/b/c"), [0; 2]).expect("a folder"));
    assert!(folder.seen().starts_with("(c), (b), (a), (lock), "));
    let mode = |x| std::fs::metadata(folder.0.join(x)).expect("a folder").permissions().mode() & 0o777;
    assert_eq!(["a", "a/b"].map(mode), [0o700; 2]);
    drop(folder.disk(1));
    for passed in 1..3 {
        fail_after(&folder.of(1), passed);
        assert!(Disk::folder(&folder.of(1), [9 * passed as u64; 2]).is_err());
    }
    let (members, mut crs) = (members(), Crs::new());
    let request = setup::Request::new(members[0].key(), 5, 5, SMALL).expect("a request");
    request.expand(&mut crs);
    let (mut hub, task) = setup::Coordinator::<Plain>::new(&request);
    let start = |i: usize| {
        let disk = if i == 0 { folder.disk(0) } else { Disk::memory() };
        Making::<Plain>::start(disk, &crs, &members[i], &request, &task, &[i as u8 + 1; 64])
            .ok()
            .expect("a start")
    };
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..5).map(start).unzip();
    loop {
        sent.iter().enumerate().for_each(|(i, m)| hub.take(i, m).expect("a message"));
        let (replies, name) = hub.close().expect("replies");
        if name.is_some() {
            fail_after(&folder.of(0), 2);
            assert!(disk_failed(runs[0].round(&crs, &replies[0])) && folder.names(0) == [false, true]);
            break;
        }
        let step = |(run, reply): (&mut Making<Plain>, &Vec<u8>)| run.round(&crs, reply).expect("a step");
        sent = runs.iter_mut().zip(&replies).filter_map(step).collect();
    }
}
