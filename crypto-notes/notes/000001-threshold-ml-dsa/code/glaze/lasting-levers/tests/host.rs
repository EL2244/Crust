//! The sample host: folders, the lock, restarts, counts, the cap and the order of writes. The syncs are in synced.
#[allow(dead_code)]
mod common;
use common::host::{Ask, Disk, Host, Making, Refused};
use common::play::{self, Play, why};
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::member::Member;
use glaze_lasting_levers::setup;
use glaze_lasting_levers::store::Store;
use glaze_lasting_levers::zq::Zq;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;
use std::os::unix::fs::{PermissionsExt, chown, symlink};
use std::path::PathBuf;

/// A folder that goes when the test ends.
struct Folder(PathBuf);

impl Folder {
    fn new() -> Folder {
        Folder(harness::seed::folder("glaze-samples-test"))
    }

    fn disk(&self, i: usize) -> Disk {
        Disk::folder(&self.0.join(i.to_string()), [0; 2]).expect("a folder")
    }

    fn hosts(&self) -> (std::sync::Arc<glaze_joined::keys::Group>, Vec<Host>) {
        let (group, keys) = play::keys(5, 1, true);
        let hosts = common::hosts(&group, (0..5).map(|i| self.disk(i)).collect(), keys);
        (group, hosts)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn stores(seed: u8) -> (Vec<Member>, Vec<Store>) {
    let (group, keys) = play::keys(5, 1, true);
    let members: Vec<_> = keys.iter().map(|k| Member::of(&group, k).expect("a member")).collect();
    let stores = glaze_lasting_levers::deal::stores(common::SMALL, &members, &[seed; 32]).0;
    (members, stores)
}

fn kept() -> Folder {
    let (folder, (_, stores)) = (Folder::new(), stores(1));
    for (i, store) in stores.into_iter().enumerate() {
        let mut disk = folder.disk(i);
        disk.start_setup().and_then(|s| disk.keep(s, store)).expect("a store");
    }
    folder
}

fn duty<T>(x: Result<T, Refused>) -> bool {
    matches!(x, Err(Refused::Duty(_)))
}

#[test]
fn one_process_holds_a_folder() {
    let folder = Folder::new();
    let held = folder.disk(0);
    assert!(
        Disk::folder(&folder.0.join("0"), [0; 2]).is_err()
            && Disk::folder(&folder.0.join("1"), [0; 2]).is_ok()
    );
    // The lock stands on the folder and on the file, and each serves alone.
    assert!(std::fs::File::open(folder.0.join("0/lock")).expect("a file").try_lock().is_err());
    std::fs::remove_file(folder.0.join("0/lock")).expect("the file goes");
    assert!(Disk::folder(&folder.0.join("0"), [0; 2]).is_err());
    let other = std::fs::File::open(folder.0.join("1/lock")).expect("a file");
    assert!(other.try_lock().is_ok() && Disk::folder(&folder.0.join("1"), [0; 2]).is_err());
    drop(held);
    assert!(Disk::folder(&folder.0.join("0"), [0; 2]).is_ok());
}

#[test]
fn counts_rise_to_those_that_the_caller_keeps() {
    let folder = Folder::new();
    let open = |i: usize, kept| Disk::folder(&folder.0.join(i.to_string()), kept).expect("a folder");
    let counts = |kept| open(0, kept).counts().expect("counts");
    assert_eq!([[5, 9], [0, 0], [3, 12], [7, 2]].map(counts), [[5, 9], [5, 9], [5, 12], [7, 12]]);
    // The cap on set-ups holds on a new disk.
    assert!(open(1, [1023, 0]).start_setup().is_ok() && duty(open(2, [1024, 0]).start_setup()));
}

#[test]
fn only_the_owner_reads_and_no_count_is_lost() {
    let folder = kept();
    let mode =
        |name: &str| std::fs::metadata(folder.0.join(name)).expect("a file").permissions().mode() & 0o777;
    assert_eq!(
        ["0", "0/store", "0/marks", "0/lock", "0/counts", "0/opens"].map(mode),
        [0o700, 0o600, 0o600, 0o600, 0o600, 0o600]
    );
    for other in [&[0; 16][..], &[0; 24]] {
        let at = other.len();
        folder.disk(at).write("counts", other).expect("the counts of another form");
        assert!(Disk::folder(&folder.0.join(at.to_string()), [0; 2]).is_err());
    }
    folder.disk(0).drop_store().expect("a drop");
    for name in ["0/counts", "0/opens"] {
        std::fs::remove_file(folder.0.join(name)).expect("the file goes");
    }
    assert!(Disk::folder(&folder.0.join("0"), [0; 2]).is_err());
    std::fs::remove_file(folder.0.join("1/counts")).expect("the file goes");
    assert!(Disk::folder(&folder.0.join("1"), [0; 2]).is_err());
    std::fs::write(folder.0.join("4/new"), b"left by a crash").expect("a file");
    assert!(folder.disk(4).read("new").expect("a read").is_none());
    for mode in [0o750, 0o705] {
        std::fs::set_permissions(folder.0.join("3"), PermissionsExt::from_mode(mode)).expect("a mode");
        assert!(Disk::folder(&folder.0.join("3"), [0; 2]).is_err());
    }
}

#[test]
fn a_key_takes_one_store_and_the_count_of_set_ups_outlasts_a_drop() {
    let (folder, (_, mut first), mut second) = (Folder::new(), stores(1), stores(2).1);
    let mut disk = folder.disk(0);
    let mut start = || disk.start_setup().expect("a start");
    let (old, older, newest) = (start(), start(), start());
    assert_eq!((old.count(), newest.count()), (0, 2));
    assert!(duty(disk.keep(old, second.remove(0))));
    disk.keep(newest, first.remove(0)).expect("a store");
    let (store, marks) = (disk.read("store").expect("a read"), disk.read("marks").expect("a read"));
    assert!(duty(disk.start_setup()));
    assert!(disk.read("store").expect("a read") == store && disk.read("marks").expect("a read") == marks);
    let (group, mut keys) = play::keys(5, 1, true);
    let host = Host::load(disk, group.clone(), keys.remove(0)).expect("a store loads");
    let (mut disk, key) = host.drop_store().expect("a drop");
    assert!(disk.read("store").expect("a read").is_none() && disk.read("marks").expect("a read").is_none());
    assert!(duty(disk.keep(older, second.remove(0))));
    assert!(disk.start_setup().is_ok_and(|x| x.count() == 3));
    disk.write("counts", &[1023u64.to_le_bytes(), [0; 8], *b"glaze/ss"].concat()).expect("a write");
    assert!(
        disk.start_setup().is_ok_and(|x| x.count() == 1023)
            && duty(disk.start_setup())
            && duty(disk.start_setup())
    );
    // The counts of another form's host, and counts under another word.
    for length in [16, 24] {
        disk.write("counts", &vec![0; length]).expect("a write");
        assert!(matches!(disk.start_setup(), Err(Refused::Disk(_))));
    }
    assert!(duty(Host::load(disk, group, key)));
}

#[test]
fn a_store_loads_only_whole_and_with_its_own_marks() {
    let (folder, (_, mut others)) = (kept(), stores(2));
    let load = |name: &'static str, change: &dyn Fn(&mut Vec<u8>)| {
        let (mut disk, (group, mut keys)) = (folder.disk(0), play::keys(5, 1, true));
        let before = disk.read(name).expect("a read").expect("a file");
        let mut bytes = before.to_vec();
        change(&mut bytes);
        disk.write(name, &bytes).expect("a write");
        let said = Host::load(disk, group, keys.remove(0)).map_err(why).err();
        folder.disk(0).write(name, &before).expect("a write");
        said
    };
    let (of_other, of_party) = (others.remove(0).write(), folder.disk(1).read("marks").expect("a read"));
    assert_eq!(load("store", &|_| ()), None);
    assert_eq!(load("store", &|b| b[999] ^= 1), Some(Abort::Faulty));
    assert_eq!(load("marks", &|b| b[0] ^= 2), Some(Abort::Faulty));
    assert_eq!(load("marks", &|b| b.clone_from(&of_other.1)), Some(Abort::Faulty));
    assert_eq!(load("marks", &|b| b.clone_from(of_party.as_ref().expect("marks"))), Some(Abort::Faulty));
    std::fs::remove_file(folder.0.join("0/marks")).expect("the file goes");
    let (group, mut keys) = play::keys(5, 1, true);
    assert!(duty(Host::load(folder.disk(0), group, keys.remove(0))));
}

#[test]
fn a_restart_ends_the_pool_and_keeps_counts_and_marks() {
    let folder = kept();
    let mut p = Play::on(folder.hosts(), 1, 1);
    p.upto(3);
    let (replies, first) = (p.close(), p.hub.public().sid);
    drop(p.hosts);
    let (group, mut hosts) = folder.hosts();
    assert_eq!(hosts[0].round(&replies[0]).map_err(why).err(), Some(Abort::State));
    // The same bytes at the next start give another pool, since the count has risen.
    let mut p = Play::on((group, hosts), 1, 1);
    p.upto(1);
    assert!(p.hub.public().sid != first && p.hosts.iter().all(|h| h.disk.counts().expect("counts")[1] == 2));
    p.hosts[3].loaded.store().parts(1).0.joined[0] += Zq::ONE;
    p.upto(4);
    let replies = p.close();
    assert_eq!(p.deliver(&replies), [None, Some(Abort::Column), None, None, None]);
    let (request, task) = (p.request.clone(), glaze_lasting_levers::coordinator::Pool::new(&p.request).1);
    drop(p);
    let mut hosts = folder.hosts().1;
    assert_eq!((hosts[1].loaded.marked(), hosts[0].loaded.marked()), (Ok(vec![3]), Ok(vec![])));
    assert_eq!(hosts[1].start(&request, &task, &[9; 64]).map_err(why).err(), Some(Abort::Marked));
    assert!(hosts[0].start(&request, &task, &[9; 64]).is_ok());
}

#[test]
fn each_write_of_the_marks_brings_new_bytes_to_the_disk() {
    let folder = kept();
    let raw = || std::fs::read(folder.0.join("0/marks")).expect("a read");
    let (list, kept) = (folder.disk(0).read("marks").expect("a read"), raw());
    let mut p = Play::on(folder.hosts(), 1, 1);
    let loaded = raw();
    // The early test passes, and its write repeats the list.
    p.ready();
    let all = [kept, loaded, raw()];
    assert!(p.hosts[0].disk.read("marks").expect("a read") == list);
    assert!(all.iter().all(|x| x.len() == 68 && x[32..] == all[0][32..]));
    // The folder has been opened three times, and the third opening has written twice.
    let number = |x: &[u8]| u64::from_le_bytes(x.try_into().expect("a word"));
    assert_eq!(all.each_ref().map(|x| [number(&x[..8]), number(&x[8..16])]), [[1, 1], [3, 1], [3, 2]]);
    // Two draws agree in more than eight places with a chance under 2^-55.
    let apart = |a: usize, b: usize| (16..32).filter(|&i| all[a][i] != all[b][i]).count() >= 8;
    assert!(apart(0, 1) && apart(1, 2) && apart(0, 2));
    // A file with no such bytes, or shorter than they are, does not load.
    drop(p);
    let faulty = Some(Abort::Faulty);
    for (bytes, due) in [(&all[2][..], None), (&all[2][32..], faulty), (&all[2][..31], faulty)] {
        std::fs::write(folder.0.join("0/marks"), bytes).expect("a write");
        let (group, mut keys) = play::keys(5, 1, true);
        assert_eq!(Host::load(folder.disk(0), group, keys.remove(0)).map_err(why).err(), due);
    }
}

#[test]
#[cfg(target_os = "linux")]
fn fresh_bytes_and_marks_leave_in_one_call() {
    // The kernel counts the calls of write of each thread.
    let calls = || -> u64 {
        let text = std::fs::read_to_string("/proc/thread-self/io").expect("the counts of the kernel");
        text.lines().find_map(|x| x.strip_prefix("syscw: ")).and_then(|x| x.parse().ok()).expect("a count")
    };
    let (folder, (group, mut keys)) = (kept(), play::keys(5, 1, true));
    let (disk, before) = (folder.disk(0), calls());
    assert!(Host::load(disk, group, keys.remove(0)).is_ok());
    assert_eq!(calls() - before, 1);
}

#[test]
fn a_set_up_holds_the_disk_and_takes_a_new_count() {
    let (members, mut stores) = stores(1);
    let request = setup::Request::new(members[0].key(), 5, 5, common::SMALL).expect("a request");
    let (task, mut crs) = (setup::Coordinator::<Plain>::new(&request).1, Crs::new());
    request.expand(&mut crs);
    let start = |disk| Making::<Plain>::start(disk, &crs, &members[0], &request, &task, &[1; 64]);
    let Ok((run, first)) = start(Disk::memory()) else { panic!("a start") };
    let Ok((run, second)) = start(run.end()) else { panic!("a start") };
    assert_ne!(first, second);
    let mut disk = run.end();
    let started = disk.start_setup().expect("a start");
    disk.write("store", b"another").expect("a write");
    assert!(duty(disk.keep(started, stores.remove(0))));
    assert!(matches!(start(disk), Err((Disk::Memory(_), Refused::Duty(_)))));
}

#[test]
fn marks_come_before_a_store_and_go_after_it() {
    let (folder, (_, mut stores)) = (Folder::new(), stores(1));
    let stands = |i: usize| ["store", "marks", "new"].map(|f| folder.0.join(i.to_string()).join(f).is_file());
    // A folder in the place of a file makes its write or its removal fail.
    let mut disk = folder.disk(0);
    let started = disk.start_setup().expect("a start");
    std::fs::create_dir_all(folder.0.join("0/marks/x")).expect("a folder in the way");
    assert!(disk.keep(started, stores.remove(0)).is_err() && !stands(0)[0]);
    let mut disk = folder.disk(1);
    disk.start_setup().and_then(|s| disk.keep(s, stores.remove(0))).expect("a store");
    let twin = folder.0.join("twin");
    std::fs::hard_link(folder.0.join("1/store"), &twin).expect("a second name");
    std::fs::remove_file(folder.0.join("1/marks")).expect("the file goes");
    std::fs::create_dir(folder.0.join("1/marks")).expect("a folder in the way");
    assert!(disk.drop_store().is_err() && !stands(1)[0]);
    assert!(std::fs::read(twin).expect("a read").iter().all(|&b| b == 0));
    // A store that does not load can be dropped, and then a set-up may start.
    let mut disk = folder.disk(2);
    disk.write("store", b"broken").expect("a write");
    assert!(duty(disk.start_setup()) && disk.drop_store().is_ok() && disk.start_setup().is_ok());
    assert_eq!(stands(2), [false; 3]);
}

#[test]
fn nothing_leaves_after_a_failed_write() {
    let folder = kept();
    let mut p = Play::on(folder.hosts(), 1, 1);
    p.upto(4);
    let replies = p.close();
    std::fs::create_dir(folder.0.join("0/new")).expect("a folder in the way");
    assert!(matches!(p.hosts[0].round(&replies[0]), Err(Refused::Disk(_))));
    std::fs::remove_dir(folder.0.join("0/new")).expect("the way is free");
    let commit = glaze_lasting_levers::coordinator::commit_request(&p.hub.public(), 0);
    assert_eq!(p.one(0, Ask::Commit, &commit).err(), Some(Abort::Unwritten));
    let (request, task) = (p.request.clone(), glaze_lasting_levers::coordinator::Pool::new(&p.request).1);
    assert_eq!(p.hosts[0].start(&request, &task, &[9; 64]).map_err(why).err(), Some(Abort::Unwritten));
}

#[test]
fn a_block_is_revealed_on_an_approval_and_another_key_ends_the_pool() {
    let mut p = Play::new(5, 1, 1, 1);
    p.upto(3);
    let commit = glaze_lasting_levers::coordinator::commit_request(&p.hub.public(), 0);
    assert!(p.one(0, Ask::Commit, &commit).is_ok());
    assert!(duty(p.hosts[0].block(Ask::Reveal, &[&commit[..], &[0; 64]].concat(), &[7; 32])));
    let (group, mut keys) = play::keys(5, 1, true);
    p.hosts[1].turn_to(group, keys.remove(1));
    assert_eq!(p.one(1, Ask::Commit, &commit).err(), Some(Abort::State));
}

#[test]
fn links_and_folders_of_another_user_are_refused() {
    let (folder, at) = (kept(), |f: &Folder, name: &str| f.0.join(name));
    std::fs::write(at(&folder, "other"), b"kept").expect("a file");
    symlink(at(&folder, "0"), at(&folder, "link")).expect("a link");
    assert!(Disk::folder(&at(&folder, "link"), [0; 2]).is_err());
    symlink(at(&folder, "other"), at(&folder, "1/new")).expect("a link");
    assert!(folder.disk(1).write("marks", b"m").is_ok());
    std::fs::remove_file(at(&folder, "2/lock")).expect("the file goes");
    symlink(at(&folder, "other"), at(&folder, "2/lock")).expect("a link");
    assert!(Disk::folder(&at(&folder, "2"), [0; 2]).is_err());
    std::fs::rename(at(&folder, "4/store"), at(&folder, "moved")).expect("a move");
    symlink(at(&folder, "moved"), at(&folder, "4/store")).expect("a link");
    assert!(Disk::folder(&at(&folder, "4"), [0; 2]).is_err());
    assert_eq!(std::fs::read(at(&folder, "other")).expect("a read"), b"kept");
    // Only a process that may give a folder away can enter it afterwards.
    if chown(at(&folder, "3"), Some(4242), None).is_ok() {
        std::fs::write(at(&folder, "3/new"), b"kept").expect("a file");
        assert!(Disk::folder(&at(&folder, "3"), [0; 2]).is_err());
        assert_eq!(std::fs::read(at(&folder, "3/new")).expect("a read"), b"kept");
    }
}

#[test]
fn a_file_left_under_the_name_new_is_overwritten() {
    let folder = Folder::new();
    // What a failed call left under the name new is overwritten before a write or a drop takes this name.
    for step in [|d: &mut Disk| d.write("marks", b"m"), |d: &mut Disk| d.drop_store()] {
        let (mut disk, left) = (folder.disk(3), folder.0.join("left"));
        disk.write("store", b"s").and(std::fs::write(&left, b"secret")).expect("two files");
        std::fs::hard_link(&left, folder.0.join("3/new")).expect("a second name");
        assert!(step(&mut disk).is_ok() && std::fs::read(&left).expect("a read") == [0; 6]);
        std::fs::remove_file(left).expect("the file goes");
    }
}

#[test]
fn a_folder_with_the_file_new_alone_gets_counts() {
    let folder = Folder::new();
    let path = folder.0.join("0");
    std::fs::create_dir_all(&path).expect("a folder");
    std::fs::set_permissions(&path, PermissionsExt::from_mode(0o700)).expect("a mode");
    std::fs::write(path.join("new"), b"left by a crash").expect("a file");
    assert!(folder.disk(0).read("counts").expect("a read").is_some());
}

#[test]
fn the_number_of_openings_is_needed_where_marks_stand() {
    let folder = kept();
    let (open, at) = (|i: usize| Disk::folder(&folder.0.join(i.to_string()), [0; 2]), |x| folder.0.join(x));
    std::fs::remove_file(at("0/opens")).expect("the file goes");
    folder.disk(1).write("opens", &[1; 7]).expect("a short file");
    folder.disk(2).write("opens", &[255; 8]).expect("the last number");
    std::fs::rename(at("3/opens"), at("moved")).expect("a move");
    symlink(at("moved"), at("3/opens")).expect("a link");
    assert_eq!([0, 1, 2, 3, 4].map(|i| open(i).is_ok()), [false, false, false, false, true]);
    // A crash can part the counts of a new folder from this number.
    drop(folder.disk(5));
    std::fs::remove_file(at("5/opens")).expect("the file goes");
    assert!(open(5).is_ok());
}

#[test]
fn a_damaged_count_or_number_of_openings_is_refused() {
    for (name, at) in [("0/counts", 0), ("0/counts", 8), ("0/opens", 0)] {
        let folder = kept();
        let mut bytes = std::fs::read(folder.0.join(name)).expect("a read");
        bytes[at] ^= 1;
        std::fs::write(folder.0.join(name), &bytes).expect("a write");
        assert!(Disk::folder(&folder.0.join("0"), [0; 2]).is_err());
        std::fs::write(folder.0.join(name), vec![0; bytes.len()]).expect("a write");
        assert!(Disk::folder(&folder.0.join("0"), [0; 2]).is_err());
    }
}

#[test]
fn older_counts_are_refused_inside_an_opening() {
    let folder = Folder::new();
    let (mut disk, at) = (folder.disk(0), folder.0.join("0/counts"));
    let first = std::fs::read(&at).expect("a read");
    disk.start_setup().expect("a start");
    std::fs::write(&at, &first).expect("a write");
    assert!(disk.counts().is_err() && disk.start_setup().is_err());
    // The same for counts that the opening found.
    drop(disk);
    drop(Disk::folder(&folder.0.join("0"), [0, 5]).expect("a folder"));
    let disk = folder.disk(0);
    std::fs::write(&at, &first).expect("a write");
    assert!(disk.counts().is_err());
    // The same for counts that the opening lifted.
    drop(disk);
    let disk = Disk::folder(&folder.0.join("0"), [2, 9]).expect("a folder");
    std::fs::write(&at, &first).expect("a write");
    assert!(disk.counts().is_err());
}
