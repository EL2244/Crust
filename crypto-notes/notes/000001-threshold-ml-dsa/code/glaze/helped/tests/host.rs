//! The duties of the caller, played on the sample host. Each refusal stands beside a call that passes, and where the
//! library alone would serve the call, the test shows this too.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "common/host.rs"]
mod host;
#[allow(dead_code)]
#[path = "common/site.rs"]
mod site;

use common::{Source, keys};
use glaze_helped::coordinator::Coordinator;
use glaze_helped::key::Outside;
use glaze_helped::keygen::{self, KeyGen};
use glaze_helped::rows::{Kind, Plan, find};
use glaze_helped::session::Approval;
use glaze_helped::{Abort, Layout};
use harness::Meter;
use harness::seed::Seeds;
use host::{Host, Limits, No, Step};
use site::{CTX, LIMITS, LINK, Site};
use std::fs::{self, File};
use std::os::unix::fs::{MetadataExt, PermissionsExt, chown};

const ALL: (&[usize], &[usize]) = (&[0, 1, 2, 3, 4], &[]);
const SMALL: Layout = Layout { blocks: 6, attempts: 4 };
const MSG: &[u8] = b"a message";
/// In block 0 the parties 0 to 2 are active: 0 and 2 approve and 1 helps, 4 approves as an idle signer and 3 helps.
const V: u64 = 0b10101;

fn plan(approvers: usize) -> Plan {
    Plan::new(&find(Kind::Ramp, false, 5, 3).unwrap(), approvers, &[]).unwrap()
}

fn quiet(_: &'static str, _: &mut Site) {}

fn seed_of(s: &Site, i: usize) -> [u8; 64] {
    *fs::read(s.folder(i).join("seed")).unwrap().first_chunk().unwrap()
}

/// Changes a byte of a file, counted from its end, and gives the old bytes.
fn flip(path: &std::path::Path, back: usize) -> Vec<u8> {
    let (old, mut new) = (fs::read(path).unwrap(), fs::read(path).unwrap());
    new[old.len() - back] ^= 1;
    fs::write(path, new).unwrap();
    old
}

#[test]
fn a_lasting_seed_serves_one_description() {
    let mut s = Site::new(&plan(3), Seeds::Fixed("one description"));
    let head = plan(3).bytes().len();
    let other = [&plan(4).bytes()[..], &s.description[head..]].concat();
    let start =
        |s: &Site, description: &[u8], i| Host::start(&s.folder(0), i, description, LIMITS, s.source(0));
    s.hosts[0] = None;
    // A run that fails its first tests binds nothing.
    assert_eq!(start(&s, &other, 1).unwrap().deal().err(), Some(No::Step(Abort::Refused)));
    s.restart(0);
    s.at(0).deal().unwrap();
    s.hosts[0] = None;
    assert!(matches!(start(&s, &other, 0), Err(No::Duty(_))));
    // A run takes did from the disk, and leaves it as it is.
    let mut host = start(&s, &s.description, 0).unwrap();
    let whole = flip(&s.folder(0).join("seed"), 1);
    assert_eq!(host.deal().err(), Some(No::Step(Abort::Refused)));
    assert_ne!(flip(&s.folder(0).join("seed"), 1), whole);
    assert!(host.deal().is_ok());
    drop(host);
    // The run itself refuses the other description under the did of the first.
    let alone =
        |served: &[u8]| KeyGen::start(&seed_of(&s, 0), &keygen::digest(served), 0, &other, &[0; 64]).err();
    assert_eq!([alone(&other), alone(&s.description)], [None, Some(Abort::Refused)]);
    // One other byte in did, or zeros in its place, bind the seed to no description.
    let whole = flip(&s.folder(0).join("seed"), 30);
    assert!(matches!(start(&s, &s.description, 0), Err(No::Duty(_))));
    fs::write(s.folder(0).join("seed"), [&whole[..64], &[0; 64]].concat()).unwrap();
    assert!(matches!(start(&s, &other, 0), Err(No::Duty(_))));
    // did stands in the file of the seed, and a file that has lost it is refused.
    fs::write(s.folder(0).join("seed"), seed_of(&s, 0)).unwrap();
    assert!(matches!(start(&s, &other, 0), Err(No::Disk)));
}

#[test]
fn a_source_that_repeats_gives_new_runs_and_new_nonces() {
    let (mut s, g) = Site::keyed(&plan(3), Seeds::Fixed("stuck"));
    s.stick(true);
    let mut commitments = Vec::new();
    for _ in 0..2 {
        (0..5).for_each(|i| s.restart(i));
        s.prepare_for(ALL, V, MSG);
        let r = s.pool(&g, ALL, SMALL, &mut quiet).unwrap();
        commitments.push(s.send(&r, 0, Step::Commit, &r.c.commit(0)).unwrap());
    }
    assert_ne!(commitments[0], commitments[1]);
    // On the library alone the same bytes give the same nonces, which two answers would give away.
    let (stores, seeds) = (keys::deal(&plan(3), &[1; 64]).unwrap().0, Seeds::Fixed("stuck"));
    let own = keys::keys(&stores, ALL.0, ALL.1);
    let commit = || {
        let run = common::pool(&mut Meter::new(5), &own, SMALL, Source::Engine, seeds, 0, &|_, _| {});
        run.unwrap().pools[0].as_mut().unwrap().commit(&[0, 0], &[0; 32]).unwrap()
    };
    assert_eq!(commit(), commit());

    let mut s = Site::new(&plan(3), Seeds::Fixed("stuck run"));
    s.stick(true);
    let mut deal = || {
        s.restart(0);
        s.at(0).deal().unwrap().1
    };
    assert_ne!(deal()[..64], deal()[..64]);
    // Under one number the run reads the source.
    let (calls, first) = (fs::read(s.folder(0).join("calls")).unwrap(), s.at(0).deal().unwrap().1);
    for stuck in [true, false] {
        fs::write(s.folder(0).join("calls"), &calls).unwrap();
        s.stick(stuck);
        assert_eq!(s.at(0).deal().unwrap().1 == first, stuck);
    }
    let alone = || {
        KeyGen::start(&seed_of(&s, 0), &keygen::digest(&s.description), 0, &s.description, &[0; 64])
            .unwrap()
            .1
    };
    assert_eq!(alone(), alone());
}

/// The number stands in the bytes of Name at each call. It parts calls, starts and parties that read one source, and a
/// restore of the folder sets it back.
#[test]
fn the_bytes_of_name_hold_a_number() {
    let (mut s, g) = Site::keyed(&plan(3), Seeds::Fixed("number"));
    let request = Coordinator::new(g.clone(), ALL.0, ALL.1, SMALL).unwrap().1;
    let name = |s: &mut Site, i| {
        s.restart(i);
        s.at(i).serve(ALL.0, ALL.1).unwrap();
        [s.at(i).open(LINK, &request).unwrap(), s.at(i).open(LINK, &request).unwrap()]
    };
    s.stick(true);
    let calls = fs::read(s.folder(0).join("calls")).unwrap();
    fs::write(s.folder(1).join("calls"), &calls).unwrap();
    let seen = [name(&mut s, 0), name(&mut s, 0), name(&mut s, 1)].concat();
    assert!((0..6).all(|a| (0..a).all(|b| seen[a].1 != seen[b].1)));
    let mut bytes = s.source(0)();
    bytes[..8].copy_from_slice(&seen[5].0.to_le_bytes());
    bytes[8..10].copy_from_slice(&[1, 0]);
    bytes[10..16].copy_from_slice(&keygen::digest(&s.description)[..6]);
    assert_eq!(seen[5].1, pingo::hash::bytes::<32>("pingo/fresh", &[&bytes]));
    // After a restore only a sound source keeps the names apart.
    for stuck in [true, false] {
        s.stick(stuck);
        fs::write(s.folder(0).join("calls"), &calls).unwrap();
        assert_eq!(name(&mut s, 0)[0] == seen[0], stuck);
    }
}

#[test]
fn counts_outlast_a_restart_and_never_start_again() {
    let mut s = Site::new(&plan(3), Seeds::Fixed("counts"));
    for _ in 0..LIMITS.runs {
        s.at(0).deal().unwrap();
        s.restart(0);
    }
    assert_eq!(s.at(0).deal().err(), Some(No::Duty("too many runs")));
    for name in ["calls", "runs"] {
        s.at(1).deal().unwrap();
        fs::rename(s.folder(1).join(name), s.folder(1).join("aside")).unwrap();
        assert_eq!(s.at(1).deal().err(), Some(No::Disk));
        for len in [0, 8, 16] {
            fs::write(s.folder(1).join(name), vec![0; len]).unwrap();
            assert_eq!(s.at(1).deal().err(), Some(No::Disk));
        }
        fs::rename(s.folder(1).join("aside"), s.folder(1).join(name)).unwrap();
    }
    assert!(host::enrol(&s.folder(1), s.source(1)).is_err());
}

#[test]
fn one_process_holds_a_folder() {
    let mut s = Site::new(&plan(3), Seeds::Fixed("lock"));
    let second = |s: &Site| Host::start(&s.folder(0), 0, &s.description, LIMITS, s.source(0)).map(drop);
    assert!(matches!(second(&s), Err(No::Duty(_))));
    s.hosts[0] = None;
    assert_eq!(second(&s), Ok(()));
}

#[test]
fn the_owner_alone_reads_the_folder() {
    let mut s = Site::new(&plan(3), Seeds::Fixed("modes"));
    let key = s.certified();
    s.at(0).certify(&key.kid, &key.certificate).unwrap();
    let mode = |path: std::path::PathBuf| fs::metadata(path).unwrap().permissions().mode() & 0o777;
    let files: Vec<_> = fs::read_dir(s.folder(0)).unwrap().map(|e| mode(e.unwrap().path())).collect();
    assert!(files.len() >= 5 && files.iter().all(|&m| m == 0o600));
    assert_eq!((mode(s.folder(0)), mode(s.dir.clone())), (0o700, 0o700));
    s.hosts[0] = None;
    for (given, starts) in [(0o750, false), (0o701, false), (0o700, true)] {
        fs::set_permissions(s.folder(0), fs::Permissions::from_mode(given)).unwrap();
        assert_eq!(Host::start(&s.folder(0), 0, &s.description, LIMITS, s.source(0)).is_ok(), starts);
    }
    // A process that may give a folder away can still enter it. For any other process the root folder serves.
    let other = if chown(s.folder(0), Some(4242), None).is_ok() { s.folder(0) } else { "/".into() };
    if fs::metadata(&other).unwrap().uid() != fs::metadata(&s.dir).unwrap().uid() {
        let start = Host::start(&other, 0, &s.description, LIMITS, s.source(0));
        assert_eq!(start.err(), Some(No::Duty("another user owns the folder")));
    }
    // Enrolment takes no folder that someone else has made.
    fs::create_dir(s.folder(9)).unwrap();
    assert!(
        host::enrol(&s.folder(9), s.source(0)).is_err() && host::enrol(&s.folder(8), s.source(0)).is_ok()
    );
}

#[test]
fn the_string_stands_before_the_signature_leaves() {
    let mut s = Site::new(&plan(3), Seeds::Fixed("string"));
    let mut full = |step, s: &mut Site| {
        if step == "certify" {
            fs::create_dir(s.folder(2).join("part")).unwrap();
        }
    };
    assert_eq!(s.generate(&mut full).err(), Some(No::Disk));
    assert!(s.strings(2).is_empty() && s.strings(1).len() == 1);
    fs::remove_dir(s.folder(2).join("part")).unwrap();
    // A later run replaces no string, and a certificate that was held back still finds its own after a restart.
    let (first, second) = (s.certified(), s.certified());
    (0..5).for_each(|i| s.restart(i));
    for key in [&second, &first] {
        (0..5).for_each(|i| assert_eq!(s.at(i).certify(&key.kid, &key.certificate), Ok((key.kid, i))));
    }
}

/// A crash can leave the temporary name on a finished string. Later writes and the erasure leave the string whole.
#[test]
fn a_write_that_was_cut_short_spoils_no_string() {
    let mut s = Site::new(&plan(3), Seeds::Fixed("cut short"));
    let key = s.certified();
    let string = s.folder(0).join(format!("string-{}-0", harness::hex(&key.kid)));
    let mut cut = |_, s: &mut Site| {
        fs::hard_link(&string, s.folder(0).join("part")).unwrap();
        s.restart(0);
    };
    s.adopt(&key, &mut cut).unwrap();
    cut("", &mut s);
    fs::write(s.folder(1).join("part"), [1; 100]).unwrap();
    let left = File::open(s.folder(1).join("part")).unwrap();
    s.restart(1);
    assert_eq!(std::io::read_to_string(left).unwrap(), "\0".repeat(100));
    // A new file replaces none.
    let put = |bytes: &[u8]| host::put(&s.folder(2), "new", bytes, true);
    assert!(put(b"a").is_ok() && put(b"b").is_err() && fs::read(s.folder(2).join("new")).unwrap() == b"a");
    assert!(!s.folder(0).join("part").exists() && !s.folder(1).join("part").exists());
    s.at(0).serve(ALL.0, ALL.1).unwrap();
}

#[test]
fn a_restart_in_key_generation_ends_the_run_and_no_more() {
    let mut s = Site::new(&plan(3), Seeds::Fixed("restarts in key generation"));
    let at = |name: &'static str| {
        move |step, s: &mut Site| {
            if step == name {
                s.restart(2);
            }
        }
    };
    for name in ["compare", "toss", "open", "certify"] {
        assert_eq!(s.generate(&mut at(name)).err(), Some(No::Duty("no such run")));
        assert!(s.strings(2).is_empty());
    }
    let key = s.generate(&mut at("deal")).unwrap();
    s.adopt(&key, &mut |_, s| s.restart(2)).unwrap();
    s.restart(2);
    s.at(2).serve(ALL.0, ALL.1).unwrap();
}

#[test]
fn a_kid_is_named_once_and_after_the_own_load() {
    let mut s = Site::new(&plan(3), Seeds::Fixed("naming"));
    let (key, other) = (s.certified(), s.certified());
    let kept = |s: &Site, i| (s.strings(i).len(), s.folder(i).join("seed").exists());
    let before = kept(&s, 0);
    assert!(before.0 >= 2 && before.1);
    assert_eq!(s.at(0).serve(ALL.0, ALL.1), Err(No::Duty("no key is loaded")));
    assert_eq!(s.at(0).name(&key.kid), Err(No::Duty("no certificate")));
    assert_eq!(s.at(0).certify(&key.kid, &other.certificate), Err(No::Step(Abort::Test)));
    assert_eq!(s.at(0).name(&key.kid), Err(No::Duty("no certificate")));
    assert_eq!(s.at(0).hand_out(&key.kid), Err(No::Duty("no certificate")));
    assert_eq!(kept(&s, 0), before);
    // The group names a kid on the words of all parties for this kid.
    let mut words: Vec<_> = (0..5).map(|i| s.at(i).certify(&key.kid, &key.certificate).unwrap()).collect();
    assert!(host::all_loaded(&words, &key.kid, 5) && !host::all_loaded(&words, &other.kid, 5));
    assert!(!host::all_loaded(&words[..4], &key.kid, 5));
    words[3] = words[2];
    assert!(!host::all_loaded(&words, &key.kid, 5));
    words[3] = s.at(3).certify(&other.kid, &other.certificate).unwrap();
    assert!(!host::all_loaded(&words, &key.kid, 5));
    // A certificate erases nothing. The name wipes other strings, the lasting seed and runs in flight.
    let (run, _) = s.at(0).deal().unwrap();
    assert_eq!(kept(&s, 0), before);
    s.at(0).certify(&other.kid, &other.certificate).unwrap();
    let string = |kid: &[u8]| format!("0/string-{}-0", harness::hex(kid));
    // A string that no longer loads stops the name before anything is written or erased.
    let whole = flip(&s.dir.join(string(&key.kid)), 33);
    assert_eq!(s.at(0).name(&key.kid), Err(No::Step(Abort::Test)));
    assert!(kept(&s, 0) == before && !s.folder(0).join("named").exists());
    fs::write(s.dir.join(string(&key.kid)), whole).unwrap();
    fs::hard_link(s.dir.join("0/seed"), s.dir.join("a")).unwrap();
    fs::hard_link(s.dir.join(string(&other.kid)), s.dir.join("b")).unwrap();
    s.at(0).name(&key.kid).unwrap();
    let left = ["a", "b"].map(|name| fs::read(s.dir.join(name)).unwrap());
    assert!(left.iter().all(|x| x.len() >= 128 && x.iter().all(|&b| b == 0)));
    assert_eq!((kept(&s, 0), s.strings(0)), ((1, false), vec![key.kid]));
    assert_eq!(s.at(0).reply(LINK, run, &[]), Err(No::Duty("no such run")));
    assert_eq!(s.at(0).deal().err(), Some(No::Duty("a key is named")));
    assert_eq!(s.at(0).name(&other.kid), Err(No::Duty("the group has named another kid")));
    assert_eq!(s.at(0).name(&key.kid), Ok(()));
    // A crash after the name is written, inside the wipe of the seed: the next start ends the erasure.
    fs::write(s.folder(1).join("named"), key.kid).unwrap();
    let seed = fs::read(s.folder(1).join("seed")).unwrap();
    fs::write(s.folder(1).join("seed"), [&[0; 96], &seed[96..]].concat()).unwrap();
    s.restart(1);
    assert_eq!(kept(&s, 1), (1, false));
    s.at(1).serve(ALL.0, ALL.1).unwrap();
}

#[test]
fn a_string_under_another_name_is_refused() {
    let mut s = Site::new(&plan(3), Seeds::Fixed("other name"));
    let (key, other) = (s.certified(), s.certified());
    let path = |s: &Site, i: usize, kid: &[u8]| s.folder(i).join(format!("string-{}-{i}", harness::hex(kid)));
    let own = fs::read(path(&s, 0, &key.kid)).unwrap();
    // Both strings load under their own names, and not under the name of this file.
    let (party, kid) = (path(&s, 1, &key.kid), path(&s, 0, &other.kid));
    for (from, certificate) in [(party, &key.certificate), (kid, &other.certificate)] {
        let string = fs::read(from).unwrap();
        assert!(keys::load(&s.description, &string[..string.len() - 32], certificate).is_ok());
        fs::write(path(&s, 0, &key.kid), string).unwrap();
        assert_eq!(s.at(0).certify(&key.kid, certificate), Err(No::Step(Abort::Refused)));
    }
    fs::write(path(&s, 0, &key.kid), own).unwrap();
    assert!(s.at(0).certify(&key.kid, &key.certificate).is_ok());
}

#[test]
fn a_start_tests_what_it_reads_and_changes_nothing() {
    let mut s = Site::new(&plan(3), Seeds::Fixed("damage"));
    let key = s.certified();
    s.adopt(&key, &mut quiet).unwrap();
    s.hosts[0] = None;
    let start = |limits| Host::start(&s.folder(0), 0, &s.description, limits, s.source(0));
    let serves = |limits| start(limits).unwrap().serve(ALL.0, ALL.1).is_ok();
    let path = |kind| s.folder(0).join(format!("{kind}-{}-0", harness::hex(&key.kid)));
    let (test, build) = (No::Step(Abort::Test), No::Duty("another build made the string"));
    let cases =
        [("string", 33, &test), ("certificate", 1, &test), ("string", 1, &build), ("string", 16, &build)];
    for (kind, back, no) in cases {
        let old = flip(&path(kind), back);
        assert!(!serves(LIMITS) && start(LIMITS).unwrap().name(&key.kid).err().as_ref() == Some(no));
        fs::remove_file(path(kind)).unwrap();
        assert!(!serves(LIMITS));
        fs::write(path(kind), old).unwrap();
        assert!(serves(LIMITS));
    }
    assert!(!serves(Limits { build: [2; 32], ..LIMITS }));
    // A lost certificate can come again. No run starts meanwhile, also if the erasure was cut short.
    fs::remove_file(path("certificate")).unwrap();
    fs::copy(s.folder(0).join("named"), s.folder(0).join("seed")).unwrap();
    File::options().write(true).open(s.folder(0).join("seed")).unwrap().set_len(128).unwrap();
    let mut host = start(LIMITS).unwrap();
    assert_eq!(host.deal().err(), Some(No::Duty("a key is named")));
    host.certify(&key.kid, &key.certificate).unwrap();
    host.name(&key.kid).unwrap();
    host.serve(ALL.0, ALL.1).unwrap();
    drop(host);
    // A file that cannot be read is not taken as absent.
    fs::rename(s.folder(0).join("named"), s.folder(0).join("aside")).unwrap();
    fs::write(s.folder(0).join("named"), &key.kid[..63]).unwrap();
    assert_eq!(start(LIMITS).err(), Some(No::Disk));
    fs::remove_file(s.folder(0).join("named")).unwrap();
    fs::create_dir(s.folder(0).join("named")).unwrap();
    assert_eq!(start(LIMITS).err(), Some(No::Disk));
    // A failure of the disk in the erasure stops the start.
    fs::remove_dir(s.folder(0).join("named")).unwrap();
    fs::rename(s.folder(0).join("aside"), s.folder(0).join("named")).unwrap();
    fs::create_dir(s.folder(0).join("part")).unwrap();
    assert_eq!(start(LIMITS).err(), Some(No::Disk));
}

#[test]
fn a_timeout_ends_a_run_and_drops_no_string() {
    let mut s = Site::new(&plan(3), Seeds::Fixed("timeout"));
    let key = s.certified();
    let run = s.at(0).deal().unwrap().0;
    (0..run + 1).for_each(|handle| s.at(0).expire(handle, None));
    assert_eq!(s.at(0).reply(LINK, run, &[]), Err(No::Duty("no such run")));
    let run = s.at(0).deal().unwrap().0;
    assert_eq!(s.at(0).reply(LINK, run, &[]), Err(No::Step(Abort::Malformed)));
    s.adopt(&key, &mut quiet).unwrap();
}

/// Outside the model: all folders are restored and all sources repeat, so the pool comes back under its old name. The
/// nonces come back too, unless the source gives new bytes at Commit.
#[test]
fn commit_reads_the_source() {
    let (mut s, g) = Site::keyed(&plan(3), Seeds::Fixed("restored"));
    let calls = fs::read(s.folder(0).join("calls")).unwrap();
    let mut commit = |stuck| {
        s.stick(true);
        for i in 0..5 {
            fs::write(s.folder(i).join("calls"), &calls).unwrap();
            s.restart(i);
        }
        s.prepare_for(ALL, V, MSG);
        let r = s.pool(&g, ALL, SMALL, &mut quiet).unwrap();
        s.stick(stuck);
        (*r.c.names()[2], s.send(&r, 0, Step::Commit, &r.c.commit(0)).unwrap())
    };
    let (first, again, mended) = (commit(true), commit(true), commit(false));
    assert!(first == again && first.0 == mended.0 && first.1 != mended.1);
}

/// The same for Roots and Score: the source is mended at the named step, and tr and the scores are compared.
#[test]
fn roots_and_score_read_the_source() {
    let (mut s, g) = Site::keyed(&plan(3), Seeds::Fixed("restored again"));
    let calls = fs::read(s.folder(0).join("calls")).unwrap();
    let mut scores = |at: &'static str| {
        s.stick(true);
        for i in 0..5 {
            fs::write(s.folder(i).join("calls"), &calls).unwrap();
            s.restart(i);
        }
        s.prepare_for(ALL, V, MSG);
        let mut mend = |step, s: &mut Site| s.stick(!(step == at && at == "roots"));
        let r = s.pool(&g, ALL, Layout { blocks: 1, attempts: 16 }, &mut mend).unwrap();
        let sent: Vec<_> = (0..3).map(|i| s.send(&r, i, Step::Commit, &r.c.commit(0)).unwrap()).collect();
        let (mut block, each) = r.c.reveal(r.c.committed(0, &sent).unwrap(), V, CTX, MSG).unwrap();
        let sent: Vec<_> = (0..5).map(|i| s.send(&r, i, Step::Reveal(CTX, MSG), &each[i]).unwrap()).collect();
        let request = r.c.revealed(&mut block, &sent).unwrap();
        s.stick(at != "score");
        (*r.c.names()[2], (0..3).map(|i| s.send(&r, i, Step::Score, &request).unwrap()).collect::<Vec<_>>())
    };
    let (first, again, roots, score) = (scores("never"), scores("never"), scores("roots"), scores("score"));
    assert!(first == again && first.0 != roots.0 && first.0 == score.0 && first.1 != score.1);
}

#[test]
fn a_key_serves_one_protocol() {
    let (seeds, base) = ([[0; 64], [1; 64], [2; 64], [3; 64], [4; 64]], pingo::params::row(5, 5, 3).unwrap());
    let all: Vec<_> = seeds.iter().map(keygen::enrol).collect();
    let ours = keygen::describe(&plan(3), &all).unwrap();
    let theirs = pingo::keygen::describe(&base, &all).unwrap();
    let here = |d: &[u8]| KeyGen::start(&seeds[0], &keygen::digest(d), 0, d, &[0; 64]).is_ok();
    let there =
        |d: &[u8]| pingo::keygen::KeyGen::start(&seeds[0], &keygen::digest(d), 0, d, &[0; 64]).is_ok();
    assert_eq!([here(&ours), here(&theirs), there(&ours), there(&theirs)], [true, false, false, true]);
    let made = keys::generated(&mut Meter::new(5), &plan(3), Seeds::Fixed("one protocol"));
    let (d, string, certificate) = (&made.description, &made.disks[0], &made.certificate);
    assert!(keys::load(d, string, certificate).is_ok());
    let kid = keygen::named(d, string).unwrap().1;
    assert!(pingo::keygen::load(d, (&kid, 0), string, certificate).is_err());
    assert!(pingo::bound::load(d, (&kid, 0), string, certificate, &[0; 32]).is_err());
}

#[test]
fn a_restart_in_signing_ends_pool_and_approvals() {
    let (mut s, g) = Site::keyed(&plan(3), Seeds::Fixed("restarts in signing"));
    s.prepare_for(ALL, V, MSG);
    let steps = ["start", "coins", "roots", "toss", "ready", "commit", "reveal", "score", "prove", "answer"];
    for name in steps {
        let mut done = false;
        let mut hook = |step, s: &mut Site| {
            if step == name && !core::mem::replace(&mut done, true) {
                s.restart(2);
                s.prepare_one(2, ALL, V, MSG);
            }
        };
        let one = Layout { blocks: 1, attempts: 16 };
        let out = s.pool(&g, ALL, one, &mut hook).and_then(|mut r| {
            let out = s.sign(&g, &mut r, V, MSG, &mut hook);
            s.end(&r);
            out
        });
        assert_eq!((name, out.err()), (name, Some(No::Duty("no such pool"))));
    }
    // The key is loaded again, and the approval is gone until the application gives it again.
    s.restart(2);
    let request = Coordinator::new(g.clone(), ALL.0, ALL.1, SMALL).unwrap().1;
    assert_eq!(s.at(2).open(LINK, &request).err(), Some(No::Step(Abort::Refused)));
    s.at(2).serve(ALL.0, ALL.1).unwrap();
    let mut r = s.pool(&g, ALL, SMALL, &mut quiet).unwrap();
    assert_eq!(s.block(&mut r, V, MSG, &mut quiet), Err(No::Duty("no approval for this set")));
    s.approve_for(2, ALL.0, CTX, MSG);
    s.sign(&g, &mut r, V, MSG, &mut quiet).unwrap();
}

#[test]
fn the_set_of_approvers_picks_the_call() {
    let (mut s, g) = Site::keyed(&plan(3), Seeds::Fixed("routing"));
    s.prepare_for(ALL, 0, MSG);
    let r = s.pool(&g, ALL, SMALL, &mut quiet).unwrap();
    let commit = |s: &mut Site, i: usize| s.send(&r, i, Step::Commit, &r.c.commit(0)).unwrap();
    let sent: Vec<_> = (0..3).map(|i| commit(&mut s, i)).collect();
    let each = r.c.reveal(r.c.committed(0, &sent).unwrap(), V, CTX, MSG).unwrap().1;
    let reveal = |s: &mut Site, i: usize, msg, m: &[u8]| s.send(&r, i, Step::Reveal(CTX, msg), m);
    // Helpers, active and idle, serve with no approval. An approver gets none from the request of a helper, or from other words.
    assert!(reveal(&mut s, 1, MSG, &each[1]).is_ok() && reveal(&mut s, 3, MSG, &each[3]).is_ok());
    let missing = Err(No::Duty("no approval for this set"));
    assert_eq!(reveal(&mut s, 0, MSG, &each[1]), missing);
    s.approve_for(0, ALL.0, CTX, b"another message");
    s.approve_for(0, ALL.0, b"another context", MSG);
    s.approve_for(0, &[0, 1, 2, 3], CTX, MSG);
    s.approve_outside(0, MSG);
    for (did, kid, party) in [([0; 64], g.kid, 0), (g.did, [0; 64], 0), (g.did, g.kid, 1)] {
        s.at(0).approve_for(Approval {
            did,
            kid,
            set: ALL.0.to_vec(),
            party,
            ctx: CTX.into(),
            message: MSG.into(),
        });
    }
    assert_eq!(reveal(&mut s, 0, MSG, &each[0]), missing);
    assert_eq!(reveal(&mut s, 4, MSG, &each[4]), missing);
    // These refusals changed nothing.
    for i in [0, 4] {
        s.approve_for(i, ALL.0, CTX, MSG);
        assert!(reveal(&mut s, i, MSG, &each[i]).is_ok());
    }
}

#[test]
fn the_two_kinds_of_approval_stay_apart() {
    let row = find(Kind::Teams, false, 25, 6).unwrap();
    let (mut s, g) = Site::keyed(&keys::plan(&row), Seeds::Fixed("kinds"));
    let (set, named) = keys::sets(&g.plan, 0);
    let (sets, away) = ((&set[..], &named[..]), 23);
    let v = set[..4].iter().fold(1u64 << away, |v, i| v | 1 << i);
    s.prepare_for(sets, v ^ 1 << away, MSG);
    let mut r = s.pool(&g, sets, Layout { blocks: 8, attempts: 6 }, &mut quiet).unwrap();
    let missing = Err(No::Duty("no approval from outside"));
    s.approve_for(away, &set, CTX, MSG);
    s.approve_outside(away, b"another message");
    for (did, kid, party, ctx) in [
        ([0; 64], g.kid, away, CTX),
        (g.did, [0; 64], away, CTX),
        (g.did, g.kid, 0, CTX),
        (g.did, g.kid, away, &b"another context"[..]),
    ] {
        s.at(away).approve_outside(Outside { did, kid, party, ctx: ctx.into(), message: MSG.into() });
    }
    assert_eq!(s.block(&mut r, v, MSG, &mut quiet), missing);
    s.approve_outside(away, MSG);
    // A key that is changed on the way opens no sd, and the coordinator holds Score back.
    s.spoiled = Some(away);
    assert_eq!(s.block(&mut r, v, MSG, &mut |step, _| assert_ne!(step, "score")), Ok(None));
    s.spoiled = None;
    s.sign(&g, &mut r, v, MSG, &mut quiet).unwrap();
    // The step keeps no state and repeats its bytes, and the word ends with the process.
    let keys = s.at(away).keys_for(LINK, &r.c.keepers(0), CTX, MSG);
    assert!(keys.is_ok() && keys == s.at(away).keys_for(LINK, &r.c.keepers(0), CTX, MSG));
    s.restart(away);
    assert_eq!(s.at(away).keys_for(LINK, &r.c.keepers(0), CTX, MSG).err(), missing.err());
}

#[test]
fn a_closed_key_gives_no_keys_from_outside() {
    let plan = keys::plan(&find(Kind::Teams, false, 25, 6).unwrap()).close().unwrap();
    let (mut s, g) = Site::keyed(&plan, Seeds::Fixed("closed"));
    let (set, named) = keys::sets(&plan, 0);
    let v = set[..5].iter().fold(0u64, |v, i| v | 1 << i);
    s.prepare_for((&set, &named), v | 1 << 23, MSG);
    let mut r = s.pool(&g, (&set, &named), Layout { blocks: 8, attempts: 6 }, &mut quiet).unwrap();
    assert_eq!(s.at(23).keys_for(LINK, &r.c.keepers(0), CTX, MSG), Err(No::Step(Abort::Refused)));
    s.sign(&g, &mut r, v, MSG, &mut quiet).unwrap();
}

#[test]
fn a_pool_hears_one_link_and_repeats_its_bytes() {
    let (mut s, g) = Site::keyed(&plan(3), Seeds::Fixed("links"));
    s.prepare_for(ALL, V, MSG);
    let mut r = s.pool(&g, ALL, SMALL, &mut quiet).unwrap();
    let (handle, request) = (r.handles[0], r.c.commit(5));
    // A step out of turn ends a pool, but not from another link or under an old number.
    assert_eq!(s.at(0).step((LINK + 1, 1 << 40), handle, Step::Toss, &[]), Err(No::Duty("another link")));
    let other = Err(No::Duty("another link"));
    assert!(
        s.at(0).close(LINK + 1, handle, None) == other && s.at(0).close(LINK + 1, handle, Some(5)) == other
    );
    assert!(
        s.at(0).open(LINK + 1, &[]).map(drop) == other && s.at(0).reply(LINK + 1, 0, &[]).map(drop) == other
    );
    assert_eq!(s.at(0).keys_for(LINK + 1, &[], CTX, MSG).map(drop), other);
    assert_eq!(s.at(0).step((LINK, 1), handle, Step::Toss, &[]), Err(No::Duty("an old message")));
    let first = s.send(&r, 0, Step::Commit, &request);
    let from = (LINK, s.sent);
    assert!(first.is_ok() && first == s.at(0).step(from, handle, Step::Commit, &request));
    assert_eq!(s.at(0).step(from, handle, Step::Commit, &[4, 0]), Err(No::Duty("an old message")));
    assert_eq!(s.at(0).step(from, handle, Step::Score, &request), Err(No::Duty("an old message")));
    s.sign(&g, &mut r, V, MSG, &mut quiet).unwrap();
    // Under a new number the request goes to the library, which uses the block up.
    assert_eq!(s.send(&r, 0, Step::Commit, &request), Err(No::Step(Abort::Refused)));
    let from = (LINK, s.sent);
    assert_eq!(s.at(0).step(from, handle, Step::Commit, &request), Err(No::Duty("an old message")));
    assert!(matches!(s.send(&r, 0, Step::Toss, &[]), Err(No::Step(_))));
    assert_eq!(s.send(&r, 0, Step::Commit, &request), Err(No::Duty("no such pool")));
    // A failed Ready drops the pool too.
    s.end(&r);
    let r = s.pool(&g, ALL, SMALL, &mut quiet).unwrap();
    assert!(matches!(s.send(&r, 0, Step::Ready, &[]), Err(No::Step(_))));
    assert_eq!(s.send(&r, 0, Step::Commit, &request), Err(No::Duty("no such pool")));
    // In a pool of one attempt, replies of the engine repeat from one round to the next.
    s.end(&r);
    s.pool(&g, ALL, Layout { blocks: 1, attempts: 1 }, &mut quiet).unwrap();
}

#[test]
fn pools_are_bounded() {
    let (mut s, g) = Site::keyed(&plan(3), Seeds::Fixed("bounds"));
    s.prepare_for(ALL, V, MSG);
    let request =
        |blocks, attempts| Coordinator::new(g.clone(), ALL.0, ALL.1, Layout { blocks, attempts }).unwrap().1;
    assert_eq!(s.at(0).open(LINK, &request(17, 16)).err(), Some(No::Step(Abort::Refused)));
    assert_eq!(s.at(0).open(LINK, &request(16, 17)).err(), Some(No::Step(Abort::Refused)));
    let first = s.at(0).open(LINK, &request(16, 16)).unwrap().0;
    s.at(0).open(LINK, &request(1, 1)).unwrap();
    assert_eq!(s.at(0).open(LINK, &request(1, 1)).err(), Some(No::Duty("too many pools")));
    s.at(0).expire(first, None);
    s.at(0).open(LINK, &request(1, 1)).unwrap();
}

#[test]
fn a_closed_block_serves_no_step() {
    let (mut s, g) = Site::keyed(&plan(3), Seeds::Fixed("closing"));
    s.prepare_for(ALL, V, MSG);
    let layout = Layout { blocks: 1, attempts: 16 };
    let steps = [
        (0, "reveal"),
        (3, "reveal"),
        (1, "score"),
        (2, "prove"),
        (3, "answer"),
        (4, "answer"),
        (5, "never"),
    ];
    for (who, at) in steps {
        let mut r = s.pool(&g, ALL, layout, &mut quiet).unwrap();
        let handles = r.handles.clone();
        let mut close = |step, s: &mut Site| {
            if step == at {
                s.at(who).expire(handles[who], Some(0));
            }
        };
        let out = s.block(&mut r, V, MSG, &mut close);
        assert_eq!(out.err(), (who < 5).then_some(No::Step(Abort::Refused)));
        s.end(&r);
    }
}
