//! Duties of the host in key generation for Glaze (section 5 of the specification), and limits 3, 4 and 6 of the proof,
//! played as in keygen.rs. A host is a map from names to strings, and a play names the duty that it drops.
#![allow(unsafe_code)]
mod keygen_common;
use keygen_common::*;
use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

/// The size of the 15 seeds of a run.
const SEEDS: usize = 480;
static LIVE: [AtomicUsize; 256] = [const { AtomicUsize::new(0) }; 256];

/// An allocator that notes the live blocks of this size, so that a play can read them as a reader of memory does.
struct Noting;

// SAFETY: each call goes to the system's allocator with the same arguments.
unsafe impl GlobalAlloc for Noting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let block = unsafe { System.alloc_zeroed(layout) };
        if layout.size() == SEEDS {
            LIVE.iter().any(|x| x.compare_exchange(0, block as usize, SeqCst, SeqCst).is_ok());
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if layout.size() == SEEDS {
            LIVE.iter().any(|x| x.compare_exchange(block as usize, 0, SeqCst, SeqCst).is_ok());
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static NOTING: Noting = Noting;

/// One test at a time, so that no block is freed while it is read.
static ALONE: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// A key for one listed set is certified, and honest parties keep no seeds. The coordinator starts a second run at
/// party 1 and lets it stall after round 2. Then all live blocks of 480 bytes are read, beside the seeds of four
/// cheaters. All other runs have ended by then.
#[test]
fn a_stalled_run_holds_seeds() {
    let _alone = ALONE.lock();
    let g = Rig::new(&[0b11111], false);
    let (p, mut ring) = (&g.plan, g.ring(1));
    let names = ring.until(5).unwrap().names();
    let known = p.pieces(&names, &g.held(&[3, 4, 5, 6], 1, &ring), |_| 1);
    let (record, cert, t) = (&ring.end(0).record, listed(ring.sent(5)), p.opened(&ring.end(0).record).1);
    let fresh = g.ring(2).sent(1).to_vec();
    let mixed = with(ring.sent(1), &[(0, fresh[0].all.clone())]);
    let plays = [
        (ring.sent(1), "the recorded parcels beside their commitments", "certified, and a forgery passes"),
        (&fresh, "the parcels of the second run", "certified, and no forgery"),
        (&mixed, "the recorded parcels beside another commitment", "party 1 refuses in round 2 (Test)"),
    ];
    for (shown, name, expected) in plays {
        let play = || {
            let shown = reply(&with(shown, &[(1, fresh[1].all.clone())]), 1);
            let stalled = p.copy(&g.machines[1], &g.starts(2)[1], &[shown])?;
            let blocks = LIVE.each_ref().map(|x| x.load(SeqCst)).into_iter().filter(|&x| x != 0);
            // SAFETY: the other tests wait on the lock, and this thread frees no noted block before the copy.
            let read: Vec<u8> = blocks
                .flat_map(|x| unsafe { std::slice::from_raw_parts(x as *const u8, SEEDS) }.to_vec())
                .collect();
            drop(stalled);
            let key = |seed: &[u8]| {
                let mut key = p.draw(&names, 0b111, &Held::from([(0b111, seed.try_into().unwrap())]));
                add(&mut key, 1, &known);
                (p.image(&names.rho, &residues(&key)) == t).then_some(key)
            };
            Ok(judged(p, record, &cert, &read.chunks(32).find_map(key).unwrap_or(known.clone())))
        };
        report(name, &told(play()), expected);
    }
}

/// How a host files a string.
#[derive(Clone, Copy, PartialEq)]
enum Filing {
    /// Under kid and party, before the signature leaves.
    Sound,
    /// Once the certificate comes, from one place in memory that the next run takes.
    Late,
    /// Under the party alone.
    NoKid,
    /// Under kid alone.
    NoParty,
}

type Disk = BTreeMap<(Vec<u8>, usize), Vec<u8>>;

fn name(how: Filing, record: &[u8], i: usize) -> (Vec<u8>, usize) {
    let kid = glaze_keygen::store::kid(record).to_vec();
    (if how == Filing::NoKid { Vec::new() } else { kid }, if how == Filing::NoParty { 0 } else { i })
}

/// The count of parties whose string loads under the record of this run. Party i runs on host i / per.
fn holders(g: &Rig, disks: &[Disk], per: usize, how: Filing, ring: &Ring) -> usize {
    let (record, cert) = (&ring.end(0).record, listed(ring.sent(5)));
    assert!(g.plan.verify(record, &cert).is_some());
    let loads = |&i: &usize| {
        disks[i / per].get(&name(how, record, i)).is_some_and(|s| g.plan.load(record, i, s, &cert).is_ok())
    };
    g.others(&[]).iter().filter(|i| loads(i)).count()
}

/// The coordinator alone holds the certificate of a first run back, finishes a second run, and then delivers the first.
#[test]
fn filing_of_strings() {
    let _alone = ALONE.lock();
    let g = Rig::new(&[], false);
    let (mut first, mut second) = (g.ring(1), g.ring(2));
    first.until(5).unwrap();
    second.until(5).unwrap();
    let plays = [
        (Filing::Sound, 1, "all duties", 7),
        (
            Filing::Late,
            1,
            "the string waits in memory for its certificate, and the second run takes its place",
            0,
        ),
        (Filing::NoKid, 1, "one file for each party", 0),
        (Filing::Sound, 2, "all duties, two parties on a host", 7),
        (Filing::NoParty, 2, "one file for each kid, two parties on a host", 4),
    ];
    for (how, per, text, expected) in plays {
        let (mut disks, mut memory) = (vec![Disk::new(); 7], vec![None; 7]);
        let mut write =
            |i: usize, end: &Signed| disks[i / per].insert(name(how, &end.record, i), end.string.clone());
        for (i, ring) in [&first, &second].iter().flat_map(|ring| (0..7).map(move |i| (i, ring))) {
            memory[i] = Some(ring.end(i));
            if how != Filing::Late {
                write(i, ring.end(i));
            }
        }
        for (i, ring) in [&second, &first].iter().flat_map(|ring| (0..7).map(move |i| (i, ring))) {
            memory[i]
                .filter(|end| how == Filing::Late && end.record == ring.end(i).record)
                .map(|end| write(i, end));
        }
        let line = |count: usize| format!("{count} of 7 parties load the first key");
        report(text, &line(holders(&g, &disks, per, how, &first)), &line(expected));
    }
}

/// The coordinator alone finishes two runs. It names the first kid to four parties and the second to three. The last
/// lines count what is left after the loss of stores.
#[test]
fn two_keys_and_lost_stores() {
    let _alone = ALONE.lock();
    let g = Rig::new(&[], false);
    let (mut first, mut second) = (g.ring(1), g.ring(2));
    let sound = |ring: &Ring| {
        let (record, cert) = (&ring.end(0).record, listed(ring.sent(5)));
        signs(
            &g.group(record, &cert),
            g.keys(record, &cert, &[2, 3, 4, 5, 6], |i| ring.end(i).string.clone()),
            g.seeds,
        )
    };
    let both = sound(first.until(5).unwrap()) && sound(second.until(5).unwrap());
    report(
        "two runs on one description",
        if both { "both keys sign" } else { "a key does not sign" },
        "both keys sign",
    );
    for (obeys, text, expected) in
        [(false, "no wipe on its word", (7, 7)), (true, "a wipe on its word", (4, 3))]
    {
        let mut disks = vec![Disk::new(); 7];
        for (i, disk) in disks.iter_mut().enumerate() {
            let file =
                |ring: &Ring| (name(Filing::Sound, &ring.end(i).record, i), ring.end(i).string.clone());
            disk.extend([file(&first), file(&second)]);
            let named = file(if i < 4 { &first } else { &second }).0;
            disk.retain(|at, _| !obeys || *at == named);
        }
        let count = |ring| holders(&g, &disks, 1, Filing::Sound, ring);
        let line = |(a, b)| format!("{a} parties load the first key and {b} the second, where a set needs 5");
        report(text, &line((count(&first), count(&second))), &line(expected));
    }
    for (lost, expected) in [(&[0][..], (6, 35)), (&[0, 1], (1, 35)), (&[0, 1, 2], (0, 34))] {
        let left: Held = g.others(lost).iter().flat_map(|&i| g.plan.stored(&first.end(i).string)).collect();
        let sets = subsets(7, 5).iter().filter(|&&s| s & set_of(lost) == 0).count();
        let line = |(a, b)| format!("{a} of 21 sets have all their stores, and {b} of 35 seeds are left");
        report(&format!("{} lost stores", lost.len()), &line((sets, left.len())), &line(expected));
    }
}
