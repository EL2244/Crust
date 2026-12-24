//! Entries, the lists that their digest reads and the steps of the key check leave no secret in a freed block.
#![allow(unsafe_code)]
#[allow(dead_code)]
mod common;

use glaze::check::{self, Steps};
use glaze::draw::Draw;
use glaze::key::Rest;
use glaze::list::{self, Entry, List, Load};
use glaze::{dealer, params, session};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;
use std::sync::Mutex;

static FREED: Mutex<Vec<Vec<u8>>> = Mutex::new(Vec::new());

thread_local! {
    static BUSY: Cell<bool> = const { Cell::new(false) };
}

/// An allocator that keeps a copy of each freed block of 32 bytes or more. A block that grows moves. It reads bytes that
/// may be unset, which lies outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if layout.size() >= 32 && BUSY.try_with(|busy| busy.replace(true)) == Ok(false) {
            let copy = unsafe { std::slice::from_raw_parts(block, layout.size()) }.to_vec();
            FREED.lock().unwrap().push(copy);
            BUSY.set(false);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

type Marks = Vec<(&'static str, Vec<u8>)>;

/// Runs the test's own work on secrets, whose freed blocks are not kept.
fn aside<X>(work: impl FnOnce() -> X) -> X {
    BUSY.set(true);
    let out = work();
    BUSY.set(false);
    out
}

/// Sixteen values near both ends of share, rest and kappa, each pair key and the digest, as they lie in memory.
fn marks(e: &Entry) -> Marks {
    aside(|| {
        let wide = |x: &[i64]| x.iter().flat_map(|v| v.to_ne_bytes()).collect::<Vec<u8>>();
        let mut out = vec![("digest", e.digest.to_vec())];
        for x in [&e.kappa[..16], &e.kappa[112..]] {
            out.push(("kappa", x.iter().flat_map(|v| v.to_ne_bytes()).collect()));
        }
        for (name, x) in [("share", &e.share), ("rest", &e.rest)] {
            out.extend([(name, wide(&x[0][16..32])), (name, wide(&x[x.len() - 1][224..240]))]);
        }
        out.extend(e.pairs.iter().map(|p| ("pair key", p.to_vec())));
        out
    })
}

/// The names of the marks that a freed block holds. It empties the record.
fn found(sought: Marks) -> Vec<&'static str> {
    aside(|| {
        let freed = std::mem::take(&mut *FREED.lock().unwrap());
        let held = |mark: &[u8]| freed.iter().any(|b| b.windows(mark.len()).any(|w| w == mark));
        let mut names: Vec<_> = sought.into_iter().filter(|m| held(&m.1)).map(|m| m.0).collect();
        names.dedup();
        names
    })
}

/// The digest of section 3 of specs/glaze-centred.md, formed again.
fn seal(g: &[u8; 64], e: &mut Entry) {
    let wide = |x: &[[i64; 256]]| -> Vec<u8> { x.iter().flatten().flat_map(|v| v.to_le_bytes()).collect() };
    let kappa: Vec<u8> = e.kappa.iter().flat_map(|v| v.to_le_bytes()).collect();
    let pairs: Vec<u8> = e.set.iter().flat_map(|&j| e.pairs[j]).collect();
    let (set, scale) = (list::mask(&e.set).to_le_bytes(), (e.scale as u32).to_le_bytes());
    let (share, rest) = (wide(&e.share), wide(&e.rest));
    let parts: [&[u8]; 10] =
        [g, &[e.version], &[e.id as u8], &[e.row], &set, &scale, &share, &rest, &kappa, &pairs];
    Draw::new("glaze/entry", &parts).fill(&mut e.digest[..]);
}

const NONE: [&str; 0] = [];

#[test]
fn entries_and_steps_leave_nothing() {
    let eight = List::new(&list::row(17).unwrap(), &[17, 112], &[]).unwrap();
    let (_, dealt) = dealer::deal_listed(&eight, glaze_proof::Params::level192(), &[7; 32]).unwrap();
    assert_eq!(found(marks(&dealt[1][3])), NONE, "dealt");
    // At 5 of 7 share and rest differ, and two pair keys lie outside the set.
    let key = common::Listed::deal(&[1, 101], 0, 1).unwrap();
    let g = session::key_name(&key.public());
    found(Vec::new());
    let made = key.entries(1).unwrap();
    let sought = marks(&made[2]);
    assert!(made[2].share != made[2].rest && sought.len() == 7 + 7);
    assert_eq!(found(sought), NONE, "made");
    let sought = marks(&made[2]);
    drop(made);
    assert_eq!(found(sought), NONE, "dropped");
    type Case = (fn(&mut Entry), bool, Result<(), Load>);
    let cases: [Case; 7] = [
        (|_| {}, true, Ok(())),
        (|e| e.version += 1, true, Err(Load::Unlisted)),
        (|e| e.scale += 1, true, Err(Load::Unlisted)),
        (|e| e.kappa[127] ^= 1, false, Err(Load::Damaged)),
        (|e| e.share[5][7] = 1 << 40, true, Err(Load::Faulty)),
        (|e| e.rest[5][7] = 1 << 21, true, Err(Load::Faulty)),
        (|e| e.kappa[127] ^= 1, true, Err(Load::Faulty)),
    ];
    for (i, (change, sealed, verdict)) in cases.into_iter().enumerate() {
        let mut e = key.entries(1).unwrap().remove(2);
        change(&mut e);
        if sealed {
            aside(|| seal(&g, &mut e));
        }
        let sought = marks(&e);
        found(Vec::new());
        assert_eq!(list::load(&g, &key.list, e).map(drop), verdict, "{i}");
        assert_eq!(found(sought), NONE, "loaded {i}");
    }
    let e = key.entries(1).unwrap().remove(2);
    let (d, rest) = (params::derive(&list::row(1).unwrap()), Rest { x: e.rest.clone(), scale: e.scale });
    let mut steps = Box::new(Steps { upper: [0; 3], target: [0; 128] });
    assert!(check::run(&d, &rest, &mut steps).is_ok());
    let wide = |x: &[i128]| x.iter().flat_map(|v| v.to_ne_bytes()).collect::<Vec<u8>>();
    let ends =
        [("upper", &steps.upper[..]), ("target", &steps.target[..2]), ("target", &steps.target[126..])];
    let sought = aside(|| ends.map(|(name, x)| (name, wide(x))).to_vec());
    drop(black_box(steps));
    assert_eq!(found(sought), NONE, "steps");
    // The control: copies that are freed are found, each under its name.
    drop(black_box((e.share.clone(), e.rest.clone(), e.pairs.clone(), e.kappa.clone(), e.digest.clone())));
    assert_eq!(found(marks(&e)), ["digest", "kappa", "share", "rest", "pair key"]);
}
