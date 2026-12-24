//! No block of the heap that a deal, a check, a store or a key frees holds a seed, a root, a copy, a noise, a sum of
//! copies, a share or a rest. A buffer that is written many times is searched for its last value.
#![allow(unsafe_code)]
use crate::common;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

use glaze_groups::class::{BITS, Class, GRID};
use glaze_groups::copies::Source;
use glaze_groups::deal::Deal;
use glaze_groups::rests::{self, Job};
use glaze_groups::sets;
use glaze_groups::shamir;
use glaze_groups::store::Store;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static FREED: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

/// An allocator that keeps a copy of each block that it frees, unless it is zero. A block that grows moves.
/// It reads bytes that may be unset, which lies outside the language's rules.
struct Keep;

unsafe impl GlobalAlloc for Keep {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if ON.try_with(|on| on.replace(false)) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            if bytes.iter().any(|&b| b != 0) {
                let _ = FREED.try_with(|freed| freed.borrow_mut().push(bytes.to_vec()));
            }
            ON.set(true);
        }
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static KEEP: Keep = Keep;

/// Runs work with the watch on.
fn watched<T>(work: impl FnOnce() -> T) -> T {
    ON.set(true);
    let out = work();
    ON.set(false);
    out
}

/// The count of freed blocks that hold a secret.
fn left(secrets: &[Vec<u8>]) -> usize {
    let holds = |block: &&Vec<u8>| secrets.iter().any(|s| block.windows(s.len()).any(|w| w == &s[..]));
    FREED.take().iter().filter(holds).count()
}

/// The first 32 bytes of values as they lie in memory.
fn raw<T>(x: &[T]) -> Vec<u8> {
    unsafe { std::slice::from_raw_parts(x.as_ptr().cast(), 32) }.to_vec()
}

/// The large sets and windows whose copies party 2 adds, in their order, for these parties and each subset of among.
fn larges(class: &Class, with: u32, among: u32) -> Vec<(u32, u32)> {
    let mut parts = Vec::from_iter(std::iter::successors(Some(among), |&p| Some(p.checked_sub(1)? & among)));
    parts.rotate_right(1);
    let large = parts.into_iter().map(|p| with | p | 4).filter(|z| z.count_ones() as usize > class.small());
    let windows = |z| sets::windows(z, class.h()).into_iter().filter(|w| w & 4 != 0).map(move |w| (z, w));
    large.flat_map(windows).collect()
}

/// Party 2 at a row where each third party is idle, with so many jobs of the check that leave two idle parties free.
pub fn no_secret_is_left(row: u8, jobs: usize) {
    let class = common::class(&[row], &[]);
    let (n, t, m, l, polys) = (class.n(), class.t(), class.m(), class.l(), class.polys());
    let (set, lowest) = (Vec::from_iter((0..n).filter(|i| i % 3 != 1)), Vec::from_iter(0..t));
    let (others, jobs) = (sets::all(n) ^ 4, &rests::jobs(&class, 2, m - 3)[..jobs]);
    let Job::From(start) = jobs[0] else { panic!("no walk") };
    let [next, more] = [m - 2, m - 1].map(|count| sets::subsets(others, count)[0]);
    let deal = || Deal::under(&class, &[5; 64], &[6; 64], [1; 32]).expect("a deal");
    let mut stores = common::unchecked(deal());
    let (record, keys) = (stores[2].record().clone(), common::keys(&stores, row, &set));
    let (key, at) = (&keys[1], record.bytes().len() - 736 * (polys - l) - 160);
    let name = |from: usize| record.bytes()[from..from + 64].try_into().expect("a name");
    let (source, bytes, b) =
        (Source::new(&class, name(at), name(at + 64)), stores[2].write(), stores[2].body());
    let mut secrets =
        vec![raw(&key.pairs[2]), raw(&b.pairs[0]), raw(&b.seeds.own[..]), raw(&b.seeds.shared[7])];
    secrets.extend([raw(&b.share[0]), raw(&b.drawn[..]), raw(&key.share[0]), raw(&key.tested.rest.x[0])]);
    secrets.extend([
        raw(&key.tested.kappa),
        raw(&key.kappa()),
        raw(&key.tested.inverse),
        raw(&key.tested.phi),
    ]);
    secrets.push(raw(&bytes[bytes.len() - 48..]));
    // The own copy, and the last copy of a table, of the rest for this set, of the first job and of the last sum.
    let top = sets::subsets(others, class.small() - 1).pop().expect("a set") | 4;
    let pair = (2..m + 1).rev().find_map(|z| sets::first_with(n, class.h(), z, 2, n - 1)).expect("a set");
    let (single, line) =
        (larges(&class, 0, sets::all(n) ^ glaze::list::mask(&set)), larges(&class, more ^ start, start));
    for (z, window) in [(4, 4), (top, top), single[single.len() - 1], line[line.len() - 1], pair] {
        let (mut root, mut x) = ([0; 64], vec![[0; 256]; polys]);
        source.root(2, &b.seeds, window, &mut root);
        assert!(source.copy(2, &b.seeds, z, window, &mut x));
        secrets.extend([raw(&root), raw(&x[0]), raw(&x[polys - 1])]);
    }
    // The last sum, and the sums of small sets where the first job starts and one step further.
    let (w, mut x) = (class.weights(t).expect("weights"), vec![[0; 256]; polys]);
    assert!(source.sum(2, &b.seeds, n - 1, &mut x));
    secrets.push(raw(&x[0]));
    for idle in [start, next] {
        let mut sum = [0i64; 4];
        for z in (0..class.small()).flat_map(|count| sets::subsets(others, count)).map(|z| z | 4) {
            assert!(source.copy(2, &b.seeds, z, z, &mut x));
            let weight = w[z.count_ones() as usize - 1][(z & !idle).count_ones() as usize - 1];
            (0..4).for_each(|c| sum[c] += weight * x[0][c] as i64);
        }
        secrets.push(raw(&sum));
    }
    // The sums of a table, a rest of the first job, the first bytes of a stream, the sums of large sets for this set,
    // in one line of the walk and at one of its ends, and the first part of the key.
    let table = rests::Table::new(&source, 2, &b.seeds).expect("a table");
    secrets.extend(table.view().map(|x| raw(&x)));
    secrets.push(raw(&table.rest(sets::all(n) ^ more).expect("a rest").x[0]));
    drop(table);
    let mut root = [0; 64];
    source.root(2, &b.seeds, 4, &mut root);
    let four = 4u64.to_le_bytes();
    let parts: [&[u8]; 4] = [&record.bytes()[at + 64..at + 128], &four, &four, &root];
    secrets.push(glaze::draw::Draw::new("glaze-groups/copy", &parts).key().to_vec());
    for copies in [single, line, larges(&class, 0, more)] {
        let mut sum = [0i32; 8];
        for (z, window) in copies {
            assert!(source.copy(2, &b.seeds, z, window, &mut x));
            let weight = (w[z.count_ones() as usize - 1][0] >> BITS) as i32;
            (0..8).for_each(|c| sum[c] += weight * x[0][c]);
        }
        secrets.push(raw(&sum));
    }
    let first = |c: usize| {
        let scaled = keys.iter().map(|k| k.share[0][c]).sum::<i64>();
        ((scaled + 524_286).rem_euclid(1_048_573) - 524_286) / class.scale()
    };
    secrets.push((0..16).flat_map(|c| first(c).to_le_bytes()).collect());
    for prime in [1_048_573, 8_380_417] {
        secrets.push((0..16).flat_map(|c| (first(c).rem_euclid(prime) as u32).to_le_bytes()).collect());
    }
    // A part with its noise, and a term and a sum of the dealer's test.
    let (mut key, mut noise) = ([0; 64], [0; 64]);
    glaze::draw::Draw::new("glaze-groups/deal", &[&[5; 64], &class.digest(), &[6; 64]]).fill(&mut key);
    glaze::draw::Draw::new("glaze-groups/deal-draw", &[&key, &[3], &4u32.to_le_bytes()]).fill(&mut noise);
    let (b, weight) = (stores[2].body(), shamir::weight(&lowest, 2, 0));
    let part = source.part(2, &b.seeds, &noise).expect("a part");
    secrets.extend([raw(&noise), part[0][..16].iter().flat_map(|x| x.to_le_bytes()).collect()]);
    secrets.push(raw(&shamir::scaled(&b.share, weight, l)[0]));
    let shape = class.shape([((8 * m * m) as u64) << (2 * GRID); 2]);
    let mut blocks = vec![[0; 136]; shape.blocks()];
    let mut stream = glaze::draw::Draw::new("glaze-groups/centre", &[parts[0], &four, &noise]);
    blocks.iter_mut().for_each(|block| stream.fill(block));
    let (one, two) = x.split_at_mut(l);
    assert!(shape.sample(&blocks, one, two));
    secrets.push(raw(&x[0]));
    let mut sum = [0i64; 4];
    for i in 0..t {
        let term = shamir::scaled(&stores[i].body().share, shamir::weight(&lowest, i, 0), l);
        (0..4).for_each(|c| sum[c] += term[0][c]);
    }
    secrets.push(raw(&sum));
    let made = watched(deal);
    assert_eq!(left(&secrets), 0, "deal");
    watched(|| {
        let table = made.table(2).expect("a table");
        jobs.iter().for_each(|&j| assert!(table.check(j).is_ok()));
    });
    assert_eq!(left(&secrets), 0, "check");
    watched(|| drop(made.unchecked().expect("stores")));
    assert_eq!(left(&secrets), 0, "finish");
    watched(|| assert!(deal().finish(&[]).is_none()));
    assert_eq!(left(&secrets), 0, "refused finish");
    watched(|| {
        let store = Store::read(&record, 2, &bytes).expect("a store");
        drop(store.drawn().expect("a table").key(row, &set).expect("a key"));
        drop(store.write());
        assert!(Store::read(&record, 3, &bytes).is_err());
    });
    assert_eq!(left(&secrets), 0, "store and key");
    // A zero pair key in the set: the test on pair keys refuses, and the entry is dropped with its secrets.
    stores[2].body().pairs[3] = [0; 32];
    stores[2].retag();
    watched(|| assert!(stores[2].drawn().expect("a table").key(row, &set).is_err()));
    assert_eq!(left(&secrets), 0, "refused key");
    // Control: the watch sees each secret.
    watched(|| drop(std::hint::black_box(secrets.clone())));
    assert_eq!(left(&secrets), secrets.len());
}
