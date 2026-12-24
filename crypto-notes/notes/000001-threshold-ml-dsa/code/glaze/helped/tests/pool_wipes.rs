//! No heap block that is freed in a pool, in a block that signs, is refused or is closed, in Approve or when keys are
//! dropped holds a secret of the kinds below. The search takes 16 bytes of each. `stack.rs` reads the stack.
#[allow(dead_code)]
mod common;
use common::rig::{ACTIVE, CTX, MSG, SIGNERS, World, teams};
use glaze::draw::Draw;
use glaze_helped::nonce::{self, Samplers};
use pingo::field::Fe;
use pingo::hash::number;
use pingo::names::{self, KAPPA_SIZES, SD};
use pingo::params::{FOLD, LEAF, SIZES, at};
use pingo::stream::Four;
use pingo::{latent, score, shape, steer, wire};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};

const KINDS: [&str; 20] = [
    "pair key",
    "set seed",
    "share",
    "rest",
    "kappa",
    "seed of a block",
    "direction or latent",
    "a",
    "salt",
    "sd",
    "nonce",
    "image",
    "scores",
    "sums of bits",
    "mask",
    "point",
    "entry",
    "first draw of a nonce",
    "point of a sum of bits",
    "masked leaf of another attempt",
];
static SOUGHT: OnceLock<Vec<(usize, [u8; 16])>> = OnceLock::new();
static WATCH: AtomicBool = AtomicBool::new(false);
static FOUND: AtomicU64 = AtomicU64::new(0);
/// The live blocks that have the size of a signer's points of the masks of one leaf.
static LIVE: AtomicU64 = AtomicU64::new(0);

/// An allocator that searches each block before it frees it. A block that grows always moves.
struct Search;

#[allow(unsafe_code)]
// SAFETY: calls pass their layout to System, and blocks are zeroed when they are made.
unsafe impl GlobalAlloc for Search {
    unsafe fn alloc(&self, block: Layout) -> *mut u8 {
        LIVE.fetch_add((block.size() == LEAF * size_of::<Fe>()) as u64, SeqCst);
        unsafe { System.alloc_zeroed(block) }
    }

    unsafe fn dealloc(&self, at: *mut u8, block: Layout) {
        if let (true, Some(sought)) = (WATCH.load(SeqCst), SOUGHT.get()) {
            for w in unsafe { std::slice::from_raw_parts(at, block.size()) }
                .windows(16)
                .filter(|w| w[..8] != [0; 8])
            {
                for (kind, value) in sought.iter().filter(|x| x.1[0] == w[0]) {
                    FOUND.fetch_or(((value == w) as u64) << kind, SeqCst);
                }
            }
        }
        LIVE.fetch_sub((block.size() == LEAF * size_of::<Fe>()) as u64, SeqCst);
        unsafe { System.dealloc(at, block) }
    }
}

#[global_allocator]
static SEARCH: Search = Search;

fn found() -> Vec<&'static str> {
    let bits = FOUND.swap(0, SeqCst);
    (0..KINDS.len()).filter(|k| (bits >> k) & 1 == 1).map(|k| KINDS[k]).collect()
}

/// The first bytes of values as they lie in memory.
fn raw<T: Copy>(values: &[T]) -> [u8; 16] {
    assert!(size_of_val(values) >= 16);
    #[allow(unsafe_code)]
    // SAFETY: the values are numbers or arrays of numbers, with no padding, and take 16 bytes or more.
    unsafe {
        *values.as_ptr().cast::<[u8; 16]>()
    }
}

/// The first block of the stream of n_0, and its first values in both widths, from the draw as it stands.
fn first_draw(row: &pingo::params::Row, mut r: Draw) -> [[u8; 16]; 3] {
    let (v, mut secret, mut small) = (shape::variances(row), [0; 64], [[0; 256]; 11]);
    let law = gauss::Shape::new((v[0] as u64, 1), (v[1] as u64, 1), 5, 6);
    r.fill(&mut secret);
    let (mut four, mut blocks) = (Four::private("pingo/sample", &secret), vec![[0; 136]; law.blocks()]);
    for four_blocks in blocks.chunks_mut(4) {
        let words = four.block();
        for (l, block) in four_blocks.iter_mut().enumerate() {
            block.chunks_mut(8).zip(words).for_each(|(to, w)| to.copy_from_slice(&w[l].to_le_bytes()));
        }
    }
    let (one, two) = small.split_at_mut(5);
    assert!(law.sample(&blocks, one, two));
    [raw(&blocks[0]), raw(&small[0]), raw(&small[0].map(i64::from))]
}

/// The values of the keeper at place 0, an active helper, and of the active approver at place 5.
fn sought(w: &'static World) -> Vec<(usize, [u8; 16])> {
    let (mut run, mut out) = (w.passing(), Vec::new());
    let ([pid, _, tr], g) = (run.coordinator.names().map(|x| *x), w.keys[0].group());
    let (s, proofs, answer) = run.before_answer(0);
    let reveal = w.passing().before_reveal(0).1.swap_remove(1);
    let sds: Vec<[u8; SD]> = w.script().score[2..].chunks(SD).map(|x| x.try_into().unwrap()).collect();
    let cells = names::open(&pid, 0, &ACTIVE, &reveal[10..394], &reveal[394..], &sds).unwrap();
    let pick = |k: usize| steer::steer(&g.steering, &run.mu(CTX, MSG), &cells[6 * k..6 * k + 6], 6).unwrap();
    assert_eq!(pick(0).c_tilde[..48], answer[0][4..52]);
    for place in [0, 5] {
        let (key, other) = (&w.keys[place], 5 - place);
        let (i, turn) = (key.party(), key.turns()[0].as_ref().unwrap());
        out.extend(key.links().iter().map(|x| (0, raw(x))));
        out.extend(key.seeds().seeds.iter().map(|x| (1, raw(x))));
        out.extend([(2, raw(&turn.share[0])), (3, raw(&turn.shape.rest[0])), (4, raw(&turn.shape.kappa))]);
        let masks = |label, name: &[u8], sizes, fields| key.seeds().known(label, name, sizes, fields);
        let kappa = masks("pingo/kappa", &names::input(&pid, &[0, i]), &KAPPA_SIZES, 0);
        let point = Fe::signed(turn.shape.kappa[0] as i128 + kappa.ints[0]) - kappa.points.ints[0];
        let late = masks("pingo/late", &names::input(s.content(), &[0, i]), &SIZES[LEAF..], FOLD);
        let masked =
            wire::unpack_masked(&proofs[place][96..proofs[place].len() - 32 * FOLD], &SIZES, g.d.extra);
        let product = masked.unwrap()[at::PRODUCT] - late.ints[at::PRODUCT - LEAF];
        out.extend([
            (14, raw(&kappa.ints)),
            (14, raw(&late.ints[at::PRODUCT - LEAF..])),
            (14, raw(&late.fields)),
            (15, raw(&[point])),
        ]);
        out.extend([(15, raw(&late.points.ints)), (16, raw(&[product]))]);
        let (theirs, name) = (&w.keys[other], names::input(&pid, &[0, ACTIVE[other]]));
        let sent = theirs.turns()[0].as_ref().unwrap().shape.kappa[0] as i128
            + theirs.seeds().known("pingo/kappa", &name, &KAPPA_SIZES, 0).ints[0];
        let mask = key.seeds().points(other, "pingo/kappa", &name, &KAPPA_SIZES, 0).ints[0];
        let sums = key.seeds().bit_points(&names::input(&pid, &[0]), &[0, 1, 2, 3, 4, 5], 0);
        out.extend([(15, raw(&[Fe::signed(sent) - mask])), (18, raw(&sums[other]))]);
        for b in 0..2 {
            let draw = |e: u8, x: &[u8; 32]| {
                Draw::new("pingo/draw", &[&key.links()[i], &pid, &number(b), &number(i), &[e], x])
            };
            let seed = draw(3, &run.seeds.get("roots", i, 0)).key();
            let (mut r, mut commit) = (draw(4, &seed), draw(5, &run.seeds.get("commit", i, b as u64)));
            let (mut sd, mut scores, mut score) = ([0; SD], [0; 2], draw(7, &run.seeds.get("score", i, 0)));
            commit.fill(&mut sd);
            let early = masks("pingo/early", &names::input(&pid, &[b, i]), &SIZES[..LEAF], 0);
            out.extend([Some((5, raw(&seed))), (b == 1).then(|| (9, raw(&sd)))].into_iter().flatten());
            for k in 0..2 {
                let (fixed, salt) = (latent::fix(&mut r), r.key());
                out.extend([(6, raw(&fixed.direction)), (7, raw(&fixed.a))]);
                out.extend(((b, k) != (0, 0)).then(|| (8, raw(&salt))));
                out.extend(((b, k) != (0, 0)).then(|| (19, raw(&[fixed.a[0] as i128 + early.ints[0]]))));
                let latent = latent::draw(&mut commit, &fixed, &latent::twist(&tr, b, k, i));
                if k == 0 {
                    let mut again = draw(5, &run.seeds.get("commit", i, b as u64));
                    again.fill(&mut [0; SD]);
                    latent::draw(&mut again, &fixed, &latent::twist(&tr, b, k, i));
                    out.extend(first_draw(&g.d.row, again).map(|x| (17, x)));
                }
                let y = nonce::build(
                    &mut commit,
                    &Samplers::new(&g.d.row),
                    &g.public,
                    &turn.shape,
                    &latent.g[..256],
                );
                out.extend([
                    (6, raw(&latent.g)),
                    (10, raw(&y.y[0])),
                    (10, raw(&glaze::fips::reduce(&y.y[0]))),
                ]);
                out.extend([(11, raw(&g.public.image(&y.y)[0])), (11, raw(&y.cells[0]))]);
                scores[k] = score::rounded(&mut score, &g.d, &turn.shape.kappa, &pick(k).c, &latent).unwrap();
            }
            out.extend((b == 0).then(|| (12, raw(&scores))));
            out.push((13, raw(&key.seeds().bit_sums(&names::input(&pid, &[b]), 6, place, 1)[0])));
            out.push((14, raw(&early.ints)));
            let name = names::input(&pid, &[b, ACTIVE[other]]);
            out.push((15, raw(&key.seeds().points(other, "pingo/early", &name, &SIZES[..LEAF], 0).ints)));
        }
    }
    out
}

#[test]
fn pools_free_no_secret() {
    let w = teams();
    let (all, script) = (SOUGHT.get_or_init(|| sought(w)), w.script());
    WATCH.store(true, SeqCst);
    // The control: each kind is seen in a block that is freed as it stands.
    all.iter().for_each(|x| drop(std::hint::black_box(x.1.to_vec())));
    assert_eq!(found(), KINDS);
    let mut run = w.passing();
    (0..18).for_each(|x| run.at(x / 2).ahead(x % 2).unwrap());
    assert!(run.whole(0).signs());
    run.commits(1);
    assert!(run.at(0).help(&[1, 0]).is_err());
    (0..9).for_each(|p| run.at(p).close(1));
    drop(run);
    assert_eq!(found(), [""; 0], "a whole block, a refused one and a closed one");
    // Points computed ahead go at close, at the next request after a refusal, and with the pool.
    let mut run = w.passing();
    let (idle, before) = (run.at(6), LIVE.load(SeqCst));
    assert!(idle.ahead(0).is_ok() && idle.ahead(1).is_ok() && LIVE.load(SeqCst) == before + 12);
    idle.close(0);
    assert_eq!(LIVE.load(SeqCst), before + 6);
    assert!(idle.help(&[1, 0]).is_err() && idle.help(&[0, 0]).is_err() && LIVE.load(SeqCst) == before);
    run.at(0).ahead(1).unwrap();
    drop(run);
    for step in 1..5 {
        for place in [0, 5] {
            assert!(w.changed(place, step, &|m| m.push(0)).is_some());
            drop(w.before(place, step));
        }
    }
    assert_eq!(found(), [""; 0], "refusals and drops at each step");
    assert!(
        w.outside(3, &script.reveal[0][2..10], CTX, MSG).is_err()
            && w.outside(3, &[2, 0, 0, 0, 0, 0, 0, 0], CTX, MSG).is_ok()
    );
    [1, 21].iter().for_each(|&i| drop(w.stores[i].key(&SIGNERS, &ACTIVE).unwrap()));
    WATCH.store(false, SeqCst);
    assert_eq!(found(), [""; 0], "Approve, and keys that are loaded and dropped");
}
