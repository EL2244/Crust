//! For each check of the verifier, a proof that fails that check and passes the others. The challenges are wired in, so
//! a message can be changed after the fact. Needs the feature feed.
use prover::{cx::Cx, feed, field::*, hash::*, prove, shape::*, verify::*, wide};
use std::ops::Range;

#[path = "common/sample.rs"]
mod narrow_sample;
#[path = "common/wide_sample.rs"]
mod wide_sample;

const KEY: Dg = [7, 8, 9, 10];
type Faults = Vec<(&'static str, usize)>;

/// Fixed challenges with 24 low zero bits. After the given step, the state is ANDed with keep and its first word ORed with set.
fn wire(step: usize, keep: u64, set: u64) {
    let f = move |_, s: usize, block| {
        let mut w: [u64; 8] = prg(&[s as u64, block, 0, 0], 0, 8).try_into().unwrap();
        if block == 0 {
            w[0] &= !0 << 24;
            if s == step {
                w[..4].iter_mut().for_each(|x| *x &= keep);
                w[0] |= set;
            }
        }
        Some(w)
    };
    feed::set(Some(Box::new(f)), false);
}
fn proof(sh: &Shape) -> ([u64; 8], Vec<u64>) {
    if sh.wide() {
        let (c, t) = wide_sample::sample(sh, 3, 100);
        return (t.statement(sh), wide::Prover::new(&c).prove(&mut wide::Memory::new(sh), &KEY, &t, 0).unwrap());
    }
    let (c, t) = narrow_sample::sample(sh);
    let coins = sh.zk.then(|| prove::Coins::from_key(sh, &[3; 8]));
    (t.statement(sh), prove::prove(&prove::Prover::new(c), &KEY, t, coins, 0).unwrap())
}
fn run(sh: &Shape, key: &Dg, x: &[u64; 8], p: &[u64]) -> (Faults, Claims) {
    let mut c = Cx::native();
    let (k, x) = (c.cd(key), x.map(|w| c.ck(w)));
    let claims = verify(&mut c, sh, &k, &x, p, &mut Given(F::ZERO, F::ZERO));
    assert_eq!(c.ok, c.faults.is_empty());
    (c.faults, claims)
}
/// The proof with its last message moved, so that the last equation holds whatever came before.
fn mended(sh: &Shape, x: &[u64; 8], p: &[u64]) -> Vec<u64> {
    let (mut q, gap) = (p.to_vec(), run(sh, &KEY, x, p).1.gap);
    (0..3).for_each(|i| q[p.len() - 6 + i] ^= gap.0[i]);
    q
}
/// Where the openings of each level lie in a proof of n words, and where h starts.
fn places(sh: &Shape, n: usize) -> (Vec<Range<usize>>, usize) {
    let last = sh.last();
    let mut end = n - 6 * sh.pin.map_or(sh.m(last), |p| lg(sh.width(last)) + sh.mp() - p.mm);
    let (mut o, mut h) = (vec![], 0);
    for l in (0..=last).rev() {
        let (once, each) = sh.lv[l].digests();
        let start = end - 4 * once - sh.lv[l].t * (sh.leaf(l) + 4 * each);
        o.insert(0, start..end);
        end = match (l == last, sh.pin) {
            (true, Some(p)) => {
                h = start - (sh.k2() + 1) - 3 * (sh.nfin >> p.mm);
                h - 6 * p.mm
            }
            (true, None) => start - (3 * sh.nfin + 1),
            _ => start - 4 - sh.pinned(l + 1).map_or(4, |_| sh.k1() + 1),
        } - (6 + (sh.gf > 0) as usize) * sh.lv[l].k;
    }
    (o, h)
}
fn for_each_shape(test: fn(&Shape)) {
    let [[a, b, c, d], [_, e, ..], [f, .., g]] = [Variant::Seeded, Variant::Johnson, Variant::CubeRoot].map(Shape::variant);
    let groups = Shape::parse("9,51,1,1,8,1,32,6,6,20,2,5,3,32,2/5,60,2~40,16!2,1^256", 1, false).0;
    let tree = Shape::parse("9,50,1,0,0,1,60,6,6,20,9,4,4,40,9~40,10^256", 1, false).0;
    let all = [a, b, c, d, e, f, g, groups, tree];
    std::thread::scope(|s| all.iter().for_each(|sh| drop(s.spawn(move || test(sh)))));
}

#[test]
fn each_check_refuses_alone() {
    for_each_shape(|sh| {
        wire(0, !0, 0);
        let (x, p) = proof(sh);
        let p = mended(sh, &x, &p);
        let (n, end) = (p.len(), if sh.pin.is_some() { "P3" } else { "P" });
        let faults = |p: &[u64]| run(sh, &KEY, &x, &mended(sh, &x, p)).0;
        let flip = |i: usize| {
            let mut q = p.clone();
            q[i] ^= 1;
            q
        };
        let (none, claims) = run(sh, &KEY, &x, &p);
        assert_eq!(none, []);
        assert_eq!(run(sh, &KEY, &x, &flip(n - 6)).0, [(end, 1)]);
        assert_eq!(run(sh, &KEY, &x, &[&p[..], &[0]].concat()).0, [("length", 1)]);
        assert_eq!(run(sh, &KEY, &x, &p[..n - 1]).0[0], ("length", 1));
        let (openings, h) = places(sh, n);
        for (l, o) in openings.iter().enumerate() {
            // a word of a column, the sibling of a leaf, and the last sibling; groups compare a digest in two constraints
            let (tops, checks) = (4 * sh.lv[l].digests().0, if let Draw::Groups(_) = sh.lv[l].draw { 2 } else { 4 });
            for i in [o.start + tops, o.start + tops + sh.leaf(l), o.end - 1] {
                assert_eq!(faults(&flip(i)), [("root", checks)], "level {l}");
            }
            assert!((o.start..o.start + tops).step_by(4).all(|i| matches!(faults(&flip(i))[..], [("root", 4..)])));
        }
        if sh.pin.is_some() {
            assert_eq!(faults(&flip(h)), [("P1", 1)]);
        }
        if sh.wide() {
            assert_eq!(faults(&flip(4 + 6 * (sh.nb + 5) + 21 + 3 * 765 + 9 * (sh.nb + 3))), [("W5", 1)]);
        }
        // outside the openings, only the nonces are read by no check
        let folds: usize = sh.lv.iter().map(|l| l.k).sum();
        let ground = sh.lv.len() + folds * (sh.gf > 0) as usize;
        let free = |i: &usize| !openings.iter().any(|o| o.contains(i)) && run(sh, &KEY, &x, &flip(*i)).0.is_empty();
        assert_eq!((0..n).filter(free).count(), ground);
        // the number of steps at which a changed state gives a fault
        let count = |keep, set, fault| {
            let hit = |s: &usize| {
                wire(*s, keep, set);
                faults(&p).contains(&fault)
            };
            (1..=claims.steps).filter(hit).count()
        };
        for bit in [0, sh.lv.iter().map(|l| l.g).chain((sh.gf > 0).then_some(sh.gf)).min().unwrap() - 1] {
            assert_eq!(count(!0, 1 << bit, ("grinding", 1)), ground);
        }
        assert_eq!(count(0, 0, (if sh.wide() { "W3" } else { "N1" }, 1)), 1);
        // every sum round after the front rejects 0; some of those in P3 do so twice
        let rounds = sh.pin.map_or(sh.m(0), |_| folds - sh.k0() + lg(sh.width(sh.last())) + sh.mp());
        assert_eq!(count(0, 0, (end, 1)) + count(0, 0, (end, 2)), rounds);
        // the rounds of P1 reject 1, and zeta needs a third word; each also upsets the equation of P1
        assert_eq!(count(0, 1, ("P1", 2)), sh.pin.map_or(0, |p| p.mm + 1));
    });
}

/// With real hashes: the last state depends on the key, the statement and every word that is not an opening.
#[test]
fn messages_are_hashed() {
    for_each_shape(|sh| {
        let (x, p) = proof(sh);
        let state = |key: &Dg, x: &[u64; 8], p: &[u64]| run(sh, key, x, p).1.state.map(|k| k.v());
        let (s, openings) = (state(&KEY, &x, &p), places(sh, p.len()).0);
        for i in 0..12 {
            let (mut k, mut y) = (KEY, x);
            *k.iter_mut().chain(&mut y).nth(i).unwrap() ^= 1;
            assert!(state(&k, &y, &p) != s);
        }
        for i in (0..p.len()).filter(|i| !openings.iter().any(|o| o.contains(i))) {
            let mut q = p.clone();
            q[i] ^= 1;
            assert!(state(&KEY, &x, &q) != s, "word {i}");
        }
    });
}
