//! Steps that bind a prover and repeat no other step: a challenge for each constraint and repetition, all that a leaf
//! of the block's tree hashes, whole digests, the count of nodes, the bits of work, and the secret coins of a block.
#[allow(dead_code)]
mod common;
use common::{Rng, World};
use glaze_proof::hash::{Hasher, Transcript, Tree, root_from, sample_fps, sample_index};
use glaze_proof::lppc::{self, AtPoint, Frame, Parallel, System};
use glaze_proof::pack::{Reader, Writer};
use glaze_proof::pcs::{self, Batch, View, invert};
use glaze_proof::poly::eval;
use glaze_proof::proof::{Cheat, Setup, Tamper, any, block_commit_hooked, prove_cheating};
use glaze_proof::relation::{DIGITS, KD, LEAF, NK, NORM, SLACK, SLACK_TOP, kappa_c, witness};
use glaze_proof::{Fp, Params, Refusal, Statement, leaf_digest, prove, verify};

#[test]
fn two_digits_out_of_range_do_not_cancel() {
    // The slack's top digit is 1000, and a free place of the key's digits in its column holds -1000. The digit's
    // polynomial is odd, so one challenge for both rows would pass them.
    let p = Params::level192();
    let mut world = World::new(p, 3);
    let l = Setup::new(&p).layout;
    let (r, c) = l.at(DIGITS, l.plan().slack + 10);
    let top = witness(&l, &world.statement(), &world.pre, world.radius).unwrap()[r][c].centered();
    let key: Tamper = |l, w| {
        let (_, c) = l.at(DIGITS, l.plan().slack + 10);
        w[l.first[KD] + l.count[KD] - 1][c] = Fp::from_i64(-1000);
    };
    let slack: Tamper = |l, w| {
        let (r, c) = l.at(DIGITS, l.plan().slack + 10);
        w[r][c] = Fp::from_i64(1000);
    };
    let idle: Tamper = |_, _| {};
    let honest = world.sent;
    for (key, slack, moved, verdict) in
        [(key, slack, (1000 - top) * SLACK_TOP, Err(Refusal::Relation)), (idle, idle, 0, Ok(()))]
    {
        world.block =
            block_commit_hooked(&p, &world.context, &world.block_seed, &world.pre.kappa, key).unwrap();
        let st = Statement { sent: honest + Fp::from_i64(moved), ..world.statement() };
        let cheat =
            Cheat { witness: Some(slack), key: Some(key), sent_for_witness: Some(honest), second_mask: None };
        let proof = prove_cheating(&p, &st, &world.pre, world.radius, &world.block_seed, &world.seed, &cheat)
            .unwrap();
        assert_eq!(verify(&p, &st, &proof), verdict, "a score moved by {moved}");
    }
}

#[test]
fn each_repetition_has_its_own_combination() {
    // Two rows hold the same false digit, which the weights (x, -x) cancel.
    let (fr, one) = (Frame::new(16, 6), Fp::ONE);
    let sys = System::new(16, 2, vec![Parallel::Digit(0), Parallel::Digit(1)], Vec::new());
    let mut s = Transcript::new(b"glaze-proof/test-coins").stream(b"coins");
    let mut row = vec![Fp::ZERO; 16];
    row[3] = Fp::new(1000);
    let polys = [0, 1].map(|_| fr.row_poly(&row, &sample_fps(&mut s, 6)));
    let none = [Vec::new(), Vec::new()];
    let holds = |s: &mut _, gamma: [Vec<Fp>; 2]| {
        let (q1, q2) = lppc::prove(&sys, &fr, &polys, &none, &none, &gamma);
        let at = |e: Fp| {
            let rows = polys.iter().map(|c| eval(c, e)).collect();
            AtPoint { e, rows, m1: vec![Fp::ZERO; 2], m2: vec![Fp::ZERO; 2] }
        };
        let at: Vec<AtPoint> = sample_fps(s, 6).into_iter().map(at).collect();
        lppc::check(&sys, &fr, &gamma, &q1, &q2, &at)
    };
    assert!(holds(&mut s, [vec![one, -one], vec![-one, one]]), "the twin cancels in both repetitions");
    assert!(!holds(&mut s, [vec![one, -one], vec![one, one]]));
    assert!(!holds(&mut s, [vec![one, one], vec![one, -one]]));
}

/// A batch of random polynomials with an honest opening.
struct Opened {
    su: Setup,
    batch: Batch,
    gamma: Vec<Vec<Fp>>,
    points: Vec<Fp>,
    positions: Vec<usize>,
}

impl Opened {
    fn new(coins: &[u8]) -> Opened {
        let su = Setup::new(&Params::level192());
        let mut fixed = Transcript::new(b"glaze-proof/test-coins").stream(b"values");
        let polys: Vec<Vec<Fp>> = su.shape.degs.iter().map(|&d| sample_fps(&mut fixed, d + 1)).collect();
        let mut coins = Transcript::new(b"glaze-proof/test-coins").stream(coins);
        let mut batch = pcs::commit(&su.shape, &polys, &mut coins, &su.hashers(b"a block"));
        let gamma = pcs::test_challenge(&su.shape, &mut fixed);
        batch.set_test(&su.shape, &gamma);
        let points = sample_fps(&mut fixed, su.p.lp);
        let positions = (0..su.p.queries).map(|i| 7 * i + 3).collect();
        Opened { su, batch, gamma, points, positions }
    }

    /// Whether the opening passes after a change of its root, degree test, evaluations and opened entries.
    fn passes(&self, change: impl Fn(&mut [u8; 64], &mut [Fp], &mut [Fp], &mut [Fp])) -> bool {
        let (sh, h) = (&self.su.shape, self.su.hashers(b"a block"));
        let (mut root, mut test) = (self.batch.root, self.batch.test.clone());
        let (mut v, vbar) = self.batch.evals(sh, &self.points);
        let (mut cols, salts, nodes) = self.batch.open(sh, &self.positions, &h);
        change(&mut root, &mut test, &mut v, &mut cols);
        let view =
            View { root: &root, test: &test, v: &v, vbar: &vbar, cols: &cols, salts: &salts, nodes: &nodes };
        pcs::check(sh, &view, &self.gamma, &self.points, &self.positions, &h).is_some()
    }
}

#[test]
fn one_root_opens_to_one_value() {
    let o = Opened::new(b"coins");
    let (sh, p) = (&o.su.shape, &o.su.p);
    assert!(o.passes(|_, _, _, _| {}));
    // A change d of the rows in column 12: one on the first row of layer 1, and 20 rows of the last layer cancel it
    // under the challenge, so the degree test and its masks stay.
    let layer = p.mu + p.lp;
    let (first, last, column) = (layer, 3 * layer, 12);
    let m: Vec<Vec<Fp>> = o.gamma.iter().map(|g| g[last..last + p.eta].to_vec()).collect();
    let inverse = invert(&m).unwrap();
    let mut d = vec![Fp::ZERO; sh.nr];
    d[first] = Fp::ONE;
    for j in 0..p.eta {
        d[last + j] = (0..p.eta).fold(Fp::ZERO, |a, k| a - inverse[j][k] * o.gamma[k][first]);
    }
    assert!(o.gamma.iter().all(|g| g.iter().zip(&d).fold(Fp::ZERO, |a, (&x, &y)| a + x * y) == Fp::ZERO));
    let second = |_: &mut [u8; 64], _: &mut [Fp], v: &mut [Fp], cols: &mut [Fp]| {
        for k in 0..sh.beta {
            for (n, &x) in o.positions.iter().enumerate() {
                let w = sh.lvcs.weights(sh.point(x))[column];
                (0..p.mu).for_each(|r| cols[(n * sh.beta + k) * p.mu + r] += d[k * layer + r] * w);
            }
            for (i, e) in o.points.iter().enumerate() {
                (0..layer)
                    .for_each(|r| v[i * sh.nu + k * sh.nc + column] += d[k * layer + r] * e.pow(r as u64));
            }
        }
    };
    assert!(!o.passes(second), "the cheat passed");
}

#[test]
fn each_polynomial_of_the_test_and_each_byte_of_the_root_count() {
    let o = Opened::new(b"coins");
    let len = o.su.shape.nc + o.su.p.queries;
    for k in 0..o.su.p.eta {
        assert!(!o.passes(|_, test, _, _| test[k * len] += Fp::ONE), "polynomial {k}");
    }
    for at in 0..o.su.p.hash_bytes {
        assert!(!o.passes(|root, _, _, _| root[at] ^= 1), "byte {at}");
    }
}

#[test]
fn the_values_and_salts_of_a_block_come_from_its_coins() {
    let [a, b] = [&b"coins"[..], b"other coins"].map(Opened::new);
    let open = |o: &Opened| o.batch.open(&o.su.shape, &o.positions, &o.su.hashers(b"a block"));
    let ((cols, salts, _), (other_cols, other_salts, _)) = (open(&a), open(&b));
    assert!(cols.iter().zip(&other_cols).all(|(x, y)| x != y));
    let size = a.su.p.salt_bytes;
    assert!(salts.chunks(size).zip(other_salts.chunks(size)).all(|(x, y)| x != y));
    assert!((0..size).all(|i| salts.chunks(size).any(|salt| salt[i] != 0)), "a byte of each salt is zero");
}

#[test]
fn a_leaf_hashes_its_position_all_values_and_its_salt() {
    // An opening of zeros, against a tree whose leaves the test hashes itself.
    let su = Setup::new(&Params::level192());
    let (sh, p, h) = (&su.shape, &su.p, su.hashers(b"a block"));
    let positions: Vec<usize> = (0..p.queries).map(|i| 300 * i + 1).collect();
    let zero = |n: usize| vec![Fp::ZERO; n];
    let (gamma, salts) = (vec![zero(sh.nr); p.eta], vec![9u8; p.queries * p.salt_bytes]);
    let points = sample_fps(&mut Transcript::new(b"glaze-proof/test-coins").stream(b"points"), p.lp);
    let passes = |place: usize, values: usize| {
        let mut leaves = vec![[0u8; 64]; 1 << p.log_n];
        for &at in &positions {
            let mut x = h.leaf.start();
            x.absorb(&(at as u32).to_le_bytes()[..place]);
            x.absorb(&vec![0; 8 * values]);
            x.absorb(&salts[..p.salt_bytes]);
            leaves[at] = h.leaf.end(x);
        }
        let tree = Tree::build(leaves, &h.node);
        let (test, v, vbar) = (zero(sh.test_len()), zero(p.lp * sh.nu), zero(p.lp * sh.beta * p.queries));
        let (root, cols, nodes) = (tree.root(), zero(p.queries * sh.column_len()), tree.open(&positions));
        let view =
            View { root: &root, test: &test, v: &v, vbar: &vbar, cols: &cols, salts: &salts, nodes: &nodes };
        pcs::check(sh, &view, &gamma, &points, &positions, &h).is_some()
    };
    assert!(passes(4, sh.nr + p.eta));
    assert!(!passes(0, sh.nr + p.eta) && !passes(4, p.eta) && !passes(4, sh.nr));
}

#[test]
fn a_surplus_node_and_a_near_digest_are_refused() {
    let p = Params::level192();
    let su = Setup::new(&p);
    let w = World::new(p, 4);
    let st = w.statement();
    let proof = prove(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed).unwrap();
    let (fr, sh) = (&su.frame, &su.shape);
    let sent = sh.test_len() + su.layout.post_places().len() + p.rho * (fr.d1 + 1 + fr.dgl);
    let opened = p.lp * sh.nu + p.lp * sh.beta * p.queries + p.queries * sh.column_len();
    let head = 8 * p.hash_bytes + 44 * (sent + opened) + 64 + 8 * p.queries * p.salt_bytes;
    for (more, verdict) in [(0, Ok(())), (1, Err(Refusal::Opening))] {
        let (mut r, mut out) = (Reader::new(&proof), Writer::new());
        (0..head).for_each(|_| out.bits(r.bits(1), 1));
        let n = r.bits(16);
        out.bits(n + more, 16);
        out.bytes(&r.bytes(n as usize * p.hash_bytes));
        out.bytes(&vec![7; more as usize * p.hash_bytes]);
        assert_eq!(verify(&p, &st, &out.finish()), verdict);
    }
    for at in 0..p.hash_bytes {
        let mut block = w.block;
        block[at] ^= 1;
        assert_eq!(verify(&p, &Statement { block: &block, ..st }, &proof), Err(Refusal::Block));
    }
    // The walk to the root refuses a surplus node by itself.
    let h = su.hashers(b"a block").node;
    let tree = Tree::build((0..8).map(|i| [i; 64]).collect(), &h);
    let mut nodes = tree.open(&[5]);
    assert_eq!(root_from(&[5], &[[5; 64]], &nodes, 3, &h), Some(tree.root()));
    // Places that do not rise, at the start too, or lie outside the tree, and another count of leaves.
    let (pair, three) = (tree.open(&[4, 5]), tree.open(&[4, 5, 7]));
    assert_eq!(root_from(&[5, 4, 7], &[[4; 64], [5; 64], [7; 64]], &three, 3, &h), None);
    assert_eq!(root_from(&[13], &[[5; 64]], &nodes, 3, &h), None);
    assert_eq!(root_from(&[4, 5], &[[4; 64], [5; 64], [6; 64]], &pair, 3, &h), None);
    nodes.push([7; 64]);
    assert_eq!(root_from(&[5], &[[5; 64]], &nodes, 3, &h), None);
}

#[test]
fn a_node_and_the_digest_of_a_leaf_read_each_byte() {
    for p in [Params::level192(), Params::level228()] {
        let (h, child) = (Hasher::new(b"glaze-proof/test", p.hash_bytes), [7u8; 64]);
        let mut seen = vec![h.node(&child, &child)];
        for at in 0..p.hash_bytes {
            let mut other = child;
            other[at] ^= 1;
            seen.extend([h.node(&other, &child), h.node(&child, &other)]);
        }
        let (values, salt) = (vec![Fp::ONE; LEAF], vec![9u8; p.salt_bytes]);
        seen.push(leaf_digest(&p, b"a block", 5, &values, &salt));
        for at in 0..p.salt_bytes {
            let mut other = salt.clone();
            other[at] ^= 1;
            seen.push(leaf_digest(&p, b"a block", 5, &values, &other));
        }
        for at in 0..LEAF {
            let mut other = values.clone();
            other[at] += Fp::new(1 << (at % 43));
            seen.push(leaf_digest(&p, b"a block", 5, &other, &salt));
        }
        let all = seen.len();
        seen.sort_unstable();
        seen.dedup();
        assert_eq!(seen.len(), all, "no two digests are equal");
    }
}

#[test]
fn the_top_bit_of_work_and_all_bits_of_a_position_count() {
    // Work of 11 bits meets 12 in half of all cases.
    let p = Params::level192();
    let (less, w) = (Params { grind: p.grind - 1, ..p }, World::new(p, 5));
    let short = |i: u8| {
        let proof = any::prove(&less, &w.statement(), &w.pre, w.radius, &w.block_seed, &[i; 32]).unwrap();
        verify(&p, &w.statement(), &proof) == Err(Refusal::Grind)
    };
    assert!((0..8).any(short));
    let t = Transcript::new(b"glaze-proof/test");
    assert_ne!(sample_fps(&mut t.stream(b"grind"), 2), sample_fps(&mut t.stream(b"positions"), 2));
    let mut s = t.stream(b"positions");
    assert_eq!((0..64).fold(0, |bits, _| bits | sample_index(&mut s, 1 << p.log_n)), (1 << p.log_n) - 1);
}

#[test]
fn the_product_and_the_bounds_are_those_of_the_relation() {
    let w = World::new(Params::level192(), 6);
    let mut r = Rng(6);
    let half: Vec<i64> = (0..NK).map(|_| r.range(-364, 364)).collect();
    // kappa is self-adjoint, and X^256 = -1.
    let kappa = |m: usize| match m {
        0..128 => half[m],
        128 => 0,
        _ => -half[256 - m],
    };
    let mut product = [0i64; 256];
    for i in 0..256 {
        for m in 0..256 {
            product[(i + m) % 256] += w.challenge[i] as i64 * kappa(m) * if i + m < 256 { 1 } else { -1 };
        }
    }
    for (t, row) in kappa_c(&w.challenge).iter().enumerate() {
        assert_eq!(row.iter().zip(&half).map(|(x, y)| x * y).sum::<i64>(), product[t], "coefficient {t}");
    }
    assert_eq!((NORM, SLACK), (4096 + 5, 2_141_450_960));
}
