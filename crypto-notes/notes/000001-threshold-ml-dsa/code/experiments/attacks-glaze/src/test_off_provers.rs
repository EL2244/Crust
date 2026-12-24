//! Provers that cheat the argument of glaze-proof, built from its public parts.
use crate::test_off::{Claim, Edits, argue};
use glaze::session::Group;
use glaze_proof::hash::{Digest, Hasher, Transcript, absorb_elements, sample_fps, sample_index, sample_rows};
use glaze_proof::lppc::{self, System};
use glaze_proof::pack::{Reader, Writer};
use glaze_proof::pcs::{self, Batch, invert};
use glaze_proof::poly::eval;
use glaze_proof::proof::Setup;
use glaze_proof::relation::{DIGITS, FB, Layout, half, key_rows, system, witness};
use glaze_proof::{Fp, Params, Pre, Statement};

type Rows = Vec<Vec<Fp>>;

/// The transcript of a proof up to the degree test, before the later entries.
fn opening(p: &Params, st: &Statement, root: &Digest, test: &[Fp]) -> Transcript {
    let mut t = Transcript::new(b"glaze-proof/transcript");
    t.absorb_number(b"lambda", p.lambda as u64);
    t.absorb(b"party", st.party);
    t.absorb(b"content", st.content);
    t.absorb_number(b"attempt", st.attempt);
    t.absorb(b"challenge", &st.challenge.map(|x| x as u8));
    t.absorb(b"rotation", &st.rotation.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>());
    t.absorb(b"shifts", &st.shifts);
    t.absorb(b"shells", &st.low.iter().chain(st.high).flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>());
    t.absorb_fps(b"link challenge", &st.link_challenge);
    t.absorb_fps(b"sent", &[st.sent]);
    t.absorb_fps(b"links", &st.links);
    t.absorb_number(b"b", st.b_scaled);
    t.absorb_fps(b"half b2", &[st.half_b2]);
    t.absorb_number(b"multiplier", st.multiplier);
    t.absorb(b"block context", st.block_context);
    t.absorb(b"block", &st.block[..p.hash_bytes]);
    t.absorb_fps(b"opened", st.opened);
    t.absorb(b"root", &root[..p.hash_bytes]);
    t.absorb_fps(b"test", test);
    t
}

/// For each combination, the combined error of the constraints on sums.
fn errors(sys: &System, w: &Rows, gamma: &Rows) -> Vec<Fp> {
    let each: Vec<Fp> = (sys.global.iter())
        .map(|g| {
            let lin = g.lin.iter().fold(-g.target, |acc, &(r, k, x)| acc + x * w[r][k]);
            g.quad.iter().fold(lin, |acc, &(a, b, k, x)| acc + x * w[a][k] * w[b][k])
        })
        .collect();
    let from = sys.parallel.len();
    gamma.iter().map(|g| g[from..].iter().zip(&each).fold(Fp::ZERO, |acc, (&x, &y)| acc + x * y)).collect()
}

/// A proof of any listed score. It draws the combinations from the transcript with no later entry, and moves five
/// entries of f so that all errors cancel under them.
pub fn false_f(g: &Group, st: &Statement, claim: &Claim, seed: &[u8; 32]) -> Vec<u8> {
    let su = Setup::new(g.proof());
    let (l, p) = (&su.layout, &su.p);
    let any = argue(g, st, claim, seed, Vec::new());
    let mut r = Reader::new(&any);
    let (root, test, sys) = (r.digest(p.hash_bytes), r.fps(su.shape.test_len()), system(l, st));
    let gamma =
        sample_rows(&mut opening(p, st, &root, &test).stream(b"combination"), p.rho, sys.challenges());
    let w =
        witness(l, &Statement { sent: claim.from.2, ..*st }, &claim.from.0, claim.from.1).expect("a witness");
    let before = errors(&sys, &w, &gamma);
    let mut m = vec![vec![Fp::ZERO; p.rho]; p.rho];
    for i in 0..p.rho {
        let (mut moved, (row, col)) = (w.to_vec(), l.at(FB, i));
        moved[row][col] += Fp::ONE;
        for (k, e) in errors(&sys, &moved, &gamma).into_iter().enumerate() {
            m[k][i] = before[k] - e;
        }
    }
    let step = |row: &Vec<Fp>| row.iter().zip(&before).fold(Fp::ZERO, |acc, (&x, &y)| acc + x * y);
    let edits = (invert(&m).expect("a regular system").iter().map(step).enumerate())
        .map(|(i, x)| (l.at(FB, i), w[l.at(FB, i).0][l.at(FB, i).1] + x))
        .collect();
    argue(g, st, claim, seed, edits)
}

/// Writes x in m balanced digits from a place on. The top digit takes what the others cannot hold.
pub fn digits(l: &Layout, from: usize, m: usize, x: i64) -> Edits {
    let y = x + half(m - 1);
    let digit = |k: usize| {
        if k + 1 < m {
            y.div_euclid(9i64.pow(k as u32)).rem_euclid(9) - 4
        } else {
            y.div_euclid(9i64.pow(k as u32))
        }
    };
    (0..m).map(|k| (l.at(DIGITS, from + k), Fp::from_i64(digit(k)))).collect()
}

/// A block on two masks. Its tree holds the first at even positions and the second at odd ones. The first mask is zero
/// on the leaf, and the second makes a leaf with the direction a read as one with -a.
pub struct Split {
    su: Setup,
    context: Vec<u8>,
    values: [Rows; 2],
    polys: [Rows; 2],
    batches: [Batch; 2],
    /// The commitment that goes under the pool's root.
    pub digest: Digest,
}

/// The same values with the opposite direction.
pub fn flipped(pre: &Pre) -> Pre {
    let mut other = pre.clone();
    other.a = pre.a.map(|x| -x);
    other
}

impl Split {
    /// The block for a direction and a kappa.
    pub fn new(p: &Params, context: &[u8], pre: &Pre) -> Split {
        let su = Setup::new(p);
        let (l, fr, hashers) = (&su.layout, &su.frame, su.hashers(context));
        let entries = [pre.entries().expect("digits"), flipped(pre).entries().expect("digits")];
        let values = [0, 1].map(|h| {
            let mut rows = vec![vec![Fp::ZERO; p.s]; l.rows];
            rows[l.key_rows()].clone_from_slice(&key_rows(l, &pre.kappa).expect("kappa"));
            for (i, (r, c)) in l.leaf_places().into_iter().enumerate() {
                rows[r][c] = entries[h][i] - entries[0][i];
            }
            rows
        });
        let mut coins = Transcript::new(b"play/coins").stream(context);
        let polys = [0, 1].map(|h| {
            let mut polys: Rows =
                values[h].iter().map(|v| fr.row_poly(v, &sample_fps(&mut coins, p.lp))).collect();
            polys.extend((0..p.rho).map(|_| sample_fps(&mut coins, fr.d1 + 1)));
            for _ in 0..p.rho {
                let mut m = sample_fps(&mut coins, fr.dgl + 1);
                let sum = fr.omega.points.iter().fold(Fp::ZERO, |acc, &x| acc + eval(&m, x));
                m[0] -= sum * Fp::new(p.s as u64).inverse();
                polys.push(m);
            }
            polys
        });
        let [mut tree, mut second] = [0, 1].map(|h| pcs::commit(&su.shape, &polys[h], &mut coins, &hashers));
        tree.splice_odd(&su.shape, &second, &hashers);
        let mut t = Transcript::new(b"glaze-proof/block");
        t.absorb(b"context", context);
        t.absorb(b"root", &tree.root[..p.hash_bytes]);
        let gamma = pcs::test_challenge(&su.shape, &mut t.stream(b"degree test"));
        tree.set_test(&su.shape, &gamma);
        second.set_test(&su.shape, &gamma);
        let h = Hasher::new(b"glaze-proof/block-commitment", p.hash_bytes);
        let mut x = h.start();
        x.absorb_string(context);
        x.absorb(&tree.root[..p.hash_bytes]);
        absorb_elements(&mut x, &tree.test);
        Split { digest: h.end(x), su, context: context.to_vec(), values, polys, batches: [tree, second] }
    }

    /// A proof on one mask, for the values that the leaf has under it, with the count of nonces that it tried until
    /// the work was done and all positions lay in the half of this mask.
    pub fn prove(&self, st: &Statement, h: usize, pre: &Pre, radius: u32) -> (Vec<u8>, u64) {
        let (l, fr, sh, p) = (&self.su.layout, &self.su.frame, &self.su.shape, &self.su.p);
        let (tree, own, w) =
            (&self.batches[0], &self.batches[h], witness(l, st, pre, radius).expect("a witness"));
        let post: Vec<Fp> = l.post_places().into_iter().map(|(r, c)| w[r][c]).collect();
        let row = |r: usize| {
            let added: Vec<Fp> = (0..p.s).map(|k| w[r][k] - self.values[h][r][k]).collect();
            self.polys[h][r].iter().zip(fr.row_poly_public(&added)).map(|(&a, b)| a + b).collect()
        };
        let (rows, sys): (Rows, _) = ((0..l.rows).map(row).collect(), system(l, st));
        let mut t = opening(p, st, &tree.root, &own.test);
        t.absorb_fps(b"post", &post);
        let gamma = sample_rows(&mut t.stream(b"combination"), p.rho, sys.challenges());
        let (m1, m2) = self.polys[h][l.rows..].split_at(p.rho);
        let (q1, q2) = lppc::prove(&sys, fr, &rows, m1, m2, &gamma);
        q1.iter().chain(&q2).for_each(|q| t.absorb_fps(b"q", q));
        let points = sample_fps(&mut t.stream(b"points"), p.lp);
        let (v, vbar) = own.evals(sh, &points);
        t.absorb_fps(b"evaluations", &v);
        t.absorb_fps(b"masked evaluations", &vbar);
        let fits = |nonce: u64| {
            let mut t = t.clone();
            t.absorb_number(b"nonce", nonce);
            let mut b = [0u8; 8];
            t.stream(b"grind").squeeze(&mut b);
            if u64::from_le_bytes(b) % (1 << p.grind) != 0 {
                return None;
            }
            let (mut s, mut drawn) = (t.stream(b"positions"), std::collections::BTreeSet::new());
            while drawn.len() < p.queries {
                drawn.insert(sample_index(&mut s, 1 << p.log_n));
            }
            drawn.iter().all(|x| x % 2 == h).then(|| (nonce, drawn.into_iter().collect::<Vec<usize>>()))
        };
        let (nonce, positions) = (0..).find_map(fits).expect("a nonce");
        let (cols, salts, nodes) = tree.open(sh, &positions, &self.su.hashers(&self.context));
        let mut out = Writer::new();
        out.bytes(&tree.root[..p.hash_bytes]);
        [&own.test, &post]
            .into_iter()
            .chain(&q1)
            .chain(&q2)
            .chain([&v, &vbar])
            .for_each(|part| out.fps(part));
        out.bits(nonce, 64);
        out.fps(&cols);
        out.bytes(&salts);
        out.bits(nodes.len() as u64, 16);
        nodes.iter().for_each(|n| out.bytes(&n[..p.hash_bytes]));
        (out.finish(), nonce + 1)
    }
}
