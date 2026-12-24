//! The rules of the argument around the relation: the block and its degree test come before the toss, each message
//! comes before the challenges that test it, the work is done, the masks are not zero, and the parameters are the
//! proof's. A second prover, built from the crate's parts, can pick a value after its challenge.
#[allow(dead_code)]
mod common;
use common::World;
use glaze_proof::hash::{Digest, Hasher, Transcript, sample_fp, sample_fps, sample_index};
use glaze_proof::lppc::{self, AtPoint};
use glaze_proof::pack::{Reader, Writer};
use glaze_proof::params::{log2_binom, soundness};
use glaze_proof::pcs::{self, Batch, View, invert};
use glaze_proof::poly::{Interp, eval};
use glaze_proof::proof::{Setup, any};
use glaze_proof::relation::{FB, KB, LEAF, TAIL, system, witness};
use glaze_proof::{Fp, Params, Refusal, Statement, block_commit, leaf, leaf_digest, prove, verify};
use glaze_proof::{block_commit_with_cap, prove_with_cap};

type Rows = Vec<Vec<Fp>>;

/// What the second prover leaves out of its transcript, and picks once it knows the challenges that test it.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Late {
    Nothing,
    /// The block with its root and degree test, after the combinations.
    Block,
    /// The sent score and links, after the combinations.
    Sent,
    /// The opened leaf, after the combinations.
    Opened,
    /// The entries chosen after the toss, after the combinations.
    Post,
    /// The polynomials Q, after the points.
    Q,
    /// The evaluations, after the positions.
    Values,
    /// The masked evaluations, after the positions.
    Masked,
}

/// A witness with the score and links that its prover sends.
#[derive(Clone)]
struct Claim {
    w: Rows,
    sent: Fp,
    links: [Fp; 4],
}

/// A block of the second prover.
struct Block {
    values: Rows,
    polys: Rows,
    batch: Batch,
    /// The challenge that the degree test answers.
    gamma: Rows,
}

fn dot(a: &[Fp], b: &[Fp]) -> Fp {
    a.iter().zip(b).fold(Fp::ZERO, |acc, (&x, &y)| acc + x * y)
}

/// The x with m x = b.
fn solve(m: &[Vec<Fp>], b: &[Fp]) -> Vec<Fp> {
    invert(m).expect("a regular system").iter().map(|row| dot(row, b)).collect()
}

/// The honest claim, or the claim for the direction -a, which changes the sign of the score's product.
fn claim(su: &Setup, world: &World, flip: bool) -> Claim {
    let l = &su.layout;
    let (mut pre, mut st) = (world.pre.clone(), world.statement());
    let w = witness(l, &st, &pre, world.radius).unwrap().to_vec();
    if !flip {
        return Claim { w, sent: st.sent, links: st.links };
    }
    let ((r, c), (r2, _)) = (l.at(KB, 257), l.at(FB, 257));
    pre.a = pre.a.map(|x| -x);
    st.sent += Fp::new(2 * st.multiplier) * w[r][c] * w[r2][c];
    Claim { w: witness(l, &st, &pre, world.radius).unwrap().to_vec(), sent: st.sent, links: st.links }
}

fn test_challenge(su: &Setup, world: &World, root: &Digest) -> Rows {
    let mut t = Transcript::new(b"glaze-proof/block");
    t.absorb(b"context", &world.context);
    t.absorb(b"root", &root[..su.p.hash_bytes]);
    pcs::test_challenge(&su.shape, &mut t.stream(b"degree test"))
}

fn digest(su: &Setup, world: &World, root: &Digest, test: &[Fp]) -> Digest {
    let h = Hasher::new(b"glaze-proof/block-commitment", su.p.hash_bytes);
    let mut x = h.start();
    x.absorb_string(&world.context);
    x.absorb(&root[..su.p.hash_bytes]);
    for t in test {
        x.absorb(&t.to_bytes());
    }
    h.end(x)
}

/// A block whose mask makes the world's opened leaf read as the leaf of w. It hides nothing after the toss.
fn commit(su: &Setup, world: &World, w: &Rows, seed: u64) -> Block {
    commit_moved(su, world, w, seed, &vec![Fp::ZERO; su.p.rho])
}

/// The same, with the given values taken off the masks of Q2.
fn commit_moved(su: &Setup, world: &World, w: &Rows, seed: u64, off: &[Fp]) -> Block {
    let (l, fr, p) = (&su.layout, &su.frame, &su.p);
    let mut values = w.clone();
    for (i, (r, c)) in l.leaf_places().into_iter().enumerate() {
        values[r][c] -= world.opened[i];
    }
    for (r, c) in l.post_places() {
        values[r][c] = Fp::ZERO;
    }
    let mut t = Transcript::new(b"glaze-proof/test-coins");
    t.absorb_number(b"seed", seed);
    let mut coins = t.stream(b"coins");
    let mut polys: Rows = values.iter().map(|v| fr.row_poly(v, &sample_fps(&mut coins, p.lp))).collect();
    for k in 0..2 * p.rho {
        let mut m = sample_fps(&mut coins, if k < p.rho { fr.d1 + 1 } else { fr.dgl + 1 });
        if k >= p.rho {
            let sum = fr.omega.points.iter().fold(Fp::ZERO, |acc, &x| acc + eval(&m, x));
            m[0] -= sum * Fp::new(p.s as u64).inverse() + off[k - p.rho];
        }
        polys.push(m);
    }
    let mut batch = pcs::commit(&su.shape, &polys, &mut coins, &su.hashers(&world.context));
    let gamma = test_challenge(su, world, &batch.root);
    batch.set_test(&su.shape, &gamma);
    Block { values, polys, batch, gamma }
}

fn absorb_statement(t: &mut Transcript, p: &Params, st: &Statement, late: Late) {
    t.absorb_number(b"lambda", p.lambda as u64);
    t.absorb(b"party", st.party);
    t.absorb(b"content", st.content);
    t.absorb_number(b"attempt", st.attempt);
    t.absorb(b"challenge", &st.challenge.map(|x| x as u8));
    t.absorb(b"rotation", &st.rotation.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>());
    t.absorb(b"shifts", &st.shifts);
    t.absorb(b"shells", &st.low.iter().chain(st.high).flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>());
    t.absorb_fps(b"link challenge", &st.link_challenge);
    if late != Late::Sent {
        t.absorb_fps(b"sent", &[st.sent]);
        t.absorb_fps(b"links", &st.links);
    }
    t.absorb_number(b"b", st.b_scaled);
    t.absorb_fps(b"half b2", &[st.half_b2]);
    t.absorb_number(b"multiplier", st.multiplier);
    t.absorb(b"block context", st.block_context);
    if late != Late::Block {
        t.absorb(b"block", &st.block[..p.hash_bytes]);
    }
    if late != Late::Opened {
        t.absorb_fps(b"opened", st.opened);
    }
}

/// The transcript up to the combinations, and the combinations.
fn combine(
    su: &Setup,
    st: &Statement,
    root: &Digest,
    test: &[Fp],
    post: &[Fp],
    late: Late,
) -> (Transcript, Rows) {
    let mut t = Transcript::new(b"glaze-proof/transcript");
    absorb_statement(&mut t, &su.p, st, late);
    if late != Late::Block {
        t.absorb(b"root", &root[..su.p.hash_bytes]);
        t.absorb_fps(b"test", test);
    }
    if late != Late::Post {
        t.absorb_fps(b"post", post);
    }
    let (mut s, count) = (t.stream(b"combination"), system(&su.layout, st).challenges());
    let gamma = (0..su.p.rho).map(|_| sample_fps(&mut s, count)).collect();
    (t, gamma)
}

/// For each repetition, the combined error of the global constraints.
fn errors(su: &Setup, world: &World, c: &Claim, gamma: &Rows) -> Vec<Fp> {
    let sys = system(&su.layout, &Statement { sent: c.sent, links: c.links, ..world.statement() });
    let each: Vec<Fp> = (sys.global.iter())
        .map(|g| {
            let lin = g.lin.iter().fold(-g.target, |acc, &(r, k, x)| acc + x * c.w[r][k]);
            g.quad.iter().fold(lin, |acc, &(a, b, k, x)| acc + x * c.w[a][k] * c.w[b][k])
        })
        .collect();
    gamma.iter().map(|g| dot(&g[sys.parallel.len()..], &each)).collect()
}

/// Adds x to the i-th of five values that come late: the score and links, both indices and three masks of the link,
/// or five entries of f.
fn nudge(su: &Setup, c: &mut Claim, late: Late, i: usize, x: Fp) {
    let (r, k) =
        if late == Late::Post { su.layout.at(FB, i) } else { su.layout.at(TAIL, [0, 1, 3, 4, 5][i]) };
    match (late, i) {
        (Late::Sent, 4) => c.sent += x,
        (Late::Sent, _) => c.links[i] += x,
        _ => c.w[r][k] += x,
    }
}

/// Proves a claim against a block digest with the rows and the degree test of one block, and with the tree of that
/// block or of another (then every position must be odd). Gives the verifier's verdict, and whether all checks pass
/// at the challenges that this prover drew.
fn run(
    su: &Setup,
    world: &World,
    claim: &Claim,
    block: &Digest,
    own: &Block,
    spliced: Option<&Batch>,
    late: Late,
) -> (Result<(), Refusal>, bool) {
    let (l, fr, sh, p) = (&su.layout, &su.frame, &su.shape, &su.p);
    let (tree, test, hashers) = (spliced.unwrap_or(&own.batch), &own.batch.test, su.hashers(&world.context));
    let public = |c: &Claim, places: Vec<(usize, usize)>| -> Vec<Fp> {
        places.into_iter().map(|(r, k)| c.w[r][k] - own.values[r][k]).collect()
    };
    let mut c = claim.clone();
    let opened = public(&c, l.leaf_places());
    let st = Statement { sent: c.sent, links: c.links, block, opened: &opened, ..world.statement() };
    let (mut t, gamma) = combine(su, &st, &tree.root, test, &public(&c, l.post_places()), late);
    if let Late::Sent | Late::Opened | Late::Post = late {
        // Five values, on which the five errors depend linearly, cancel them.
        let before = errors(su, world, &c, &gamma);
        let mut m = vec![vec![Fp::ZERO; p.rho]; p.rho];
        for i in 0..p.rho {
            let mut moved = c.clone();
            nudge(su, &mut moved, late, i, Fp::ONE);
            for (k, e) in errors(su, world, &moved, &gamma).into_iter().enumerate() {
                m[k][i] = before[k] - e;
            }
        }
        for (i, x) in solve(&m, &before).into_iter().enumerate() {
            nudge(su, &mut c, late, i, x);
        }
    }
    let (opened, post) = (public(&c, l.leaf_places()), public(&c, l.post_places()));
    let st = Statement { sent: c.sent, links: c.links, opened: &opened, ..st };
    let sys = system(l, &st);
    assert_eq!(sys.holds(&c.w).is_ok(), late == Late::Nothing, "{late:?}: only a twin's witness holds");
    let added: Rows = (0..l.rows)
        .map(|r| fr.row_poly_public(&(0..p.s).map(|k| c.w[r][k] - own.values[r][k]).collect::<Vec<Fp>>()))
        .collect();
    let polys: Rows =
        (0..l.rows).map(|r| own.polys[r].iter().zip(&added[r]).map(|(&a, &b)| a + b).collect()).collect();
    let (m1, m2) = own.polys[l.rows..].split_at(p.rho);
    let (q1, mut q2) = lppc::prove(&sys, fr, &polys, m1, m2, &gamma);
    if late != Late::Q {
        q1.iter().chain(&q2).for_each(|q| t.absorb_fps(b"q", q));
    }
    let mut s = t.stream(b"points");
    let points: Vec<Fp> = (0..p.lp).map(|_| sample_fp(&mut s)).collect();
    // The second identity of repetition k misses by gap[k] at every point.
    let s_inv = Fp::new(p.s as u64).inverse();
    let gap: Vec<Fp> = errors(su, world, &c, &gamma).into_iter().map(|e| e * s_inv).collect();
    if late == Late::Q {
        let mean = |j: u64| fr.omega.points.iter().fold(Fp::ZERO, |acc, x| acc + x.pow(j)) * s_inv;
        let m: Rows =
            points.iter().map(|e| (1..=p.lp as u64).map(|j| e.pow(j) - mean(j)).collect()).collect();
        for k in 0..p.rho {
            for (j, x) in solve(&m, &vec![gap[k]; p.lp]).into_iter().enumerate() {
                q2[k][j] += x;
            }
        }
    }
    let (mut v, mut vbar) = own.batch.evals(sh, &points);
    let m2_first = &sh.first[l.rows + p.rho..];
    if late == Late::Masked {
        for i in 0..p.lp {
            (0..p.rho).for_each(|k| v[i * sh.nu + m2_first[k]] -= gap[k]);
        }
    }
    if late != Late::Values {
        t.absorb_fps(b"evaluations", &v);
    }
    if late != Late::Masked {
        t.absorb_fps(b"masked evaluations", &vbar);
    }
    let (nonce, positions) = (0u64..)
        .find_map(|nonce| {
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
            let fits = spliced.is_none() || drawn.iter().all(|x| x % 2 == 1);
            fits.then(|| (nonce, drawn.into_iter().collect::<Vec<usize>>()))
        })
        .unwrap();
    // The last layer holds only masks. Its combination must keep its value at each position.
    let weights: Rows = positions.iter().map(|&x| sh.lvcs.weights(sh.point(x))).collect();
    if late == Late::Masked {
        let m: Rows = weights.iter().map(|w| w[sh.nc..].to_vec()).collect();
        let moved = |w: &Vec<Fp>| (0..p.rho).fold(Fp::ZERO, |acc, k| acc + gap[k] * w[m2_first[k] % sh.nc]);
        let fix = solve(&m, &weights.iter().map(moved).collect::<Vec<Fp>>());
        for i in 0..p.lp {
            (0..p.queries).for_each(|j| vbar[(i * sh.beta + sh.beta - 1) * p.queries + j] += fix[j]);
        }
    }
    if late == Late::Values {
        // The last columns belong to two masks of Q1, whose values stay, and to the masks of Q2, whose values move.
        let (polys, from) = (sh.degs.len() - p.rho - 2..sh.degs.len(), sh.nu - p.queries - p.rho - 2);
        for (i, e) in points.iter().enumerate() {
            let mut m: Rows = weights.iter().map(|w| (from..sh.nu).map(|g| w[g % sh.nc]).collect()).collect();
            for j in polys.clone() {
                let last = sh.first[j] + sh.cols[j] - 1;
                let power =
                    |g: usize| if g < last { p.mu * (g - sh.first[j]) } else { sh.degs[j] + 1 - p.lp - p.mu };
                let inside = |g: usize| sh.first[j] <= g && g <= last;
                m.push(
                    (from..sh.nu)
                        .map(|g| if inside(g) { e.pow(power(g) as u64) } else { Fp::ZERO })
                        .collect(),
                );
            }
            let mut want = vec![Fp::ZERO; p.queries + 2];
            want.extend(gap.iter().map(|&x| -x));
            for (g, x) in (from..sh.nu).zip(solve(&m, &want)) {
                v[i * sh.nu + g] += x;
            }
        }
    }
    let (cols, salts, nodes) = tree.open(sh, &positions, &hashers);
    let view = View { root: &tree.root, test, v: &v, vbar: &vbar, cols: &cols, salts: &salts, nodes: &nodes };
    let at = pcs::check(sh, &view, &own.gamma, &points, &positions, &hashers);
    let passes = at.is_some_and(|at| {
        let at: Vec<&[Fp]> = at.chunks(sh.degs.len()).collect();
        let rows: Rows =
            (0..p.lp).map(|i| (0..l.rows).map(|r| at[i][r] + eval(&added[r], points[i])).collect()).collect();
        let at: Vec<AtPoint> = (0..p.lp)
            .map(|i| {
                let (m1, m2) = at[i][l.rows..].split_at(p.rho);
                AtPoint { e: points[i], rows: rows[i].clone(), m1: m1.to_vec(), m2: m2.to_vec() }
            })
            .collect();
        lppc::check(&sys, fr, &gamma, &q1, &q2, &at)
    });
    let mut out = Writer::new();
    out.bytes(&tree.root[..p.hash_bytes]);
    for part in [test, &post].into_iter().chain(&q1).chain(&q2).chain([&v, &vbar]) {
        out.fps(part);
    }
    out.bits(nonce, 64);
    out.fps(&cols);
    out.bytes(&salts);
    out.bits(nodes.len() as u64, 16);
    nodes.iter().for_each(|n| out.bytes(&n[..p.hash_bytes]));
    (any::verify(p, &st, &out.finish()), passes)
}

#[test]
fn a_value_picked_after_its_challenge_is_refused() {
    let su = Setup::new(&Params::level192());
    let world = World::new(su.p, 31);
    let honest = claim(&su, &world, false);
    let own = commit(&su, &world, &honest.w, 1);
    let block = digest(&su, &world, &own.batch.root, &own.batch.test);
    // The score is false by far more than the slack and the shell allow, and one entry of f is false.
    let mut lie = honest.clone();
    lie.sent += Fp::new(1 << 36);
    let (r, c) = su.layout.at(FB, 200);
    lie.w[r][c] += Fp::ONE;
    let mut passed = Vec::new();
    for late in [Late::Sent, Late::Opened, Late::Post, Late::Q, Late::Values, Late::Masked] {
        let (verdict, passes) = run(&su, &world, &lie, &block, &own, None, late);
        assert!(passes, "{late:?}: the checks pass at the cheater's own challenges");
        if verdict.is_ok() {
            passed.push(late);
        }
    }
    assert_eq!(passed, [], "the cheat passed");
    // The twin takes each message in its place, so it also fixes the order of the transcript.
    assert_eq!(run(&su, &world, &honest, &block, &own, None, Late::Nothing), (Ok(()), true));
}

#[test]
fn a_block_made_after_the_combinations_is_refused() {
    let su = Setup::new(&Params::level192());
    let world = World::new(su.p, 31);
    let mut lie = claim(&su, &world, false);
    lie.sent += Fp::new(1 << 36);
    // Blocks of the second prover leave the later entries bare, so the combinations are known before the block.
    let post: Vec<Fp> = su.layout.post_places().into_iter().map(|(r, c)| lie.w[r][c]).collect();
    let st = Statement { sent: lie.sent, ..world.statement() };
    let gamma = combine(&su, &st, &world.block, &[], &post, Late::Block).1;
    let s_inv = Fp::new(su.p.s as u64).inverse();
    let gap: Vec<Fp> = errors(&su, &world, &lie, &gamma).into_iter().map(|e| e * s_inv).collect();
    let own = commit_moved(&su, &world, &lie.w, 4, &gap);
    let block = digest(&su, &world, &own.batch.root, &own.batch.test);
    // The twin is the honest run of the test above.
    let r = run(&su, &world, &lie, &block, &own, None, Late::Block);
    assert_eq!(r, (Err(Refusal::Grind), true), "the cheat passed");
}

#[test]
fn a_block_made_after_the_toss_is_refused() {
    let su = Setup::new(&Params::level192());
    let world = World::new(su.p, 32);
    // The new mask makes the opened leaf read as -a.
    let flipped = claim(&su, &world, true);
    let own = commit(&su, &world, &flipped.w, 2);
    let r = run(&su, &world, &flipped, &world.block, &own, None, Late::Nothing);
    assert_eq!(r, (Err(Refusal::Block), true), "the cheat passed");
    let block = digest(&su, &world, &own.batch.root, &own.batch.test);
    assert_eq!(run(&su, &world, &flipped, &block, &own, None, Late::Nothing), (Ok(()), true));
}

#[test]
fn a_degree_test_sent_after_the_toss_is_refused() {
    // With four positions and no work, a few tries put all positions in the odd half of the tree.
    let su = Setup::new(&Params { queries: 4, grind: 0, ..Params::level192() });
    let world = World::new(su.p, 33);
    let flipped = claim(&su, &world, true);
    let mut tree = commit(&su, &world, &claim(&su, &world, false).w, 3).batch;
    let mut second = commit(&su, &world, &flipped.w, 3);
    tree.splice_odd(&su.shape, &second.batch, &su.hashers(&world.context));
    second.gamma = test_challenge(&su, &world, &tree.root);
    tree.set_test(&su.shape, &second.gamma);
    second.batch.set_test(&su.shape, &second.gamma);
    // The digest holds no test, or the test of the first mask. The twin's holds the test that the proof sends.
    for (test, verdict) in
        [(&[][..], Err(Refusal::Block)), (&tree.test, Err(Refusal::Block)), (&second.batch.test, Ok(()))]
    {
        let block = digest(&su, &world, &tree.root, test);
        let r = run(&su, &world, &flipped, &block, &second, Some(&tree), Late::Nothing);
        assert_eq!(r, (verdict, true), "{} elements in the digest", test.len());
    }
}

#[test]
fn one_degree_test_does_not_fit_two_masks() {
    // The halves of the tree share the masks of the test, so under a challenge of zero one test fits both. The twin
    // is the last case of the test above, which answers the true challenge.
    let su = Setup::new(&Params { queries: 4, grind: 0, ..Params::level192() });
    let world = World::new(su.p, 33);
    let flipped = claim(&su, &world, true);
    let mut second = commit(&su, &world, &flipped.w, 3);
    second.gamma = vec![vec![Fp::ZERO; su.shape.nr]; su.p.eta];
    second.batch.set_test(&su.shape, &second.gamma);
    let mut tree = commit(&su, &world, &claim(&su, &world, false).w, 3).batch;
    tree.splice_odd(&su.shape, &second.batch, &su.hashers(&world.context));
    tree.set_test(&su.shape, &second.gamma);
    assert!(tree.test == second.batch.test);
    let block = digest(&su, &world, &tree.root, &tree.test);
    let r = run(&su, &world, &flipped, &block, &second, Some(&tree), Late::Nothing);
    assert_eq!(r, (Err(Refusal::Opening), true), "the cheat passed");
}

#[test]
fn a_degree_test_known_before_the_tree_is_refused() {
    // A challenge that did not read the root would let the second half of the tree fit its masks to the first test.
    let su = Setup::new(&Params { queries: 4, grind: 0, ..Params::level192() });
    let world = World::new(su.p, 33);
    let flipped = claim(&su, &world, true);
    let mut t = Transcript::new(b"glaze-proof/block");
    t.absorb(b"context", &world.context);
    let early = pcs::test_challenge(&su.shape, &mut t.stream(b"degree test"));
    let mut tree = commit(&su, &world, &claim(&su, &world, false).w, 5).batch;
    tree.set_test(&su.shape, &early);
    let mut second = commit(&su, &world, &flipped.w, 6);
    second.batch.fit_test(&su.shape, &early, &tree.test);
    second.gamma = early;
    tree.splice_odd(&su.shape, &second.batch, &su.hashers(&world.context));
    assert!(tree.test == second.batch.test);
    let block = digest(&su, &world, &tree.root, &tree.test);
    let r = run(&su, &world, &flipped, &block, &second, Some(&tree), Late::Nothing);
    assert_eq!(r, (Err(Refusal::Opening), true), "the cheat passed");
}

#[test]
fn a_proof_without_work_is_refused() {
    let p = Params::level192();
    let idle = Params { grind: 0, ..p };
    let world = World::new(p, 34);
    let st = world.statement();
    let proof = any::prove(&idle, &st, &world.pre, world.radius, &world.block_seed, &world.seed).unwrap();
    assert_eq!(verify(&p, &st, &proof), Err(Refusal::Grind), "the cheat passed");
    assert_eq!(any::verify(&idle, &st, &proof), Ok(()));
}

#[test]
fn each_value_of_the_statement_moves_the_challenges() {
    let p = Params::level192();
    let w = World::new(p, 35);
    let st = w.statement();
    let proof = prove(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed).unwrap();
    assert_eq!(verify(&p, &st, &proof), Ok(()));
    let (mut rotation, mut low, mut high, mut opened) = (w.rotation.clone(), w.low, w.high, w.opened.clone());
    rotation[0] += 1;
    low[62] += 1;
    high[62] += 1;
    opened[0] += Fp::ONE;
    let others = [
        ("party", Statement { party: b"party 4", ..st }),
        ("content", Statement { content: b"another digest", ..st }),
        ("attempt", Statement { attempt: 6, ..st }),
        ("challenge", Statement { challenge: &[0; 256], ..st }),
        ("rotation", Statement { rotation: &rotation, ..st }),
        ("shifts", Statement { shifts: st.shifts.map(|s| s ^ 1), ..st }),
        ("lower ends", Statement { low: &low, ..st }),
        ("upper ends", Statement { high: &high, ..st }),
        ("link challenge", Statement { link_challenge: [Fp::ONE; 4], ..st }),
        ("sent", Statement { sent: st.sent + Fp::ONE, ..st }),
        ("links", Statement { links: [Fp::ONE; 4], ..st }),
        ("b", Statement { b_scaled: st.b_scaled + 1, ..st }),
        ("half b2", Statement { half_b2: st.half_b2 + Fp::ONE, ..st }),
        ("multiplier", Statement { multiplier: st.multiplier + 1, ..st }),
        ("opened", Statement { opened: &opened, ..st }),
    ];
    // The proof of work reads the whole transcript, so it is the first check that fails.
    for (name, other) in others {
        assert_eq!(verify(&p, &other, &proof), Err(Refusal::Grind), "{name}");
    }
    assert_eq!(any::verify(&Params { lambda: 193, ..p }, &st, &proof), Err(Refusal::Grind));
    assert_eq!(verify(&p, &Statement { block_context: b"another", ..st }, &proof), Err(Refusal::Block));
}

#[test]
fn each_sent_entry_has_a_mask_of_its_own() {
    let su = Setup::new(&Params::level192());
    let world = World::new(su.p, 36);
    let st = world.statement();
    let w = witness(&su.layout, &st, &world.pre, world.radius).unwrap();
    let proof = prove(&su.p, &st, &world.pre, world.radius, &world.block_seed, &world.seed).unwrap();
    let mut r = Reader::new(&proof);
    r.digest(su.p.hash_bytes);
    r.fps(su.shape.test_len());
    let post = r.fps(su.layout.post_places().len());
    let places = su.layout.leaf_places().into_iter().chain(su.layout.post_places());
    let mut masks: Vec<u64> =
        places.zip(world.opened.iter().chain(&post)).map(|((r, c), &x)| (w[r][c] - x).to_u64()).collect();
    masks.push(0);
    masks.sort_unstable();
    masks.dedup();
    assert_eq!(masks.len(), 1035 + 671 + 1, "no mask is zero, and no two are equal");
}

#[test]
fn the_parameters_are_those_of_the_proof() {
    // The argument and Table 6 in proofs/glaze.md, which rounds the bits down.
    let su = Setup::new(&Params::level192());
    let (p, sh, fr) = (&su.p, &su.shape, &su.frame);
    assert_eq!((p.lambda, p.hash_bytes, p.salt_bytes), (192, 48, 24));
    assert_eq!((su.layout.rows, p.s, fr.dw, LEAF, su.layout.post_places().len()), (146, 16, 21, 1035, 671));
    assert_eq!((sh.nr, sh.nc, sh.nc + p.queries - 1, 1 << p.log_n), (88, 56, 82, 8192));
    assert_eq!((p.eta, p.rho, p.lp, p.queries, p.grind), (20, 5, 6, 27, 12));
    let s = soundness(p);
    let positions = log2_binom(8192, 27) - log2_binom(82, 27) + 12.0;
    for (bits, table) in
        [(s.degree_test, 207.0), (s.combination, 219.5), (s.points, 218.1), (positions, 198.2)]
    {
        assert!(table <= bits && bits < table + 0.1, "{bits} against {table}");
    }
    // The crate counts one point more than the table does.
    assert!(s.positions < positions && s.bits() >= 192.0);
    let high = Params::level228();
    assert!(high.lambda == 228 && soundness(&high).bits() >= 228.0);
}

/// An honest proof, read part by part, with the challenges that its verifier draws.
struct Read {
    root: Digest,
    test: Vec<Fp>,
    q: Rows,
    v: Vec<Fp>,
    vbar: Vec<Fp>,
    cols: Vec<Fp>,
    salts: Vec<u8>,
    nodes: Vec<Digest>,
    post: Vec<Fp>,
    gamma: Rows,
    points: Vec<Fp>,
    positions: Vec<usize>,
    /// The zero bits at the low end of the proof of work.
    work: u32,
}

fn read(su: &Setup, st: &Statement, proof: &[u8]) -> Read {
    let (fr, sh, p) = (&su.frame, &su.shape, &su.p);
    let mut r = Reader::new(proof);
    let (root, test) = (r.digest(p.hash_bytes), r.fps(sh.test_len()));
    let post = r.fps(su.layout.post_places().len());
    let q: Rows = (0..2 * p.rho).map(|k| r.fps(if k < p.rho { fr.d1 + 1 } else { fr.dgl })).collect();
    let (v, vbar, nonce) = (r.fps(p.lp * sh.nu), r.fps(p.lp * sh.beta * p.queries), r.bits(64));
    let (cols, salts) = (r.fps(p.queries * sh.column_len()), r.bytes(p.queries * p.salt_bytes));
    let nodes = (0..r.bits(16)).map(|_| r.digest(p.hash_bytes)).collect();
    assert!(r.end());
    let (mut t, gamma) = combine(su, st, &root, &test, &post, Late::Nothing);
    q.iter().for_each(|q| t.absorb_fps(b"q", q));
    let points = sample_fps(&mut t.stream(b"points"), p.lp);
    t.absorb_fps(b"evaluations", &v);
    t.absorb_fps(b"masked evaluations", &vbar);
    t.absorb_number(b"nonce", nonce);
    let mut b = [0u8; 8];
    t.stream(b"grind").squeeze(&mut b);
    let work = u64::from_le_bytes(b).trailing_zeros();
    let (mut s, mut drawn) = (t.stream(b"positions"), std::collections::BTreeSet::new());
    while drawn.len() < p.queries {
        drawn.insert(sample_index(&mut s, 1 << p.log_n));
    }
    let positions = drawn.into_iter().collect();
    Read { root, test, q, v, vbar, cols, salts, nodes, post, gamma, points, positions, work }
}

/// The values of the committed polynomials at each point, as the verifier reads them from a proof.
fn committed(su: &Setup, world: &World, m: &Read) -> Rows {
    let view = View {
        root: &m.root,
        test: &m.test,
        v: &m.v,
        vbar: &m.vbar,
        cols: &m.cols,
        salts: &m.salts,
        nodes: &m.nodes,
    };
    let (gamma, hashers) = (test_challenge(su, world, &m.root), su.hashers(&world.context));
    let at = pcs::check(&su.shape, &view, &gamma, &m.points, &m.positions, &hashers).expect("an opening");
    at.chunks(su.shape.degs.len()).map(|c| c.to_vec()).collect()
}

#[test]
fn the_work_has_its_count_of_bits() {
    // Half of all proofs have no zero bit beyond those that the work asks.
    let su = Setup::new(&Params::level192());
    let w = World::new(su.p, 43);
    let st = w.statement();
    let cap = block_commit_with_cap(&su.p, &w.context, &w.block_seed, &w.pre.kappa).unwrap().1;
    let proof = |i: u8| prove_with_cap(&su.p, &st, &w.pre, w.radius, &w.block_seed, &[i; 32], &cap).unwrap();
    assert_eq!((0..16).map(|i| read(&su, &st, &proof(i)).work).min(), Some(su.p.grind));
}

#[test]
fn each_part_of_a_proof_is_checked() {
    let su = Setup::new(&Params::level192());
    let (fr, sh, p) = (&su.frame, &su.shape, &su.p);
    let world = World::new(su.p, 37);
    let st = world.statement();
    let proof = prove(p, &st, &world.pre, world.radius, &world.block_seed, &world.seed).unwrap();
    assert_eq!(verify(p, &st, &proof), Ok(()));
    let nodes = read(&su, &st, &proof).nodes.len();
    // Each part: its name, its count of items, the bits of an item, and the check that refuses a changed bit.
    let parts = [
        ("root", 1, 8 * p.hash_bytes, Refusal::Block),
        ("degree test", p.eta, 44 * (sh.nc + p.queries), Refusal::Block),
        ("later entries", 1, 44 * su.layout.post_places().len(), Refusal::Grind),
        ("Q1", p.rho, 44 * (fr.d1 + 1), Refusal::Grind),
        ("Q2", p.rho, 44 * fr.dgl, Refusal::Grind),
        ("evaluations", p.lp, 44 * sh.nu, Refusal::Grind),
        ("masked evaluations", p.lp, 44 * sh.beta * p.queries, Refusal::Grind),
        ("nonce", 1, 64, Refusal::Grind),
        ("opened columns", p.queries, 44 * sh.column_len(), Refusal::Opening),
        ("salts", p.queries, 8 * p.salt_bytes, Refusal::Opening),
        ("count of nodes", 1, 16, Refusal::Malformed),
        ("nodes", nodes, 8 * p.hash_bytes, Refusal::Opening),
    ];
    let mut at = 0;
    for (name, count, bits, refusal) in parts {
        // The lowest bit of the first item, and a low bit near the end of the last item.
        for bit in [at, at + count * bits - bits.min(44)] {
            let mut bad = proof.clone();
            bad[bit / 8] ^= 1 << (bit % 8);
            assert_eq!(verify(p, &st, &bad), Err(refusal), "{name}, bit {bit}");
        }
        at += count * bits;
    }
    assert_eq!(at.div_ceil(8), proof.len());
}

#[test]
fn both_identities_are_checked_at_each_point_and_repetition() {
    let su = Setup::new(&Params::level192());
    let (l, fr, p) = (&su.layout, &su.frame, &su.p);
    let world = World::new(su.p, 38);
    let st = world.statement();
    let proof = prove(p, &st, &world.pre, world.radius, &world.block_seed, &world.seed).unwrap();
    let m = read(&su, &st, &proof);
    let mut at = committed(&su, &world, &m);
    let mut added = vec![vec![Fp::ZERO; p.s]; l.rows];
    let places = l.leaf_places().into_iter().chain(l.post_places());
    places.zip(world.opened.iter().chain(&m.post)).for_each(|((r, c), &x)| added[r][c] = x);
    for i in 0..p.lp {
        (0..l.rows).for_each(|r| at[i][r] += eval(&fr.row_poly_public(&added[r]), m.points[i]));
    }
    let sys = system(l, &st);
    let holds = |at: &Rows| {
        let at: Vec<AtPoint> = (0..p.lp)
            .map(|i| {
                let (rows, masks) = at[i].split_at(l.rows);
                let (m1, m2) = masks.split_at(p.rho);
                AtPoint { e: m.points[i], rows: rows.to_vec(), m1: m1.to_vec(), m2: m2.to_vec() }
            })
            .collect();
        lppc::check(&sys, fr, &m.gamma, &m.q[..p.rho], &m.q[p.rho..], &at)
    };
    assert!(holds(&at));
    for i in 0..p.lp {
        for k in 0..2 * p.rho {
            let mut other = at.clone();
            other[i][l.rows + k] += Fp::ONE;
            assert!(!holds(&other), "point {i}, mask {k}");
        }
    }
}

#[test]
fn each_committed_polynomial_is_masked_at_the_points() {
    let su = Setup::new(&Params::level192());
    let (l, p) = (&su.layout, &su.p);
    let world = World::new(su.p, 39);
    let st = world.statement();
    let w = witness(l, &st, &world.pre, world.radius).unwrap();
    let proof = prove(p, &st, &world.pre, world.radius, &world.block_seed, &world.seed).unwrap();
    let m = read(&su, &st, &proof);
    // What a row holds: the key, or the mask, which is the witness less what was sent.
    let mut held = w.to_vec();
    let places = l.leaf_places().into_iter().chain(l.post_places());
    places.zip(world.opened.iter().chain(&m.post)).for_each(|((r, c), &x)| held[r][c] -= x);
    let mut seen = vec![0];
    for (i, at) in committed(&su, &world, &m).iter().enumerate() {
        for r in 0..l.rows {
            seen.push((at[r] - eval(&su.frame.row_poly_public(&held[r]), m.points[i])).to_u64());
        }
        seen.extend(at[l.rows..].iter().map(|x| x.to_u64()));
    }
    let all = seen.len();
    seen.sort_unstable();
    seen.dedup();
    assert_eq!(seen.len(), all, "no random part is zero, and no two are equal");
}

#[test]
fn each_mask_has_its_full_degree() {
    // A block serves one proof. Here proofs under other contents open one block at new points, until all of its
    // polynomials can be interpolated. Blocks of other seeds share no drawn value.
    let mut seen = vec![0];
    for (p, seed) in [(Params::level192(), 41), (Params::level192(), 42), (Params::level228(), 43)] {
        let (su, w) = (Setup::new(&p), World::new(p, seed));
        let (l, fr) = (&su.layout, &su.frame);
        let cap = block_commit_with_cap(&p, &w.context, &w.block_seed, &w.pre.kappa).unwrap().1;
        let (mut points, mut values) = (Vec::new(), Vec::new());
        while points.len() < fr.d1 + 2 {
            let st = Statement { content: &points.len().to_le_bytes(), ..w.statement() };
            let proof = prove_with_cap(&p, &st, &w.pre, w.radius, &w.block_seed, &w.seed, &cap).unwrap();
            let m = read(&su, &st, &proof);
            values.extend(committed(&su, &w, &m));
            points.extend(m.points);
        }
        let through = Interp::new(points);
        for (j, &degree) in su.shape.degs.iter().enumerate() {
            let c = through.coeffs(&values.iter().map(|at| at[j]).collect::<Vec<Fp>>());
            assert_eq!(c.iter().rposition(|&x| x != Fp::ZERO), Some(degree), "polynomial {j}");
            // A row shows its random values, and a mask of Q1 or Q2 its coefficients.
            let random = |x: &Fp| eval(&c, *x);
            let drawn = if j < l.rows {
                fr.rows.points[p.s..].iter().map(random).collect()
            } else {
                c[..=degree].to_vec()
            };
            seen.extend(drawn.iter().map(|x| x.to_u64()));
        }
        assert_eq!(su.shape.degs[l.rows..], [vec![fr.d1; p.rho], vec![fr.dgl; p.rho]].concat());
    }
    let all = seen.len();
    seen.sort_unstable();
    seen.dedup();
    assert_eq!(seen.len(), all, "no drawn value is zero, and no two are equal");
}

#[test]
fn a_commitment_to_zero_shows_only_random_values() {
    let su = Setup::new(&Params::level192());
    let (sh, p, hashers) = (&su.shape, &su.p, su.hashers(b"a block"));
    let mut coins = Transcript::new(b"glaze-proof/test-coins").stream(b"coins");
    let mut batch = pcs::commit(sh, &vec![Vec::new(); sh.degs.len()], &mut coins, &hashers);
    // Under a challenge of zero the degree test sends its masks.
    batch.set_test(sh, &vec![vec![Fp::ZERO; sh.nr]; p.eta]);
    let points = sample_fps(&mut coins, p.lp);
    let (v, vbar) = batch.evals(sh, &points);
    let (cols, salts, _) = batch.open(sh, &(0..p.queries).collect::<Vec<usize>>(), &hashers);
    let challenge = pcs::test_challenge(sh, &mut coins).concat();
    assert_eq!(challenge.len(), p.eta * sh.nr);
    // A polynomial in one column shows its value, which is zero here. The columns of the others are masked.
    let split = |g: &usize| g % sh.nu >= su.layout.rows;
    assert!((0..v.len()).all(|g| split(&g) || v[g] == Fp::ZERO));
    let split: Vec<Fp> = (0..v.len()).filter(split).map(|g| v[g]).collect();
    for (name, part) in
        [("test", &batch.test), ("v", &split), ("vbar", &vbar), ("cols", &cols), ("gamma", &challenge)]
    {
        let mut seen: Vec<u64> = part.iter().map(|x| x.to_u64()).chain([0]).collect();
        seen.sort_unstable();
        seen.dedup();
        assert_eq!(seen.len(), part.len() + 1, "{name}");
    }
    let mut seen: Vec<&[u8]> = salts.chunks(p.salt_bytes).collect();
    seen.sort_unstable();
    seen.dedup();
    assert_eq!(seen.len(), p.queries);
}

#[test]
fn masks_and_digests_read_each_of_their_inputs() {
    let p = Params::level192();
    let w = World::new(p, 40);
    let mut seed = w.block_seed;
    seed[31] ^= 1;
    let mut kappa = w.pre.kappa;
    kappa[127] += 1;
    assert_eq!(leaf(&p, &w.context, &w.block_seed, &w.pre).unwrap(), w.opened);
    for (context, seed) in [(&b"another"[..], &w.block_seed), (&w.context[..], &seed)] {
        let other = leaf(&p, context, seed, &w.pre).unwrap();
        assert!(other.iter().zip(&w.opened).all(|(a, b)| a != b));
        assert_ne!(block_commit(&p, context, seed, &w.pre.kappa).unwrap(), w.block);
    }
    assert_ne!(block_commit(&p, &w.context, &w.block_seed, &kappa).unwrap(), w.block);
    let mut last = w.opened.clone();
    last[LEAF - 1] += Fp::ONE;
    let mut digests = vec![
        leaf_digest(&p, &w.context, 5, &w.opened, &[1; 24]),
        leaf_digest(&p, b"another", 5, &w.opened, &[1; 24]),
        leaf_digest(&p, &w.context, 6, &w.opened, &[1; 24]),
        leaf_digest(&p, &w.context, 5, &last, &[1; 24]),
        leaf_digest(&p, &w.context, 5, &w.opened, &[2; 24]),
    ];
    assert!(digests.iter().all(|d| d[p.hash_bytes - 8..p.hash_bytes] != [0; 8]));
    digests.sort_unstable();
    digests.dedup();
    assert_eq!(digests.len(), 5);
    // The leaves of a block's tree read its context.
    let (su, values) = (Setup::new(&p), vec![Vec::new(); Setup::new(&p).shape.degs.len()]);
    let root = |context: &[u8]| {
        let mut coins = Transcript::new(b"glaze-proof/test-coins").stream(b"coins");
        pcs::commit(&su.shape, &values, &mut coins, &su.hashers(context)).root
    };
    assert!(root(b"one") == root(b"one") && root(b"one") != root(b"two"));
}
