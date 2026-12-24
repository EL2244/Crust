//! What a reader takes from several proofs of one block. It reads replies to Prove and public values alone.
//!
//! The sizes are those of the set for 192 bits. A block commits to one polynomial of degree 21 for each row of 16
//! entries of the witness. A proof shows the values of each at 6 points. The coefficients stand in columns, in four
//! layers of 22 rows and 56 columns, and each of these 88 rows is a polynomial of degree 82 whose values a proof shows
//! at 27 of 8,192 places.
use crate::copies_lattice::{Equations, Kind};
use crate::plain::{fp, lambda};
use glaze::draw::Draw;
use glaze::rotation::Rotation;
use glaze::session::Group;
use glaze::steer::Pick;
use glaze::tables::{HIGH, LOW};
use glaze_proof::hash::{Transcript, sample_fp, sample_index};
use glaze_proof::pack::Reader;
use glaze_proof::poly::{Interp, dot, eval};
use glaze_proof::proof::Setup;
use glaze_proof::relation::{self, AD, DIGITS, HB, JB, KB, KD, KV, LEAF, TAIL, half};
use glaze_proof::{Fp, Statement, pcs};
use std::collections::{BTreeMap, HashMap};

/// A reply to Prove, with the public values of its statement.
pub struct Reply {
    party: [u8; 2],
    number: u64,
    challenge: [i8; 256],
    rotation: Vec<i16>,
    shifts: [u8; 2],
    lambda: [Fp; 4],
    context: Vec<u8>,
    block: [u8; 64],
    /// The bytes before the proof and its length.
    pub front: Vec<u8>,
    /// The opened leaf.
    pub leaf: Vec<Fp>,
    /// The proof.
    pub proof: Vec<u8>,
}

impl Reply {
    /// The reply of a party to the request that begins with this head, in a pool of so many blocks.
    pub fn new(
        g: &Group,
        toss: &[u8; 64],
        blocks: usize,
        head: &[u8],
        party: usize,
        pick: &Pick,
        reply: &[u8],
    ) -> Reply {
        let two = |b: &[u8]| u16::from_le_bytes([b[0], b[1]]) as usize;
        let number = two(&head[32..]) * g.per_block() + two(&reply[64..]);
        let names = [(party as u64).to_le_bytes(), (number as u64).to_le_bytes()];
        let mut d = Draw::new("glaze/toss-out", &[toss, &names[0], &names[1]]);
        let path = 64 * glaze::tree::depth(blocks + blocks * g.per_block());
        let at = 96 + 6 * LEAF + g.proof().salt_bytes + path;
        Reply {
            party: (party as u16).to_le_bytes(),
            number: number as u64,
            challenge: pick.c.map(|x| x as i8),
            rotation: Rotation::expand(toss, party, number).rounded(),
            shifts: [d.below(32) as u8, d.below(32) as u8],
            lambda: lambda(toss),
            context: [&head[..32], &names[0][..2], &head[32..34]].concat(),
            block: reply[at..at + 64].try_into().expect("64 bytes"),
            front: reply[..at + 64 + path].to_vec(),
            leaf: (0..LEAF).map(|i| fp(&reply[96 + 6 * i..])).collect(),
            proof: reply[at + 64 + path + 4..].to_vec(),
        }
    }

    /// The statement of section 10 of the specification.
    pub fn statement(&self, g: &Group) -> Statement<'_> {
        Statement {
            party: &self.party,
            content: &self.front[..64],
            attempt: self.number,
            challenge: &self.challenge,
            rotation: &self.rotation,
            shifts: self.shifts,
            low: &LOW,
            high: &HIGH,
            link_challenge: self.lambda,
            sent: fp(&self.front[66..]),
            links: std::array::from_fn(|j| fp(&self.front[72 + 6 * j..])),
            b_scaled: g.derived().b as u64,
            half_b2: Fp::from_i64(g.derived().half_b2_units),
            multiplier: g.derived().m0 as u64,
            block_context: &self.context,
            block: &self.block,
            opened: &self.leaf,
        }
    }

    /// The latent that a direction and a radius give under the rotation of this attempt.
    pub fn latent(&self, w: &Witness) -> Vec<f64> {
        let turned = |row: &[i16]| row.iter().zip(&w.a).map(|(&o, &a)| o as i64 * a).sum::<i64>();
        self.rotation
            .chunks(257)
            .map(|row| (turned(row) * w.radius) as f64 / 2f64.powi(14 + 12 + 10))
            .collect()
    }

    /// What the proof shows, by the steps of a verifier. The opening must lead to the root, which tests these steps.
    pub fn shown(&self, g: &Group) -> Shown {
        let (p, su, st) = (&g.proof(), Setup::new(g.proof()), self.statement(g));
        glaze_proof::verify(p, &st, &self.proof).expect("the proof holds");
        let (sh, mut r) = (&su.shape, Reader::new(&self.proof));
        let (root, test) = (r.digest(p.hash_bytes), r.fps(sh.test_len()));
        let post = r.fps(su.layout.post_places().len());
        let q = [r.rows(p.rho, su.frame.d1 + 1), r.rows(p.rho, su.frame.dgl)].concat();
        let (v, vbar) = (r.fps(p.lp * sh.nu), r.fps(p.lp * sh.beta * p.queries));
        let (nonce, cols) = (r.bits(64), r.fps(p.queries * sh.column_len()));
        let (salts, count) = (r.bytes(p.queries * p.salt_bytes), r.bits(16) as usize);
        let nodes = r.digests(count, p.hash_bytes);

        let mut t = Transcript::new(b"glaze-proof/transcript");
        t.absorb_number(b"lambda", p.lambda as u64);
        t.absorb(b"party", st.party);
        t.absorb(b"content", st.content);
        t.absorb_number(b"attempt", st.attempt);
        t.absorb(b"challenge", &st.challenge.map(|x| x as u8));
        t.absorb(b"rotation", &st.rotation.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
        t.absorb(b"shifts", &st.shifts);
        t.absorb(b"shells", &LOW.iter().chain(&HIGH).flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>());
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
        t.absorb_fps(b"test", &test);
        t.absorb_fps(b"post", &post);
        q.iter().for_each(|q| t.absorb_fps(b"q", q));
        let (mut points, mut s) = (vec![], t.stream(b"points"));
        while points.len() < p.lp {
            let x = sample_fp(&mut s);
            if x.to_u64() >= 1 << 20 && !points.contains(&x) {
                points.push(x);
            }
        }
        t.absorb_fps(b"evaluations", &v);
        t.absorb_fps(b"masked evaluations", &vbar);
        t.absorb_number(b"nonce", nonce);
        let (mut places, mut s) = (vec![], t.stream(b"positions"));
        while places.len() < p.queries {
            let x = sample_index(&mut s, 1 << p.log_n);
            if !places.contains(&x) {
                places.push(x);
            }
        }
        places.sort();

        let mut t = Transcript::new(b"glaze-proof/block");
        t.absorb(b"context", st.block_context);
        t.absorb(b"root", &root[..p.hash_bytes]);
        let gamma = pcs::test_challenge(sh, &mut t.stream(b"degree test"));
        let (root, test, v, vbar, cols) = (&root, &test[..], &v[..], &vbar[..], &cols[..]);
        let view = pcs::View { root, test, v, vbar, cols, salts: &salts, nodes: &nodes };
        let values = pcs::check(sh, &view, &gamma, &points, &places, &su.hashers(st.block_context));
        let values = values.expect("the opening leads to the root");

        // The proof sends 16 rows of a layer at a place. The other 6 follow from the sums that it sent for the points.
        let powers = |e: Fp| (sh.mu..sh.mu + sh.lp).map(|i| e.pow(i as u64)).collect::<Vec<_>>();
        let inverse = pcs::invert(&points.iter().map(|&e| powers(e)).collect::<Vec<_>>()).expect("distinct");
        let mut at_places = BTreeMap::new();
        for (&x, sent) in places.iter().zip(cols.chunks(sh.column_len())) {
            let (w, mut rows) = (sh.lvcs.weights(sh.point(x)), vec![]);
            for (k, top) in sent.chunks(sh.mu).enumerate() {
                let width = sh.nc.min(sh.nu - k * sh.nc);
                let sum = |i: usize| {
                    dot(&w, &v[i * sh.nu + k * sh.nc..], width)
                        + dot(&w[sh.nc..], &vbar[(i * sh.beta + k) * sh.queries..], sh.queries)
                };
                let rest: Vec<Fp> = (0..sh.lp).map(|i| sum(i) - eval(top, points[i])).collect();
                rows.extend(top);
                rows.extend(inverse.iter().map(|row| dot(row, &rest, sh.lp)));
            }
            at_places.insert(x, rows);
        }
        let at_points = points.iter().zip(values.chunks(sh.degs.len()));
        let at_points = at_points.map(|(e, row)| (e.to_u64(), row.to_vec())).collect();
        let mut sent = vec![vec![Fp::ZERO; p.s]; su.layout.rows];
        let open = su.layout.leaf_places().into_iter().chain(su.layout.post_places());
        open.zip(self.leaf.iter().chain(&post)).for_each(|((r, c), &x)| sent[r][c] = x);
        Shown { at_points, at_places, sent }
    }
}

/// What a proof shows.
pub struct Shown {
    /// The values of the committed polynomials, for each point.
    at_points: BTreeMap<u64, Vec<Fp>>,
    /// The values of the 88 rows, for each place.
    at_places: BTreeMap<usize, Vec<Fp>>,
    /// The entries of the witness less the committed ones, as the leaf and the proof send them.
    sent: Vec<Vec<Fp>>,
}

/// The secrets that a proof hides.
#[derive(PartialEq)]
pub struct Witness {
    /// kappa_0 to kappa_127.
    pub kappa: Vec<i64>,
    /// The rounded direction.
    pub a: Vec<i64>,
    /// The share of E.
    pub e: Fp,
    /// The radius, with 10 bits after the point.
    pub radius: i64,
}

/// The committed entries of the rows of the witness that lie in the first two layers.
pub struct Committed(Vec<Vec<Fp>>);

impl Committed {
    /// The witness of a proof of this block.
    pub fn witness(&self, g: &Group, proof: &Shown) -> Witness {
        let l = Setup::new(g.proof()).layout;
        let entry = |(r, c): (usize, usize)| self.0[r][c] + proof.sent[r][c];
        let small = |block, i| entry(l.at(block, i)).centered();
        let digits = |block, from: usize, step: usize, m: usize| -> i64 {
            (0..m).rev().fold(0, |x: i64, k| x.wrapping_mul(9).wrapping_add(small(block, from + k * step)))
        };
        let kappa = |t: usize| if t == 0 { digits(KD, 0, 1, 5) } else { digits(KD, 2 + 3 * t, 1, 3) };
        let end = |i: usize| LOW[i] as i64 * if i < 31 { small(JB, i) } else { small(HB, i - 31) };
        let low = digits(DIGITS, l.plan().low, 1, 4);
        Witness {
            kappa: (0..128).map(kappa).collect(),
            a: (0..257).map(|t| digits(AD, t, 17 * l.s, 4)).collect(),
            e: entry(l.at(TAIL, 2)),
            radius: (0..63).map(end).chain([half(4), low]).fold(0, i64::wrapping_add),
        }
    }
}

fn places(proofs: &[&Shown]) -> BTreeMap<usize, Vec<Fp>> {
    proofs.iter().flat_map(|p| p.at_places.clone()).collect()
}

fn points(proofs: &[&Shown]) -> BTreeMap<u64, Vec<Fp>> {
    proofs.iter().flat_map(|p| p.at_points.clone()).collect()
}

/// The counts of distinct places and of distinct points.
pub fn opened(proofs: &[&Shown]) -> (usize, usize) {
    (places(proofs).len(), points(proofs).len())
}

/// By interpolation of the 88 rows, which takes 83 places.
pub fn by_interpolation(g: &Group, proofs: &[&Shown]) -> Option<Committed> {
    let (su, known) = (Setup::new(g.proof()), places(proofs));
    let (sh, need) = (&su.shape, su.shape.nc + su.shape.queries);
    let (xs, ys): (Vec<_>, Vec<_>) = known.into_iter().take(need).map(|(x, y)| (sh.point(x), y)).unzip();
    if xs.len() < need {
        return None;
    }
    let (on, layer) = (Interp::new(xs), sh.mu + sh.lp);
    let row = |j: usize| {
        let w = on.weights(sh.lvcs.points[j % sh.nc]);
        let at = |r| (0..need).fold(Fp::ZERO, |sum, i| sum + w[i] * ys[i][j / sh.nc * layer + r]);
        let poly: Vec<Fp> = (0..layer).map(at).collect();
        su.frame.omega.points.iter().map(|&h| eval(&poly, h)).collect()
    };
    Some(Committed((0..su.layout.first[KB]).map(row).collect()))
}

/// By lattice reduction on the places. For a layer and a column h of the witness, the sum of the rows of the layer
/// with the weights (h + 1)^r takes entry h of each row of the witness at the points 1 to 56. It also gives the count
/// of equations and of small entries in each layer.
pub fn by_places(g: &Group, proofs: &[&Shown]) -> Option<(Committed, [(usize, usize); 2])> {
    let (su, known) = (Setup::new(g.proof()), places(proofs));
    let (sh, l, sent) = (&su.shape, &su.layout, &proofs[0].sent);
    let layer = sh.mu + sh.lp;
    assert_eq!(l.first[KB], 2 * sh.nc);
    let left: Vec<Vec<Fp>> = known.keys().map(|&x| sh.lvcs.weights(sh.point(x))).collect();
    let (mut out, mut sizes) = (vec![vec![Fp::ZERO; l.s]; 2 * sh.nc], [(0, 0); 2]);
    for k in 0..2 {
        let any = |c: usize| c >= sh.nc || (l.first[TAIL]..l.first[KD]).contains(&(k * sh.nc + c));
        let kinds: Vec<_> =
            (0..left[0].len()).map(|c| if any(c) { Kind::Any } else { Kind::Small }).collect();
        let equations = Equations::new(&left, &kinds)?;
        sizes[k] = equations.size();
        for h in 0..l.s {
            let open: Vec<Fp> = (0..sh.nc).map(|c| sent[k * sh.nc + c][h]).collect();
            let sum = |y: &Vec<Fp>| eval(&y[k * layer..(k + 1) * layer], su.frame.omega.points[h]);
            let right = known.values().zip(&left).map(|(y, w)| sum(y) + dot(w, &open, sh.nc));
            let entries = equations.solve(&right.collect::<Vec<_>>())?;
            (0..sh.nc).for_each(|c| out[k * sh.nc + c][h] = entries[c] - open[c]);
        }
    }
    Some((Committed(out), sizes))
}

/// By lattice reduction on the points, row by row of the witness. The rows of kappa stay out, since its digits serve.
pub fn by_points(g: &Group, proofs: &[&Shown]) -> Option<Committed> {
    let (su, known) = (Setup::new(g.proof()), points(proofs));
    let (l, sent) = (&su.layout, &proofs[0].sent);
    let left: Vec<Vec<Fp>> = known.keys().map(|&e| su.frame.rows.weights(Fp::new(e))).collect();
    let mut kinds = vec![[vec![Kind::Zero; l.s], vec![Kind::Any; g.proof().lp]].concat(); l.rows];
    let used = l.leaf_places().into_iter().chain(l.post_places());
    used.chain((0..l.key_digits).map(|i| l.at(KD, i))).for_each(|(r, c)| kinds[r][c] = Kind::Small);
    (2..7).for_each(|c| kinds[l.first[TAIL]][c] = Kind::Any);
    let (mut made, mut out) = (HashMap::new(), vec![vec![Fp::ZERO; l.s]; l.first[KB]]);
    for j in (0..l.first[KB]).filter(|j| !(l.first[KV]..l.first[KD]).contains(j)) {
        let equations = made.entry(&kinds[j]).or_insert_with(|| Equations::new(&left, &kinds[j])).as_ref()?;
        let right = known.values().zip(&left).map(|(y, w)| y[j] + dot(w, &sent[j], l.s));
        let entries = equations.solve(&right.collect::<Vec<_>>())?;
        (0..l.s).for_each(|h| out[j][h] = entries[h] - sent[j][h]);
    }
    Some(Committed(out))
}

/// The difference of the directions behind two leaves, if one mask hides both.
pub fn difference(one: &[Fp], other: &[Fp]) -> Vec<Fp> {
    let digit = |k: usize, t: usize| one[k * relation::NA + t] - other[k * relation::NA + t];
    (0..relation::NA).map(|t| (0..4).rev().fold(Fp::ZERO, |x, k| x * Fp::new(9) + digit(k, t))).collect()
}
