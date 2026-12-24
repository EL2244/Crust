//! Keys with every group of each size below m = N - T + 1, at sizes where a party holds too many pieces to keep (735,471
//! at 17 of 25), for crates that run a test of their own on the rests. A key is dealt in one place: its pieces and
//! noises come from one seed, and the shares and rests of the signer sets asked for are computed in one pass over the
//! pieces and one over the groups, without keeping either. It serves ML-DSA-65 and ML-DSA-87.
//!
//! Each piece, one for every set of m parties, has variance alpha rho^2 in each part. Each group of s parties, for s
//! from 1 to m - 1, has an estimate: the sum of the pieces that all its members hold, plus noise of variance v_s rho^2.
//! For a signer set S of size t that holds party i, i's share x splits each of its pieces evenly among the piece's
//! holders in S, and i's rest subtracts the least-squares prediction of x from i's own estimates. By symmetry that
//! prediction weighs an estimate by its size s and the number a of the other signers that it holds, so the weights
//! beta(s, a) solve a small system, which depends on t alone and is public. The rest subtracts, rounded, an integer
//! combination of the estimates alone.
//!
//! Draws, sums, tags and the working copy of the key's image are wiped when they are dropped, and the frames of partial and
//! finish when these end, as a best effort. The shares and rests in Dealt are plain values, which the caller wipes.
use crate::Abort;
use crate::Parties;
use crate::Party;
use crate::sets;
use crate::wipe::Wiped;
use gauss::Shape;
use mldsa::Poly;
use mldsa::Set;
use mldsa::Xof;
use mldsa::ring;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The fixed-point weights of one signer set size: (size, its weights by group size and a).
type ByS = (usize, Vec<(i64, i64, i64)>);

/// The weights are integers in units of 2^-BITS.
const BITS: u32 = 30;

/// The parameters of a key.
#[derive(Clone)]
pub struct Spec {
    /// 65 or 87, the parameter set of ML-DSA.
    pub set: u8,
    /// T, the signers of the key's own size.
    pub t: u16,
    /// N, the parties.
    pub n: u16,
    /// rho^2 of each part, as fractions (num, den), such as (7.2^2, 1.475^2) for ML-DSA-65. Deal does not test rho^2
    /// itself: the width of the hidden piece is the caller's duty.
    pub rho2: [(u64, u64); 2],
    /// alpha, the variance of a piece in units of rho^2, as a fraction.
    pub alpha: (u64, u64),
    /// For each group size s from 1 to m - 1, v_s, the variance of its noise in units of rho^2, as a fraction.
    pub noise: Vec<(u64, u64)>,
    /// With recentring, the variance of the noise that the dealer draws once and adds to u_0, in units of rho^2 (100 in
    /// Glaze). Then u_0 is the sum of all pieces plus that noise, the key is the sum of all pieces less u_0, u_0 is
    /// public, and the rests read u_0 as one more estimate.
    pub recentre: Option<(u64, u64)>,
}

/// A party, its signer set, its scaled share, its scaled rest and the scale D.
pub type Rest = (Party, Parties, Vec<[i64; 256]>, Vec<[i64; 256]>, i64);

impl Spec {
    /// The digest of every number of the spec, which every stream of deal hashes, so that one seed under other numbers
    /// gives another key.
    pub(crate) fn digest(&self) -> [u8; 64] {
        let mut x = Xof::labelled(b"rime-wider/big-spec").with(&[self.set]);
        x = x.with(&self.t.to_le_bytes()).with(&self.n.to_le_bytes());
        let mut put = |v: (u64, u64)| {
            x.absorb(&v.0.to_le_bytes());
            x.absorb(&v.1.to_le_bytes());
        };
        put(self.rho2[0]);
        put(self.rho2[1]);
        put(self.alpha);
        for &v in &self.noise {
            put(v);
        }
        put(self.recentre.unwrap_or((0, 0)));
        x.digest64()
    }

    /// The budget 1/alpha + sum over s of C(m, s)/v_s, plus 1/r_0 with recentring, since the public u_0 is one more
    /// estimate of the hidden piece. A key keeps the hidden piece at rho^2 only if it is at most 1.
    pub fn budget(&self) -> f64 {
        let fr = |x: (u64, u64)| x.0 as f64 / x.1 as f64;
        let m = i64::from(self.n) - i64::from(self.t) + 1;
        let mut b = 1.0 / fr(self.alpha);
        for (s, &v) in self.noise.iter().enumerate() {
            b += choose(m, s as i64 + 1) / fr(v);
        }
        if let Some(r) = self.recentre {
            b += 1.0 / fr(r);
        }
        b
    }

    /// The budget of the variances that are drawn in one part, in units of rho^2.
    fn drawn_budget(&self, part: usize) -> f64 {
        let (num, den) = self.rho2[part];
        let mut spec = self.clone();
        spec.alpha = drawn(self, self.alpha, part);
        spec.noise = self.noise.iter().map(|&v| drawn(self, v, part)).collect();
        spec.recentre = self.recentre.map(|r| drawn_u0(self, r, part));
        spec.budget() * (num as f64 / den as f64)
    }
}

/// A dealt key, and the shares and rests that were asked for.
pub struct Dealt {
    /// The seed of the matrix, t1 and t0 of the key's image t = 2^13 t1 + t0.
    pub rho: [u8; 32],
    /// t1, k polynomials.
    pub t1: Vec<[i64; 256]>,
    /// t0, k polynomials.
    pub t0: Vec<[i64; 256]>,
    /// For each party and signer set asked for: the party, the set, the scaled share, the scaled rest, and the scale
    /// D. The share is shat / D and the rest rest / D, in l + k polynomials.
    pub rests: Vec<Rest>,
    /// For each signer set size asked for, the variance of a rest in units of rho^2 that the weights leave, in each
    /// part, from the model.
    pub variance: Vec<(usize, f64)>,
    /// With recentring, u_0 in l + k polynomials, which a coordinator takes off as c u_0 from the summed response;
    /// else empty.
    pub u0: Vec<[i64; 256]>,
}

/// C(n, k) as a float, exact below 2^53.
fn choose(n: i64, k: i64) -> f64 {
    if k < 0 || k > n {
        return 0.0;
    }
    let mut out = 1.0;
    for j in 0..k {
        out = out * (n - j) as f64 / (j + 1) as f64;
    }
    out
}

/// The least common multiple of 1 to m.
fn lcm(m: i64) -> i64 {
    let gcd = |mut a: i64, mut b: i64| {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    };
    (1..m + 1).fold(1, |l, k| l / gcd(l, k) * k)
}

/// The types (s, a) of the estimates of party i for a set of size t: a group of s parties that holds i and a further
/// members of the set. It lists those that exist.
fn types(n: i64, t: i64, m: i64) -> Vec<(i64, i64)> {
    let (p, q) = (t - 1, n - t);
    let mut out = Vec::new();
    for s in 1..m {
        for a in 0..s {
            if a <= p && s - 1 - a <= q {
                out.push((s, a));
            }
        }
    }
    out
}

/// The least-squares weights beta(s, a), and the rest's variance, in units of rho^2 (alpha for a piece, v_s for the
/// noise of a group of size s), for a set of size t.
/// With recentring of the dealer's noise r0, the last weight, of type (0, 0), is that of u_0.
pub fn weights(
    n: u16,
    t_key: u16,
    t: u16,
    alpha: f64,
    noise: &[f64],
    recentre: Option<f64>,
) -> (Vec<(i64, i64, f64)>, f64) {
    // A list shorter than m - 1 sizes reads the missing sizes as groups with no estimate: noise of infinite variance,
    // whose weights come out 0.
    let mut padded = noise.to_vec();
    padded.resize(usize::from(n - t_key).max(noise.len()), f64::INFINITY);
    let noise = &padded[..];
    let (n, t, m) = (i64::from(n), i64::from(t), i64::from(n) - i64::from(t_key) + 1);
    let (p, q) = (t - 1, n - t);
    let mut ty = types(n, t, m);
    if recentre.is_some() {
        ty.push((0, 0));
    }
    let d = ty.len();
    // Var of the share, and its covariance with each sum of estimates of one type.
    let c = |k: i64| 1.0 / k as f64;
    let mut var_x = 0.0;
    for e in 0..m {
        // A piece holds i, e further signers and m - 1 - e others.
        var_x += alpha * choose(p, e) * choose(q, m - 1 - e) * c(1 + e) * c(1 + e);
    }
    let mut cov_x = vec![0.0; d];
    let mut cov = vec![0.0; d * d];
    // u_0, of type (0, 0), holds every piece once: it covaries with the share through every piece that i holds,
    // and with an estimate through every piece that the group holds.
    let all_pieces = choose(n, m);
    for x in 0..d {
        let (s, a) = ty[x];
        if s == 0 {
            for e in 0..m {
                cov_x[x] += alpha * choose(p, e) * choose(q, m - 1 - e) * c(1 + e);
            }
            for y in 0..d {
                let (s2, a2) = ty[y];
                cov[x * d + y] = if s2 == 0 {
                    alpha * all_pieces + recentre.unwrap_or(0.0)
                } else {
                    alpha * choose(p, a2) * choose(q, s2 - 1 - a2) * choose(n - s2, m - s2)
                };
            }
            continue;
        }
        let b = s - 1 - a;
        for e in 0..m - s + 1 {
            let extra = choose(p - a, e) * choose(q - b, m - s - e);
            cov_x[x] += alpha * choose(p, a) * choose(q, b) * extra * c(1 + a + e);
        }
        for y in 0..d {
            let (s2, a2) = ty[y];
            if s2 == 0 {
                cov[x * d + y] = alpha * choose(p, a) * choose(q, b) * choose(n - s, m - s);
                continue;
            }
            let b2 = s2 - 1 - a2;
            let mut sum = 0.0;
            for u in 0..a.min(a2) + 1 {
                for w in 0..b.min(b2) + 1 {
                    let pairs = choose(p, a)
                        * choose(a, u)
                        * choose(p - a, a2 - u)
                        * choose(q, b)
                        * choose(b, w)
                        * choose(q - b, b2 - w);
                    let z = 1 + a + a2 - u + b + b2 - w;
                    sum += pairs * choose(n - z, m - z);
                }
            }
            cov[x * d + y] = alpha * sum;
        }
        cov[x * d + x] += noise[(s - 1) as usize] * choose(p, a) * choose(q, b);
    }
    // Solve cov beta = cov_x by Cholesky, in place.
    let mut l = cov.clone();
    for j in 0..d {
        let mut v = l[j * d + j];
        for k in 0..j {
            v -= l[j * d + k] * l[j * d + k];
        }
        let v = v.sqrt();
        l[j * d + j] = v;
        for i in j + 1..d {
            let mut s = l[i * d + j];
            for k in 0..j {
                s -= l[i * d + k] * l[j * d + k];
            }
            l[i * d + j] = s / v;
        }
    }
    let mut beta = cov_x.clone();
    for i in 0..d {
        for k in 0..i {
            beta[i] -= l[i * d + k] * beta[k];
        }
        beta[i] /= l[i * d + i];
    }
    for step in 0..d {
        let i = d - 1 - step;
        for k in i + 1..d {
            beta[i] -= l[k * d + i] * beta[k];
        }
        beta[i] /= l[i * d + i];
    }
    let explained: f64 = (0..d).map(|x| beta[x] * cov_x[x]).sum();
    (ty.iter().zip(&beta).map(|(&(s, a), &b)| (s, a, b)).collect(), var_x - explained)
}

fn lk(set: u8) -> (usize, usize, Set) {
    if set == 87 { (7, 8, Set::MlDsa87) } else { (5, 6, Set::MlDsa65) }
}

/// The key of every stream of a deal: the seed under the spec's digest.
pub(crate) fn stream_key(spec: &Spec, seed: &[u8; 64]) -> [u8; 64] {
    Xof::labelled(b"rime-wider/big-streams").with(seed).with(&spec.digest()).digest64()
}

/// Room for one draw at a time.
pub(crate) struct Room {
    blocks: Vec<[u8; 136]>,
    out: Vec<[i32; 256]>,
}

impl Drop for Room {
    fn drop(&mut self) {
        self.blocks.zeroize();
        self.out.zeroize();
    }
}

impl Room {
    /// Room for draws of count polynomials from at most this many blocks.
    pub(crate) fn new(blocks: usize, count: usize) -> Self {
        Self { blocks: vec![[0; 136]; blocks], out: vec![[0; 256]; count] }
    }

    /// Draws once, and says whether the draw is good.
    fn fill(&mut self, shape: &Shape, key: &[u8; 64], label: &[u8], mask: u64) -> bool {
        let mut stream =
            Xof::labelled(b"rime-wider/big").with(key).with(label).with(&mask.to_le_bytes()).finish();
        let blocks = &mut self.blocks[..shape.blocks()];
        for b in blocks.iter_mut() {
            stream.squeeze(b);
        }
        let split = if self.out.len() == 15 { 7 } else { 5 };
        let (one, two) = self.out.split_at_mut(split);
        ct::open(shape.sample(blocks, one, two))
    }

    /// A holder set's piece or a group's noise, as deal draws them under the stream key. A draw that fails, with
    /// chance under 2^-119, is drawn once more under the mask with its top bit set; a second failure aborts.
    pub(crate) fn draw(&mut self, shape: &Shape, key: &[u8; 64], label: &[u8], mask: u64) -> &[[i32; 256]] {
        if !self.fill(shape, key, label, mask) {
            let again = mask >> 63 == 0 && self.fill(shape, key, label, mask ^ (1 << 63));
            assert!(again, "two draws of one sample failed");
        }
        &self.out
    }
}

/// The variance at which a value of variance x rho^2 is drawn in one part, rounded to the nearest 2^-16.
fn drawn(spec: &Spec, x: (u64, u64), part: usize) -> (u64, u64) {
    let fr = |x: (u64, u64)| x.0 as f64 / x.1 as f64;
    ((fr(x) * fr(spec.rho2[part]) * 65536.0).round() as u64, 65536)
}

/// The variance of the noise in u_0 in one part: m times the multiple of 2^-16 nearest to r rho^2 / m, the variance of
/// m noises of key generation.
pub(crate) fn drawn_u0(spec: &Spec, r: (u64, u64), part: usize) -> (u64, u64) {
    let fr = |x: (u64, u64)| x.0 as f64 / x.1 as f64;
    let m = u64::from(spec.n - spec.t + 1);
    (m * (fr(r) * fr(spec.rho2[part]) * 65536.0 / m as f64).round() as u64, 65536)
}

/// The shape of a value of variance x rho^2.
fn shape(spec: &Spec, x: (u64, u64)) -> Shape {
    let (l, k, _) = lk(spec.set);
    Shape::new(drawn(spec, x, 0), drawn(spec, x, 1), l, k)
}

/// The shape of a piece, and of the noise of each group size.
pub(crate) fn shapes(spec: &Spec) -> (Shape, Vec<Shape>) {
    (shape(spec, spec.alpha), spec.noise.iter().map(|&v| shape(spec, v)).collect())
}

/// The class sums of each asked party's pieces by their holders in its set, its weighed noises, and the sum of the
/// pieces.
struct Sums {
    classes: Vec<Vec<i64>>,
    estimate: Vec<Vec<i128>>,
    key: Vec<i64>,
}

impl Drop for Sums {
    fn drop(&mut self) {
        self.classes.zeroize();
        self.estimate.zeroize();
        self.key.zeroize();
    }
}

impl Sums {
    fn zero(asked: usize, cls: usize, coef: usize) -> Self {
        let (classes, estimate) = (vec![vec![0; cls * coef]; asked], vec![vec![0; coef]; asked]);
        Self { classes, estimate, key: vec![0; coef] }
    }
}

/// The sums that a share of the work gives, over the pieces and the groups whose places are from, from + step, and so
/// on. Shares of the work with from = 0 to step - 1 cover all, so a caller may run them side by side.
pub struct Partial {
    /// The digest of the spec, the seed and the list that the share was made for.
    tag: Wiped<[u8; 64]>,
    from: usize,
    step: usize,
    sums: Sums,
}

/// Deals a key from 64 bytes, and gives the shares and rests of each listed party in each listed set that holds it.
pub fn deal(spec: &Spec, seed: &[u8; 64], asked: &[(Party, Parties)]) -> Result<Dealt, Abort> {
    let one = partial(spec, seed, asked, 0, 1)?;
    finish(spec, seed, asked, vec![one])
}

/// One share of the work of deal: the pieces and the groups whose places are from, from + step, and so on.
pub fn partial(
    spec: &Spec,
    seed: &[u8; 64],
    asked: &[(Party, Parties)],
    from: usize,
    step: usize,
) -> Result<Partial, Abort> {
    ct::wiped!(crate::STACK, { work(spec, seed, asked, from, step) })
}

/// The body of partial.
fn work(
    spec: &Spec,
    seed: &[u8; 64],
    asked: &[(Party, Parties)],
    from: usize,
    step: usize,
) -> Result<Partial, Abort> {
    check(spec, asked)?;
    let (n, m) = (spec.n, spec.n - spec.t + 1);
    let (l, k, _) = lk(spec.set);
    let (piece_shape, noise_shapes) = shapes(spec);
    let streams = stream_key(spec, seed);
    let beta = weight_table(spec, asked);
    let cls = usize::from(m);
    let coef = 256 * (l + k);
    let mut groups = Vec::new();
    for size in 1..m {
        for g in sets::all(n, size) {
            if asked.iter().any(|&(i, _)| sets::has(g, i)) {
                groups.push(g);
            }
        }
    }
    let mut sums = Sums::zero(asked.len(), cls, coef);
    let Sums { classes, estimate, key } = &mut sums;
    let blocks = noise_shapes.iter().fold(piece_shape.blocks(), |most, x| most.max(x.blocks()));
    let mut room = Room::new(blocks, l + k);
    for &u in sets::all(n, m).iter().skip(from).step_by(step.max(1)) {
        let piece = room.draw(&piece_shape, &streams, b"piece", u);
        for c in 0..coef {
            key[c] += i64::from(piece[c / 256][c % 256]);
        }
        for (x, &(i, s)) in asked.iter().enumerate() {
            if sets::has(u, i) {
                let at = (sets::size(u & s) - 1) * coef;
                for c in 0..coef {
                    classes[x][at + c] += i64::from(piece[c / 256][c % 256]);
                }
            }
        }
    }
    // Each group adds its noise, weighed, to its members' estimates.
    for &g in groups.iter().skip(from).step_by(step.max(1)) {
        let size = sets::size(g);
        let zeta = room.draw(&noise_shapes[size - 1], &streams, b"noise", g);
        for (x, &(i, s)) in asked.iter().enumerate() {
            if sets::has(g, i) {
                let a = sets::size(g & s) as i64 - 1;
                let w = i128::from(beta(sets::size(s), size as i64, a));
                for c in 0..coef {
                    estimate[x][c] += w * i128::from(zeta[c / 256][c % 256]);
                }
            }
        }
    }
    Ok(Partial { tag: tag(spec, seed, asked), from, step: step.max(1), sums })
}

/// The digest of a spec, a seed and a list of asked parties and sets, which each share of the work carries.
fn tag(spec: &Spec, seed: &[u8; 64], asked: &[(Party, Parties)]) -> Wiped<[u8; 64]> {
    let mut x = Xof::labelled(b"rime-wider/big-share").with(&stream_key(spec, seed));
    for &(i, s) in asked {
        x = x.with(&i.to_le_bytes()).with(&s.to_le_bytes());
    }
    let mut out = Wiped::new([0; 64]);
    x.finish().squeeze(&mut out.0[..]);
    out
}

/// Refuses a spec or a list of asked parties and sets that deal cannot serve.
fn check(spec: &Spec, asked: &[(Party, Parties)]) -> Result<(), Abort> {
    let (n, t) = (spec.n, spec.t);
    if spec.set != 65 && spec.set != 87 || t < 2 || t > n || n > 63 {
        return Err(Abort::Refused);
    }
    let m = n - t + 1;
    if spec.noise.len() != usize::from(m - 1) {
        return Err(Abort::Refused);
    }
    // Every variance lies in the sampler's range: from 1/4, to 496 times 4^12 in the first part and 496 times 4^10 (ten
    // levels) in the second.
    let fr = |x: (u64, u64)| if x.1 == 0 { f64::NAN } else { x.0 as f64 / x.1 as f64 };
    let mut all = vec![spec.alpha];
    all.extend(spec.noise.iter().copied());
    all.extend(spec.recentre);
    for part in 0..2 {
        let top = if part == 0 { 496.0 * 4f64.powi(12) } else { 496.0 * 4f64.powi(10) };
        for &v in &all {
            // A NaN, from a zero denominator, lies in no range.
            let w = fr(v) * fr(spec.rho2[part]);
            if !(0.25..=top).contains(&w) {
                return Err(Abort::Refused);
            }
        }
        // The rounding of the noise in u_0 can leave the range at its ends.
        if spec.recentre.is_some_and(|r| !(0.25..=top).contains(&fr(drawn_u0(spec, r, part)))) {
            return Err(Abort::Refused);
        }
    }
    // The budget keeps the hidden piece at rho^2 (Lemma 1's condition, with u_0 when recentred), with 1e-9 of slack.
    // Draws round each variance, so the budget is also tested on the variances that are drawn, in each part.
    for budget in [spec.budget(), spec.drawn_budget(0), spec.drawn_budget(1)] {
        if budget.is_nan() || budget > 1.0 + 1e-9 {
            return Err(Abort::Refused);
        }
    }
    for &(i, s) in asked {
        if !sets::has(s, i) || sets::size(s) < usize::from(t) || s >> n != 0 {
            return Err(Abort::Refused);
        }
    }
    Ok(())
}

/// The weights for each set size asked for, in units of 2^-BITS, as a function of (set size, group size, a).
fn weight_table(spec: &Spec, asked: &[(Party, Parties)]) -> impl Fn(usize, i64, i64) -> i64 {
    let fr = |x: (u64, u64)| x.0 as f64 / x.1 as f64;
    let noise: Vec<f64> = spec.noise.iter().map(|&v| fr(v)).collect();
    let mut by_size: Vec<ByS> = Vec::new();
    for &(_, s) in asked {
        let size = sets::size(s);
        if !by_size.iter().any(|x| x.0 == size) {
            let (w, _) = weights(spec.n, spec.t, size as u16, fr(spec.alpha), &noise, spec.recentre.map(fr));
            let fixed =
                w.iter().map(|&(s, a, b)| (s, a, (b * (1u64 << BITS) as f64).round() as i64)).collect();
            by_size.push((size, fixed));
        }
    }
    move |size: usize, s: i64, a: i64| -> i64 {
        let w = &by_size.iter().find(|x| x.0 == size).unwrap().1;
        w.iter().find(|x| x.0 == s && x.1 == a).map(|x| x.2).unwrap_or(0)
    }
}

/// Adds the shares of the work, and gives the key, its u_0 if recentred, and the shares and rests.
pub fn finish(
    spec: &Spec,
    seed: &[u8; 64],
    asked: &[(Party, Parties)],
    parts: Vec<Partial>,
) -> Result<Dealt, Abort> {
    ct::wiped!(crate::STACK, { add(spec, seed, asked, parts) })
}

/// The body of finish.
fn add(
    spec: &Spec,
    seed: &[u8; 64],
    asked: &[(Party, Parties)],
    parts: Vec<Partial>,
) -> Result<Dealt, Abort> {
    check(spec, asked)?;
    let (n, t) = (spec.n, spec.t);
    let m = n - t + 1;
    let (l, k, set) = lk(spec.set);
    let fr = |x: (u64, u64)| x.0 as f64 / x.1 as f64;
    // The weights for each set size asked for, in units of 2^-BITS.
    let noise: Vec<f64> = spec.noise.iter().map(|&v| fr(v)).collect();
    let mut by_size = Vec::new();
    let mut report = Vec::new();
    for &(_, s) in asked {
        let size = sets::size(s);
        if !by_size.iter().any(|x: &(usize, Vec<(i64, i64, i64)>)| x.0 == size) {
            let (w, v) = weights(n, t, size as u16, fr(spec.alpha), &noise, spec.recentre.map(fr));
            let fixed =
                w.iter().map(|&(s, a, b)| (s, a, (b * (1u64 << BITS) as f64).round() as i64)).collect();
            by_size.push((size, fixed));
            report.push((size, v));
        }
    }
    let beta = |size: usize, s: i64, a: i64| -> i64 {
        let w = &by_size.iter().find(|x| x.0 == size).unwrap().1;
        w.iter().find(|x| x.0 == s && x.1 == a).map(|x| x.2).unwrap_or(0)
    };
    let cls = usize::from(m);
    let coef = 256 * (l + k);
    let mut sums = Sums::zero(asked.len(), cls, coef);
    let Sums { classes, estimate, key } = &mut sums;
    // The shares of the work must be those of one step, each once.
    let step = parts.first().map_or(0, |p| p.step);
    let mut seen = vec![false; step];
    let own = tag(spec, seed, asked);
    for p in &parts {
        if !crate::wipe::same(&p.tag.0[..], &own.0[..]) || p.step != step || p.from >= step || seen[p.from] {
            return Err(Abort::Refused);
        }
        seen[p.from] = true;
    }
    if step == 0 || seen.iter().any(|s| !s) {
        return Err(Abort::Refused);
    }
    for Partial { sums: p, .. } in parts {
        if p.key.len() != coef || p.classes.len() != asked.len() {
            return Err(Abort::Refused);
        }
        for x in 0..asked.len() {
            for j in 0..cls * coef {
                classes[x][j] += p.classes[x][j];
            }
            for j in 0..coef {
                estimate[x][j] += p.estimate[x][j];
            }
        }
        for j in 0..coef {
            key[j] += p.key[j];
        }
    }
    // With recentring, u_0 is the sum of all pieces plus the dealer's noise, and the key is the pieces' sum less u_0.
    let mut u0 = Vec::new();
    if let Some(r) = spec.recentre {
        let shape = Shape::new(drawn_u0(spec, r, 0), drawn_u0(spec, r, 1), l, k);
        let mut room = Room::new(shape.blocks(), l + k);
        let nu = room.draw(&shape, &stream_key(spec, seed), b"recentre", 0);
        u0 = vec![[0i64; 256]; l + k];
        for c in 0..coef {
            u0[c / 256][c % 256] = key[c] + i64::from(nu[c / 256][c % 256]);
            key[c] -= u0[c / 256][c % 256];
        }
    }
    // Shares and rests: a piece that k signers hold weighs L / k in the share, and omega_k in the estimate.
    let mut rests = Vec::new();
    for (x, &(i, s)) in asked.iter().enumerate() {
        let size = sets::size(s) as i64;
        let d = lcm(i64::from(m).min(size));
        let p = size - 1;
        let mut shat = vec![[0i64; 256]; l + k];
        let mut rest = vec![[0i64; 256]; l + k];
        let mut omega = vec![0i128; cls];
        for kk in 1..cls + 1 {
            let kk = kk as i64;
            let mut w = 0i128;
            for sz in 1..i64::from(m) {
                for a in 0..sz {
                    let count = choose(kk - 1, a) * choose(i64::from(m) - kk, sz - 1 - a);
                    if count > 0.0 && a <= p {
                        w += i128::from(beta(size as usize, sz, a)) * count as i128;
                    }
                }
            }
            omega[(kk - 1) as usize] = w;
        }
        let beta0 = i128::from(beta(size as usize, 0, 0));
        for c in 0..coef {
            let mut share = 0i64;
            let mut acc = estimate[x][c];
            if !u0.is_empty() {
                acc += beta0 * i128::from(u0[c / 256][c % 256]);
            }
            for kk in 1..cls + 1 {
                let sum = classes[x][(kk - 1) * coef + c];
                share += d / kk as i64 * sum;
                acc += omega[kk - 1] * i128::from(sum);
            }
            let mean = (i128::from(d) * acc + (1i128 << (BITS - 1))) >> BITS;
            shat[c / 256][c % 256] = share;
            rest[c / 256][c % 256] = share - mean as i64;
        }
        rests.push((i, s, shat, rest, d));
    }
    // The key's image and its public parts.
    let mut rho = [0u8; 32];
    Xof::labelled(b"rime-wider/big-rho").with(&stream_key(spec, seed)).finish().squeeze(&mut rho);
    ct::open_slice(&rho);
    let a = mldsa::sample::expand_a(set, &rho);
    let mut lifted = Zeroizing::new(vec![[0u32; 256]; l + k]);
    for c in 0..coef {
        lifted[c / 256][c % 256] = ring::reduce_signed(key[c]);
    }
    let mut image = Zeroizing::new(vec![[0u32; 256]; k]);
    a.times(&lifted[..l], &mut image);
    let (mut t1, mut t0) = (vec![[0i64; 256]; k], vec![[0i64; 256]; k]);
    for r in 0..k {
        ring::add_assign(&mut image[r], &lifted[l + r]);
        let (high, low): (Poly, [i32; 256]) = mldsa::round::power2rounds(&image[r]);
        t1[r] = high.map(i64::from);
        t0[r] = low.map(i64::from);
    }
    Ok(Dealt { rho, t1, t0, rests, variance: report, u0 })
}
