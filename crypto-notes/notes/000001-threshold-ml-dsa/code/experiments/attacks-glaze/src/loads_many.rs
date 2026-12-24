//! Many releases of one honest signer at 8 of 8 beside seven corrupt ones, for leaks that show in sums. Latent, score,
//! exponential, window, nonce, cells and response are those of the crate. Pool, steering and proofs are left out: a
//! challenge is a random admissible one, the corrupt signers add honest scores, and all attempts share one rotation,
//! which leaves the law of the latent as it is.
use crate::loads::{Ints, Shown, image_left, plus, release};
use crate::plain::{World, load};
use crate::roots::{C, ints_at_roots};
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::latent::{self, Toss};
use glaze::nonce::Samplers;
use glaze::params::{self, P, Row, UNITS_PER_LN2};
use glaze::ring::{Int, mul_sparse};
use glaze::rotation::Rotation;
use glaze::session::{self, Group, Key, Signer};
use glaze::{comb, fips, nonce, score, steer};
use glaze_proof::Fp;
use harness::seed::Seeds;
use mldsa::Poly;
use mldsa::ring::centre;
use mldsa::sample::challenge;
use std::sync::Arc;

/// The challenge, and nonce plus c times the share, where the second part holds up to the rounding of a cell.
pub type View = (Int, Ints);

/// A release as the coalition reads it, from the unmasked response, the cells and the image t of the honest share.
pub fn view(g: &Group, shown: &Shown, place: usize, z: &[Poly], t: &[Poly]) -> View {
    (shown.c, shown.lifted(g.public(), z, &shown.images(g, &[place]), (1, 1), t))
}

fn normal(d: &mut Draw) -> f64 {
    let (u, v) = ((d.u64() as f64 + 1.0) / 2f64.powi(64), d.u64() as f64 / 2f64.powi(64));
    (-2.0 * u.ln()).sqrt() * (std::f64::consts::TAU * v).cos()
}

/// A value of F_P as nats, with its sign.
pub fn nats(x: Fp) -> f64 {
    let x = x.to_u64() as i64 - if x.to_u64() > P / 2 { P as i64 } else { 0 };
    x as f64 * std::f64::consts::LN_2 / UNITS_PER_LN2 as f64
}

fn units(nats: f64) -> Fp {
    Fp::from_i64((nats * UNITS_PER_LN2 as f64 / std::f64::consts::LN_2) as i64)
}

/// The rule by which the coordinator names attempts. It reads E plus the honest score, in nats, which is the sent
/// score plus the shares of E that the coalition holds.
pub type Rule<'a> = &'a (dyn Fn(f64) -> bool + Sync);

fn one(g: &Group, k: &Key, t: &[Poly], rotation: &Rotation, rule: Rule, d: &mut Draw) -> Option<View> {
    let x = &g.derived();
    let (half, others) = (x.half_b2 as f64 / 2f64.powi(64), (g.row().signers - 1) as f64);
    let theirs = units((2.0 * half * others).sqrt() * normal(d) - half * others);
    let e = Fp::new(comb::exponential(d, g.row().chain, comb::far(x.level, x.window)));
    let named = |own: Fp| rule(nats(e + own)) && session::in_window(g, &[e, own, theirs]);
    // An attempt that no score within eight deviations would make pass is not drawn.
    if !(-80..=80).any(|step| named(units(step as f64 * (2.0 * half).sqrt() / 10.0))) {
        return None;
    }
    let mut ball = || challenge(x.format.set(), &[d.key(), [0; 32]].concat()).map(|v| centre(v) as i64);
    let c = std::iter::repeat_with(&mut ball).find(|c| steer::admissible(x.format, c))?;
    let fixed = latent::fix(d);
    let toss = Toss { shift: d.below(32) as usize, shift2: d.below(32) as usize };
    let drawn = latent::draw(d, &fixed, &toss, rotation);
    let (kc, _) = score::pad(&k.tested.kappa, &c, x.b)?;
    if !named(Fp::from_i64(score::dithered(d, score::padded(x, &kc, x.b, &drawn)))) {
        return None;
    }
    let y = nonce::build(d, g.samplers(), g.public(), &k.tested, &drawn.g[..256]);
    let shift: Ints = k.share[..5].iter().map(|s| mul_sparse(&c, s)).collect();
    let z: Vec<Poly> = plus(&shift, 1, &y.y).iter().map(fips::reduce).collect();
    let shown = Shown {
        c,
        content: Vec::new(),
        number: 0,
        z: Vec::new(),
        cells: vec![y.cells.clone()],
        signed: false,
    };
    Some(view(g, &shown, 0, &z, t))
}

/// So many releases of the signer with this group and key, whose share has the image t, and the count of attempts.
pub fn views(g: &Group, k: &Key, t: &[Poly], rule: Rule, count: usize, label: &str) -> (Vec<View>, usize) {
    let rotation = &Rotation::expand(&[1; 64], 0, 0);
    let part = |thread: u8| {
        let (mut d, mut tried) = (Draw::new("attacks-glaze/many", &[label.as_bytes(), &[thread]]), 0);
        let all = std::iter::repeat_with(|| (tried += 1, one(g, k, t, rotation, rule, &mut d)).1);
        (all.flatten().take(count / 8).collect::<Vec<_>>(), tried)
    };
    std::thread::scope(|scope| {
        let runs: Vec<_> = (0..8).map(|thread| scope.spawn(move || part(thread))).collect();
        let parts: Vec<_> = runs.into_iter().map(|run| run.join().expect("a thread ends")).collect();
        let tried = parts.iter().map(|p| p.1).sum();
        (parts.into_iter().flat_map(|p| p.0).collect(), tried)
    })
}

/// For a judge: the mean of the views along c x, as a multiple of c x, and its standard error. A sound test gives 0, and
/// no test gives 1. Attempts that are named for a low or a high score give larger multiples of either sign.
pub fn kept(g: &Group, views: &[View], x: &[Int]) -> (f64, f64) {
    let variance =
        |j: usize| if j < 5 { g.row().dev1 } else { g.row().dev2 }.pow(2) as f64 / g.row().signers as f64;
    let (mut along, mut length) = (0.0, 0.0);
    for (c, z) in views {
        for j in 0..11 {
            let cx = mul_sparse(c, &x[j]);
            along += (0..256).map(|i| (cx[i] * z[j][i]) as f64).sum::<f64>() / variance(j);
            length += cx.iter().map(|&v| (v * v) as f64).sum::<f64>() / variance(j);
        }
    }
    (along / length, length.powf(-0.5))
}

/// At each root, the line on which the views spread most, in units of the mean size of each polynomial.
pub struct Lines {
    sizes: [f64; 11],
    at: Vec<[C; 11]>,
}

impl Lines {
    /// The leading eigenvector of the second moments at each root.
    pub fn of(views: &[View]) -> Lines {
        let all: Vec<Vec<[C; 128]>> = views.iter().map(|v| v.1.iter().map(ints_at_roots).collect()).collect();
        let sizes = std::array::from_fn(|j| {
            let mut each: Vec<f64> = (0..128).map(|r| all.iter().map(|z| z[j][r].norm2()).sum()).collect();
            each.sort_by(f64::total_cmp);
            (each[64] / all.len() as f64).sqrt()
        });
        let line = |r: usize| {
            let mut m = [[C::default(); 11]; 11];
            for z in &all {
                let z: [C; 11] = std::array::from_fn(|j| z[j][r].scale(1.0 / sizes[j]));
                (0..121).for_each(|x| m[x / 11][x % 11] = m[x / 11][x % 11] + z[x / 11] * z[x % 11].conj());
            }
            let mut u = [C(1.0, 0.0); 11];
            for _ in 0..300 {
                let next: [C; 11] =
                    std::array::from_fn(|i| (0..11).fold(C::default(), |s, j| s + m[i][j] * u[j]));
                let size = next.iter().map(|x| x.norm2()).sum::<f64>().sqrt();
                u = next.map(|x| x.scale(1.0 / size));
            }
            u
        };
        Lines { sizes, at: (0..128).map(line).collect() }
    }

    /// For a judge: the count of roots at which the squared cosine between the line and x passes 0.9, on the
    /// polynomials from the given one on. A line at random gives a mean of one over their count.
    pub fn on(&self, x: &[Int], from: usize) -> usize {
        let x: Vec<[C; 128]> = x.iter().map(ints_at_roots).collect();
        let near = |r: &usize| {
            let v = |j: usize| x[j][*r].scale(1.0 / self.sizes[j]);
            let dot = (from..11).fold(C::default(), |s, j| s + v(j) * self.at[*r][j].conj());
            let size = |f: &dyn Fn(usize) -> C| (from..11).map(|j| f(j).norm2()).sum::<f64>();
            dot.norm2() > 0.9 * size(&v) * size(&|j| self.at[*r][j])
        };
        (0..128).filter(near).count()
    }
}

/// A dealt key at 8 of 8, in which party 0 is honest and the others are corrupt.
pub struct Eight {
    /// The group and the stores.
    pub w: World,
    /// The sum of the corrupt shares.
    pub own: Ints,
    /// The image of the honest share, which follows from t.
    pub t: Vec<Poly>,
}

impl Eight {
    /// Deals the key.
    pub fn new(label: &'static str) -> Eight {
        let w = World::dealt(8, Seeds::Fixed(label));
        let own = w.stores[1..].iter().fold(vec![[0; 256]; 11], |sum, k| plus(&sum, 1, &k.share));
        let t = image_left(w.group.public(), &own);
        Eight { w, own, t }
    }

    /// The stored key of the honest party.
    pub fn honest(&self) -> &Key {
        &self.w.stores[0]
    }

    /// A world on this group, and its signers: party 0 on the given key, and the others on their stores.
    pub fn signers(&self, group: &Arc<Group>, key: Key) -> (World, Vec<Signer>) {
        let others = self.w.stores[1..].iter().map(|k| load(group, k));
        let s = [key].into_iter().chain(others).map(|k| Signer::new(group.clone(), k)).collect();
        (World { group: group.clone(), stores: Vec::new(), set: self.w.set.clone(), seeds: self.w.seeds }, s)
    }

    /// The response of party 0, less the masks under the pair keys of the corrupt stores.
    pub fn bare(&self, shown: &Shown) -> Vec<Poly> {
        shown.bare(&self.w.set, &[0], &|me, other| Some(self.w.stores[other].pairs[me]))
    }

    /// A group on a row, with a change of its parts. Only the feature testing of glaze gives such writes.
    pub fn by_hand(&self, row: Row, change: &dyn Fn(&mut Group)) -> Arc<Group> {
        let (p, derived) = (self.w.group.public(), params::derive(&row));
        let t1: Ints = p.t1.iter().map(|x| x.map(i64::from)).collect();
        let public = Public::from_parts(row.format, p.rho, &t1, &p.t0);
        let true_row = params::row(8, 8).expect("a row");
        let made = glaze::dealer::group_plain(true_row, *self.w.group.proof(), public, None);
        let mut g = Arc::into_inner(made.expect("a group")).expect("one owner");
        let parts = g.parts();
        *parts.steering = steer::Table::new(parts.public, row.dev2, derived.cell);
        *parts.samplers = Samplers::new(&derived);
        (*parts.row, *parts.derived, *parts.per_block) = (row, derived, row.per_block);
        change(&mut g);
        Arc::new(g)
    }

    /// Sessions under an honest coordinator up to the first signature, or four releases.
    pub fn signs(&self, group: &Arc<Group>, key: Key, pool: u64) -> String {
        Eight::sign(self.signers(group, key), pool)
    }

    /// The same, with party 0 alone on this group.
    pub fn signs_alone(&self, group: &Arc<Group>, pool: u64) -> String {
        let (w, mut s) = self.signers(&self.w.group, load(group, self.honest()));
        s[0] = Signer::new(group.clone(), load(group, self.honest()));
        Eight::sign((w, s), pool)
    }

    fn sign((w, mut s): (World, Vec<Signer>), mut pool: u64) -> String {
        for _ in 0..4 {
            match release(&w, &mut s, &mut pool) {
                Ok(shown) if shown.signed => return "signs".into(),
                Ok(_) => {}
                Err(e) => return format!("a step refuses, {e:?}"),
            }
        }
        "releases with no signature".into()
    }

    /// What kept gives on so many views, in words.
    pub fn keeps(&self, g: &Group, key: &Key, rule: Rule, count: usize, label: &str) -> String {
        let (all, tried) = views(g, key, &self.t, rule, count, label);
        let (part, error) = kept(g, &all, &self.honest().share);
        format!("{count} releases of {tried} attempts lie at {part:.1} times c x (error {error:.1})")
    }

    /// The count of roots at which the first views show the line of the rest, for each count of views.
    pub fn lines(&self, g: &Group, key: &Key, counts: [usize; 2], from: usize, label: &str) -> String {
        let all = views(g, key, &self.t, &|_| true, counts[1], label).0;
        let [few, many] = counts.map(|n| Lines::of(&all[..n]).on(&self.honest().share, from));
        format!(
            "the line of the rest at {few} of 128 roots from {}, at {many} from {} releases",
            counts[0], counts[1]
        )
    }
}
