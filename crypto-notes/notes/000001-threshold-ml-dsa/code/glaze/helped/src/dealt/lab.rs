//! Cheating signers and dropped rules on dealt masks, for tests of soundness. Nothing here runs in fixed time.
use super::attempt::Fixed;
use super::attempt::Twist;
use super::fp::Ext;
use super::fp::Fp;
use super::link;
use super::relation;
use super::relation::Body;
use super::relation::Numbers;
use super::relation::Statement;
use super::relation::Witness;
use super::relation::at;
pub use super::relation::lab::Dropped;
pub use super::relation::rule;
use crate::Abort;
use glaze::draw::Draw;
use glaze::latent::Latent;
use pingo::lab::best;
use pingo::latent;
use pingo::latent::rotation;
use pingo::params::DIM;
use zeroize::Zeroizing;

/// A false score. The numbers are steps of the grid, unless a line says otherwise.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Lie {
    /// The signer is honest.
    #[default]
    None,
    /// It adds this to its score, and keeps all entries that it can.
    Shift(i64),
    /// The same, with a top part of the product that fits the score.
    Product(i64),
    /// The same, where the middle part of the product takes the change back.
    Middle(i64),
    /// The same, where the low part takes it back.
    Low(i64),
    /// It adds this to its score, and a carry that is no bit takes it back.
    Carry(i64),
    /// The same by a fault, after which it proves as an honest signer does.
    Slip(i64),
    /// It commits to this multiple of its direction.
    Stretch(i64),
    /// It claims the top shell and the radius 24.
    TopShell,
    /// The same, with wraps that are no bits and make both limbs zero.
    Wraps,
    /// It claims this radius.
    Radius(i64),
    /// It takes the pad with the other sign.
    PadSign,
    /// It takes twice the pad.
    PadTwice,
    /// It picks its direction after the toss and the challenge.
    LateDirection,
    /// It deals the twins of all blocks modulo p with these bits flipped, and proves under the mask that they give.
    Twins(u16),
    /// The same, with the parities of the link taken from the bits in the binary field.
    Parities(u16),
    /// It sends chi with these bits flipped, and proves under the mask that this gives.
    Chi(u16),
}

/// How a signer departs from the protocol.
#[derive(Clone, Default)]
pub struct Cheat {
    /// Its false score.
    pub lie: Lie,
    /// The rules of the relation that it leaves out, as prover and as checker.
    pub off: Dropped,
    /// It does not test paths.
    pub no_paths: bool,
    /// It leaves the pool values out of the check.
    pub no_link: bool,
    /// It leaves the check in the binary field out.
    pub no_second_lock: bool,
    /// It hashes this set into each content, in place of the approvers that it was shown.
    pub named: Option<u64>,
    /// It reads a void rotation for this block, attempt and party.
    pub void: Option<(usize, usize, usize)>,
    /// For each attempt with a pick, the sent score less the true one.
    pub gains: Vec<i64>,
}

/// (kappa c, pad), with the pad times a factor.
fn padded(n: &Numbers, kappa: &[i64; 256], c: &[i64; 256], times: i64) -> Vec<i64> {
    let mut k = glaze::ring::mul_sparse(c, kappa).to_vec();
    k.push(times * (n.b * n.b - k.iter().map(|v| v * v).sum::<i64>()).isqrt());
    k
}

/// The product plus 2^35.
fn product(k: &[i64], matrix: &[i32], a: &[i64]) -> i128 {
    let row = |i: usize| (0..DIM).map(|j| matrix[i * DIM + j] as i128 * a[j] as i128).sum::<i128>();
    (0..DIM).map(|i| k[i] as i128 * row(i)).sum::<i128>() + (1 << 35)
}

/// Writes the roots number g for 4 v + 1, or those of 1 if v is out of range.
fn roots(x: &mut [Fp], g: usize, v: i128) {
    let n = if (0..1 << 44).contains(&v) { 4 * v as u64 + 1 } else { 1 };
    let two = |m: u64| (0..=m.isqrt()).map(|u| (u, (m - u * u).isqrt())).find(|(u, w)| u * u + w * w == m);
    let y =
        (0..=n.isqrt()).rev().find_map(|y| two(n - y * y).map(|(u, w)| [y, u, w])).expect("three squares");
    (0..3).for_each(|i| x[at::ROOTS + 3 * g + i] = Fp::small(y[i]));
}

/// Writes the three parts of a product and the roots that read them.
fn split(n: &Numbers, score: i64, parts: [i128; 3], x: &mut [Fp]) {
    (0..3).for_each(|i| x[at::PRODUCT + i] = Fp::signed(parts[i]));
    let gap = ((score as i128) << 25) + n.half as i128 + x[at::RADIUS].centred() * parts[0];
    roots(x, 6, parts[1].saturating_mul((1 << 17) - 1 - parts[1]));
    roots(x, 7, n.theta as i128 - gap);
    roots(x, 8, n.theta as i128 + gap);
}

fn whole(half: &[i64; 128]) -> [i64; 256] {
    core::array::from_fn(|i| {
        if i < 128 {
            half[i]
        } else if i > 128 {
            -half[256 - i]
        } else {
            0
        }
    })
}

/// Words that give long normal vectors.
struct Long(u64);

impl rotation::Source for Long {
    fn fill(&mut self, out: &mut [u64; rotation::CHUNK]) {
        for pair in out.chunks_mut(2) {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            pair.copy_from_slice(&[1 << 60, self.0]);
        }
    }
}

impl Cheat {
    pub(crate) fn twist(&self, mut t: Twist, at: (usize, usize, usize)) -> Twist {
        if self.void == Some(at) {
            t.rotation.rotation = rotation::Rotation::read(&mut rotation::Pairs::new(Long(0)));
        }
        t
    }

    pub(crate) fn before_toss(&self, all: &mut [Fixed]) {
        if let Lie::Stretch(times) = self.lie {
            all.iter_mut().flat_map(|f| &mut f.base.a).for_each(|x| *x *= times);
        }
    }

    pub(crate) fn twins(&self, bits: &[u8]) -> Zeroizing<Vec<u8>> {
        let (blocks, flip) = (bits.len() - link::TESTS, self.flips().0);
        let one = |(i, &x): (usize, &u8)| x ^ (i < blocks && (flip >> (i % 13)) & 1 == 1) as u8;
        Zeroizing::new(bits.iter().enumerate().map(one).collect())
    }

    /// The body of its link in place of the one on its twins modulo p, if it lies in the parities.
    pub(crate) fn link(
        &self,
        st: link::Statement,
        (kappa, bits): (&[i64; 128], &[u8]),
        zero: &[Fp],
        d: &mut Draw,
        body: Vec<u8>,
    ) -> Result<Vec<u8>, Abort> {
        let Lie::Parities(_) = self.lie else { return Ok(body) };
        let twins: Vec<Fp> = self.twins(bits).iter().map(|&x| Fp::small(x as u64)).collect();
        let (parities, halves) = link::lab::split(st, bits);
        link::lab::prove(st, kappa, &twins, (&parities, &halves), zero, d, Default::default())
    }

    /// The bits that it flips in its twins and in chi.
    fn flips(&self) -> (u16, u16) {
        match self.lie {
            Lie::Twins(x) | Lie::Parities(x) => (x, 0),
            Lie::Chi(x) => (0, x),
            _ => (0, 0),
        }
    }

    fn pad(&self) -> i64 {
        match self.lie {
            Lie::PadSign => -1,
            Lie::PadTwice => 2,
            _ => 1,
        }
    }

    fn claimed(&self, shell: usize, radius: i64) -> (usize, i64) {
        match self.lie {
            Lie::TopShell | Lie::Wraps => (15, 24 << 12),
            Lie::Radius(r) => (shell, r << 12),
            _ => (shell, radius),
        }
    }

    /// The score that it sends in place of the true one. It may change the direction.
    pub(crate) fn score(
        &mut self,
        n: &Numbers,
        (kappa, c): (&[i64; 256], &[i64; 256]),
        matrix: &dyn Fn() -> Vec<i32>,
        (f, l): (&mut Fixed, &Latent),
        (score, mask): (i64, u16),
    ) -> i64 {
        let sent = match self.lie {
            Lie::None => score,
            Lie::Shift(s) | Lie::Product(s) | Lie::Middle(s) | Lie::Low(s) => score + s,
            Lie::Carry(s) | Lie::Slip(s) => score + s,
            Lie::Twins(x) | Lie::Parities(x) | Lie::Chi(x) => score + mask as i64 - (mask ^ x) as i64,
            _ => {
                let (matrix, k) = (matrix(), padded(n, kappa, c, self.pad()));
                if self.lie == Lie::LateDirection {
                    f.base.a = best(&k, &matrix);
                }
                let radius = self.claimed(l.shell, latent::radius(l)).1 as i128;
                let psi = product(&k, &matrix, &f.base.a) >> 36;
                ((-(n.half as i128) - radius * psi + (1 << 24)) >> 25) as i64
            }
        };
        self.gains.push(sent - score);
        sent
    }

    /// The mask, the twins and chi on which it proves.
    pub(crate) fn bits(&self, mask: u16, twins: u16, chi: u16) -> (u16, u16, u16) {
        let (one, two) = self.flips();
        (mask ^ one ^ two, twins ^ one, chi ^ two)
    }

    /// The entries on which it proves.
    fn entries(&self, n: &Numbers, st: Statement, w: Witness) -> Vec<Fp> {
        let (shell, radius) = self.claimed(w.shell, w.radius);
        let mut x = relation::lab::entries(n, st, Witness { shell, radius, ..w });
        let y = product(&padded(n, &whole(w.kappa), st.c, self.pad()), st.rotation, w.a);
        let fits = -(((w.score as i128) << 25) + n.half as i128) / radius as i128;
        let (top, middle, low) = (y >> 36, (y >> 19) & ((1 << 17) - 1), y & ((1 << 19) - 1));
        match self.lie {
            Lie::Product(_) => split(n, w.score, [fits, middle, low], &mut x),
            Lie::Middle(_) => split(n, w.score, [fits, middle + ((top - fits) << 17), low], &mut x),
            Lie::Low(_) => split(n, w.score, [fits, middle, low + ((top - fits) << 36)], &mut x),
            Lie::Carry(s) => {
                split(n, w.score - s, [top, middle, low], &mut x);
                x[at::CARRY] = x[at::CARRY] + Fp::signed(s as i128) * Fp::small(1 << 13).inverse();
            }
            Lie::Wraps => {
                for t in 0..2 {
                    let sum = Fp::small((w.u[t] + st.shifts[t]) as u64);
                    x[at::WRAP + t] = sum * Fp::small(1 << 17).inverse();
                    roots(&mut x, 1 + t, 0);
                }
            }
            Lie::PadSign | Lie::PadTwice => {
                let pad = x[at::PAD].centred();
                let room =
                    (0..3).map(|i| x[at::ROOTS + 12 + i].centred().pow(2)).sum::<i128>() / 4 + pad * pad;
                let pad = pad * self.pad() as i128;
                x[at::PAD] = Fp::signed(pad);
                roots(&mut x, 4, room - pad * pad);
                roots(&mut x, 5, 2 * pad - room + pad * pad);
                split(n, w.score, [top, middle, low], &mut x);
            }
            _ => {}
        }
        x
    }

    /// The body of its proof. A signer with a false mask proves the score that its sent value gives under this mask.
    pub(crate) fn prove(
        &self,
        n: &Numbers,
        st: Statement,
        w: Witness,
        zero: &[Fp],
        d: &mut Draw,
    ) -> Result<Vec<u8>, Abort> {
        if matches!(self.lie, Lie::None | Lie::Slip(_)) && self.off.equations == 0 {
            return relation::prove(n, st, w, zero, d);
        }
        let (one, two) = self.flips();
        let w = Witness { score: w.score + w.mask as i64 - (w.mask ^ one ^ two) as i64, ..w };
        relation::lab::prove(n, st, w, &self.entries(n, st, w), zero, d, self.off)
    }

    pub(crate) fn point(
        &self,
        n: &Numbers,
        st: Statement,
        body: &Body,
        masks: &[Fp],
        kappa: &[Fp],
        twins: &[Fp],
    ) -> Ext {
        if self.off.equations == 0 {
            return relation::point(n, st, body, masks, kappa, twins);
        }
        relation::lab::point(n, st, body, masks, kappa, twins, self.off)
    }
}
