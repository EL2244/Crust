//! The nonce of one attempt, built on the latent: y_o = X kappa^-1 g_0 + n with n = n_0 - X phi X^T Sigma_0^-1 n_0 for
//! an integer draw n_0 of covariance Sigma_0, so that y_o has covariance Sigma_0; each coefficient is then rounded by a
//! discrete Gaussian of deviation 16 around its centre. Here X is the map c -> c x of the rest.
use crate::draw::Draw;
use crate::fips::Public;
use crate::fixed;
use crate::key::Tested;
use crate::latent;
use crate::normal::Rounder;
use crate::params::Derived;
use crate::params::Q;
use crate::ring;
use crate::ring::Int;
use crate::ring::N;
use glaze_proof::field::quotient;
use zeroize::Zeroize;

/// The integer sampler of Sigma_0 and the rounder, made once for a signer set.
pub struct Samplers {
    shape: gauss::Shape,
    /// The tables of polynomial 0 of the second part, on a centred row. In a box, None leaves no byte unset.
    wide: Option<Box<gauss::Planes>>,
    /// The rounder of deviation 16.
    pub rounder: Rounder,
    /// Polynomials of the first part.
    l: usize,
    /// Polynomials of the second part and of the image.
    k: usize,
    /// The width of a cell.
    cell: i64,
}

impl Samplers {
    /// For a row's numbers: the per-party variances of Sigma_0, the format's l and k, and the width of a cell.
    pub fn new(d: &Derived) -> Samplers {
        let mut s = Samplers::with_variances(crate::key::draw_variances(d), d.format.l(), d.format.k());
        s.cell = d.cell;
        if d.var0 != d.var2 {
            let v = crate::key::three_variances(d)[1];
            s.wide = Some(Box::new(gauss::Planes::new((v.0 as u64, v.1 as u64), 1)));
        }
        s
    }

    /// A sampler of l + k polynomials whose two parts have the given variances, as fractions: a dealer's pieces.
    pub fn with_variances(var: [(i64, i64); 2], l: usize, k: usize) -> Samplers {
        let shape =
            gauss::Shape::new((var[0].0 as u64, var[0].1 as u64), (var[1].0 as u64, var[1].1 as u64), l, k);
        Samplers { shape, wide: None, rounder: Rounder::new(), l, k, cell: 0 }
    }

    /// One draw of n_0 (or of any Gaussian of these variances): l + k integer polynomials. On a centred row polynomial
    /// l is drawn again at its own variance, on the next bytes of the stream.
    pub fn draw(&self, d: &mut Draw) -> Vec<Int> {
        let mut out = self.draw_two(d);
        if let Some(planes) = &self.wide {
            draw_wide(planes, d, &mut out[self.l]);
        }
        out
    }

    fn draw_two(&self, d: &mut Draw) -> Vec<Int> {
        loop {
            let mut blocks = vec![[0u8; 136]; self.shape.blocks()];
            for b in blocks.iter_mut() {
                d.fill(b);
            }
            let mut one = vec![[0i32; 256]; self.l];
            let mut two = vec![[0i32; 256]; self.k];
            // A failed draw is dropped whole, so its verdict is opened.
            let good = ct::open(self.shape.sample(&blocks, &mut one, &mut two));
            let mut out = Vec::with_capacity(self.l + self.k);
            for j in 0..self.l + self.k {
                let mut q = [0i64; N];
                for i in 0..N {
                    q[i] = if j < self.l { one[j][i] } else { two[j - self.l][i] } as i64;
                }
                out.push(q);
            }
            blocks.zeroize();
            one.zeroize();
            two.zeroize();
            if good {
                return out;
            }
            out.zeroize();
        }
    }
}

/// Sample1: one polynomial from bit planes. A failed draw is opened and made again on the next words.
fn draw_wide(planes: &gauss::Planes, d: &mut Draw, out: &mut Int) {
    let mut words = vec![0u64; planes.words()];
    let mut one = [[0i32; 256]; 1];
    let mut good = false;
    while !good {
        for i in 0..words.len() {
            words[i] = d.u64();
        }
        good = ct::open(planes.sample(&words, &mut one));
    }
    for i in 0..N {
        out[i] = one[0][i] as i64;
    }
    words.zeroize();
    one.zeroize();
}

/// A nonce with its image and the cells of the commitment.
pub struct Nonce {
    /// y: l + k integer polynomials.
    pub y: Vec<Int>,
    /// The cell of each coefficient of the image A y1 + y2, below 2^cell_bits.
    pub cells: Vec<[u16; 256]>,
}

impl Drop for Nonce {
    fn drop(&mut self) {
        self.y.zeroize();
        self.cells.zeroize();
    }
}

/// The centres of the nonce's coefficients with 64 bits after the point, n_0 + x (kappa^-1 g_0 - phi w), from the first
/// 256 coordinates g_0 of the latent (80 bits after the point) and the integer draw n_0.
pub fn centres(t: &Tested, g0: &[i128], n0: &[Int]) -> Vec<[i128; N]> {
    // All of h has 96 bits after the point, since phi (at most 2^20, by kappa's floor) multiplies w's error.
    let mut gg = [0i128; N];
    for i in 0..N {
        gg[i] = g0[i] << (ring::WIDE - latent::BITS);
    }
    let head = ring::mul_wide(&t.inverse, &gg);
    // w = X^T Sigma_0^-1 n_0 = sum_j x_j* n_0j / sigma_0j^2, with x = rest / scale.
    let sc = t.rest.scale as i128;
    let w = crate::key::weigh_rest(t.l, &t.rest.x, n0, &t.variances, t.wide, sc);
    // kappa^-1 and phi carry 1 / scale already, so x (scaled) times h is the centre's shift. h keeps 80 bits for the
    // product with x, and the centre is rounded once.
    let h = ring::sub(&head, &ring::mul_wide(&t.phi, &w));
    const GUARD: u32 = latent::BITS - fixed::FRAC;
    let down = ring::WIDE - latent::BITS;
    let mut h80 = [0i128; N];
    for i in 0..N {
        h80[i] = (h[i] + (1i128 << (down - 1))) >> down;
    }
    let mut out = Vec::with_capacity(n0.len());
    for j in 0..n0.len() {
        // The sums stay below 2^111 on every draw. In Euclidean norm, K4 gives |x_j| < 2^11 scale, and K2 gives
        // |h| < 2^20 / scale, since the sampler keeps each entry of n_0 within 13 deviations.
        let xh = ring::mul_int(&t.rest.x[j], &h80);
        let mut c = [0i128; N];
        for i in 0..N {
            c[i] = ((n0[j][i] as i128) << fixed::FRAC) + ((xh[i] + (1i128 << (GUARD - 1))) >> GUARD);
        }
        out.push(c);
    }
    out
}

/// Builds the nonce from the first 256 coordinates g_0 of the latent. Draws again while a coefficient of the image
/// is q - 1.
pub fn build(d: &mut Draw, s: &Samplers, p: &Public, t: &Tested, g0: &[i128]) -> Nonce {
    loop {
        let mut n0 = s.draw(d);
        let mut cs = centres(t, g0, &n0);
        let mut y = Vec::with_capacity(s.l + s.k);
        for j in 0..s.l + s.k {
            let mut yj = [0i64; N];
            for i in 0..N {
                yj[i] = s.rounder.round(d, cs[j][i]);
            }
            y.push(yj);
        }
        n0.zeroize();
        cs.zeroize();
        let mut w = p.image(&y);
        let mut top = false;
        let mut cells = Vec::with_capacity(s.k);
        for r in 0..s.k {
            let mut c = [0u16; 256];
            for i in 0..256 {
                top |= w[r][i] as i64 == Q - 1;
                c[i] = quotient(w[r][i] as u64, s.cell as u64) as u16;
            }
            cells.push(c);
        }
        w.zeroize();
        // The specification draws again on a coefficient q - 1; the event is opened, and the dropped nonce is wiped.
        let nonce = Nonce { y, cells };
        if !ct::open(top) {
            return nonce;
        }
    }
}
