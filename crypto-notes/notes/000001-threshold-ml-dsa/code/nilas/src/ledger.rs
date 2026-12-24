//! The ledger of leakage. A response on a challenge c shows the share with precision |c(zeta)|^2 at each complex
//! root zeta of X^256 + 1. The ledger keeps an upper bound on the sum of these values at each of the 128 pairs of
//! conjugate roots, scaled by 2^32. All of it is public.
use crate::suite::SLACK;
pub use crate::suite::WORST;
use mldsa::Poly;

/// round(2^16 cos(pi k / 256)) for k from 0 to 128.
const COSINES: [i32; 129] = [
    65536, 65531, 65516, 65492, 65457, 65413, 65358, 65294, 65220, 65137, 65043, 64940, 64827, 64704, 64571,
    64429, 64277, 64115, 63944, 63763, 63572, 63372, 63162, 62943, 62714, 62476, 62228, 61971, 61705, 61429,
    61145, 60851, 60547, 60235, 59914, 59583, 59244, 58896, 58538, 58172, 57798, 57414, 57022, 56621, 56212,
    55794, 55368, 54934, 54491, 54040, 53581, 53114, 52639, 52156, 51665, 51166, 50660, 50146, 49624, 49095,
    48559, 48015, 47464, 46906, 46341, 45769, 45190, 44604, 44011, 43412, 42806, 42194, 41576, 40951, 40320,
    39683, 39040, 38391, 37736, 37076, 36410, 35738, 35062, 34380, 33692, 33000, 32303, 31600, 30893, 30182,
    29466, 28745, 28020, 27291, 26558, 25821, 25080, 24335, 23586, 22834, 22078, 21320, 20557, 19792, 19024,
    18253, 17479, 16703, 15924, 15143, 14359, 13573, 12785, 11996, 11204, 10411, 9616, 8820, 8022, 7224,
    6424, 5623, 4821, 4019, 3216, 2412, 1608, 804, 0,
];

/// round(2^16 cos(pi k / 256)) for any k.
pub fn cosine(k: usize) -> i32 {
    let r = k % 512;
    let m = if r > 256 { 512 - r } else { r };
    if m > 128 { -COSINES[256 - m] } else { COSINES[m] }
}

/// Adds sign times X^k, taken at all roots, to the real and imaginary parts.
fn add_term(re: &mut [i32; 128], im: &mut [i32; 128], k: usize, sign: i32) {
    for j in 0..128 {
        re[j] += sign * cosine(k * (2 * j + 1));
        im[j] += sign * cosine(k * (2 * j + 1) + 384);
    }
}

/// An upper bound on 2^32 |c(zeta_j)|^2 at zeta_j = exp(i pi (2j + 1) / 256), for a challenge c with at most TAU
/// coefficients 1 or q - 1 and all others 0.
pub fn charge(c: &Poly) -> [u64; 128] {
    let mut re = [0i32; 128];
    let mut im = [0i32; 128];
    for k in 0..256 {
        if c[k] == 1 {
            add_term(&mut re, &mut im, k, 1);
        } else if c[k] != 0 {
            add_term(&mut re, &mut im, k, -1);
        }
    }
    let mut out = [0u64; 128];
    for j in 0..128 {
        let x = re[j].unsigned_abs() as u64 + SLACK;
        let y = im[j].unsigned_abs() as u64 + SLACK;
        out[j] = x * x + y * y;
    }
    out
}

/// The sums so far.
#[derive(Clone)]
pub struct Ledger {
    sums: [u64; 128],
}

impl Ledger {
    /// The ledger of a new key.
    pub fn empty() -> Ledger {
        Ledger { sums: [0; 128] }
    }

    /// Adds the charge of c if every sum stays within the budget, and says whether it did. Each of the open
    /// sessions, which have shown their nonce commitment and no response, is charged the worst case. The budget and
    /// their number lie below 2^20.
    #[must_use]
    pub fn spend(&mut self, c: &Poly, open: u32, budget: u32) -> bool {
        let cost = charge(c);
        let limit = (budget as u64) << 32;
        let held = (WORST * open as u64) << 32;
        let mut fits = true;
        for j in 0..128 {
            if self.sums[j] + held + cost[j] > limit {
                fits = false;
            }
        }
        if fits {
            for j in 0..128 {
                self.sums[j] += cost[j];
            }
        }
        fits
    }

    /// The whole units of budget that are left at the fullest root.
    pub fn headroom(&self, budget: u32) -> u32 {
        let mut most = 0;
        for j in 0..128 {
            if self.sums[j] > most {
                most = self.sums[j];
            }
        }
        ((((budget as u64) << 32) - most) >> 32) as u32
    }
}
