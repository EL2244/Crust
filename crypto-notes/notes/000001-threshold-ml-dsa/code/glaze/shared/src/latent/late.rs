//! The latent under late binding: a radius in each of the sixteen shells is fixed before the toss, and the rank picks
//! one of them.
use super::Fixed;
use super::RHO_BITS;
use super::SCALES;
use super::STARTS;
use super::Twist;
use super::below;
use super::chance;
use super::number_of;
use super::shell;
use crate::params::DIM;
use crate::params::RADIUS_BITS;
use crate::params::RANK_BITS;
use crate::params::SHELLS;
use crate::wide;
use crate::wide::Wide;
use glaze::draw::Draw;
use glaze::fixed;
use glaze::latent::Latent;
use zeroize::Zeroizing;

/// A radius for each shell, with 112 bits after the point.
pub type Radii = [i128; SHELLS];

/// The low bits that the coin of a try drops in each shell, so that a try is kept with chance 2^s / 32.
const DROPPED: [u32; SHELLS] = [1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 0];

/// Draws the radii, shell by shell. A try reads 16 bytes for a uniform radius and 15 for the coin that keeps it. Its
/// verdict is opened, since the shell is public and the value kept does not depend on the count.
pub fn radii(d: &mut Draw, out: &mut Radii) {
    for l in 0..SHELLS {
        let (low, scale) = (STARTS[l] as u128, SCALES[l] as u128);
        let width = (STARTS[l + 1] - 1 - STARTS[l]) as u128;
        out[l] = loop {
            let rho = low.wrapping_add(fixed::wide_mul(width, number_of(d, 16)).0);
            let coin = number_of(d, 15) >> DROPPED[l];
            if ct::open(coin.wrapping_sub(chance(rho, scale)) >> 127 == 1) {
                break rho as i128;
            }
        };
    }
}

/// Each radius times 2^12, rounded to nearest.
pub fn rounded(radii: &Radii) -> Zeroizing<[i64; SHELLS]> {
    let mut out = Zeroizing::new([0; SHELLS]);
    for l in 0..SHELLS {
        out[l] =
            (radii[l].wrapping_add(1 << (RHO_BITS - RADIUS_BITS - 1)) >> (RHO_BITS - RADIUS_BITS)) as i64;
    }
    out
}

/// Finds the shell, takes its radius and forms the latent. It reads all radii and draws nothing.
pub fn draw(f: &Fixed, radii: &Radii, t: &Twist) -> Latent {
    let shell = shell(f.u.wrapping_add(t.shift) & ((1 << RANK_BITS) - 1));
    let mut rho = 0;
    for l in 0..SHELLS {
        rho = wide::pick(below(shell as u64 ^ l as u64, 1), radii[l], rho);
    }
    let mut g = t.rotation.apply(&f.direction);
    for i in 0..DIM {
        g[i] = Wide::product(rho, g[i]).down(RHO_BITS);
    }
    Latent { shell, rho, g }
}

#[cfg(test)]
mod tests {
    use super::super::tests::lines;
    use super::super::{bounds, fix, radius, twist};
    use super::*;
    use crate::params::ENDS;

    /// The chance of a try stays under 0.9 in each shell, and one bit more would pass it.
    #[test]
    fn each_shell_runs_at_its_best_power_of_two() {
        let mut tries = 0;
        for l in 0..SHELLS {
            let (low, width, scale) = bounds(l);
            let peak = chance((16u128 << RHO_BITS).clamp(low, low + width), scale) as f64 / 2f64.powi(120);
            let most = peak * (1 << DROPPED[l]) as f64;
            assert!(most < 0.9 && 2.0 * most > 0.9, "shell {l}: {most}");
            tries += 32 >> DROPPED[l];
        }
        assert_eq!(tries, 92);
    }

    /// Radii lie in their shells with the moments of the exact law. The control, a coin that drops two bits more,
    /// moves the mean of the outer shells.
    #[test]
    fn radii_have_the_ends_and_moments_of_their_shells() {
        let (mut d, n) = (Draw::new("pingo/test", &[b"radii"]), 6000);
        let (mut sum, mut sq, mut r) = ([0.0; SHELLS], [0.0; SHELLS], [0; SHELLS]);
        let moments = lines("m");
        let real = |x: i128, bits| x as f64 / 2f64.powi(bits);
        for _ in 0..n {
            radii(&mut d, &mut r);
            let small = rounded(&r);
            for l in 0..SHELLS {
                let least = if l > 0 { ENDS[l - 1] - 1 } else { 1 << 15 };
                assert!(
                    STARTS[l] <= r[l] && r[l] < STARTS[l + 1] && least <= small[l] && small[l] <= ENDS[l]
                );
                let x = real(r[l], 112) - real(moments[l][1], 60);
                (sum[l], sq[l]) = (sum[l] + x, sq[l] + x * x);
            }
        }
        for l in 0..SHELLS {
            let var = real(moments[l][2], 60);
            assert!((sum[l] / n as f64).abs() < 4.5 * (var / n as f64).sqrt(), "shell {l}");
            assert!((sq[l] / n as f64 / var - 1.0).abs() < 0.15, "shell {l}");
        }
        for l in [0, 15] {
            let (low, width, scale) = bounds(l);
            let mut moved = 0.0;
            for _ in 0..n {
                moved += loop {
                    let rho = low + fixed::wide_mul(width, number_of(&mut d, 16)).0;
                    if number_of(&mut d, 15) >> (DROPPED[l] + 2) < chance(rho, scale) {
                        break real(rho as i128, 112) - real(moments[l][1], 60);
                    }
                };
            }
            assert!((moved / n as f64).abs() > 6.0 * (real(moments[l][2], 60) / n as f64).sqrt());
        }
    }

    /// The rank picks the radius of its shell, and the latent has this length.
    #[test]
    fn the_rank_picks_the_radius_of_its_shell() {
        let (mut d, mut r) = (Draw::new("pingo/test", &[b"pick"]), [0; SHELLS]);
        let (mut f, t) = (fix(&mut d), twist(&[3; 64], 1, 2, 3));
        radii(&mut d, &mut r);
        for l in 0..SHELLS {
            f.u = (crate::params::TAILS[l] - 1).wrapping_sub(t.shift) & 0xffff_ffff;
            let got = draw(&f, &r, &t);
            let norm = got.g.iter().map(|&x| (x as f64 / 2f64.powi(80)).powi(2)).sum::<f64>().sqrt();
            assert_eq!((got.shell, got.rho, radius(&got)), (l, r[l], rounded(&r)[l]));
            assert!((norm - r[l] as f64 / 2f64.powi(112)).abs() < 1e-9);
        }
    }
}
