//! The link of a pool and the check of its MACs (proofs/glaze.md, Protocol, steps 3 and 4, and Lemma 4).
//!
//! After the toss the members open l_k = mu_k + lambda' E_k, four values for each attempt k. Each attempt's E and mu
//! carry one-time MACs under a key Delta_k of F_(P^3) = F_P[Y]/(Y^3 - 7), as the engine leaves them. A second toss,
//! after the openings, gives a coefficient rho of F_(P^3) for each opened value. Member i's check share is the sum of
//! rho (M_i(l) - l Delta_(k,i)), with M(l) = M(mu) + lambda' M(E), plus its share of zero, which is keyed on its view.
//! The shares of all members sum to zero if every opened value is true. A false value or a split view passes with
//! chance at most (h + 1) P^-3 in a pool with h honest members.
use crate::draw::Draw;
use crate::params::P;
use crate::session::Coin;
use glaze_proof::Fp;

/// An element of F_(P^3), by its coordinates on 1, Y and Y^2.
pub type F3 = [Fp; 3];

/// The product in F_(P^3), with Y^3 = 7.
pub fn mul(a: F3, b: F3) -> F3 {
    let seven = Fp::new(7);
    [
        a[0] * b[0] + seven * (a[1] * b[2] + a[2] * b[1]),
        a[0] * b[1] + a[1] * b[0] + seven * (a[2] * b[2]),
        a[0] * b[2] + a[1] * b[1] + a[2] * b[0],
    ]
}

/// An element times a value of F_P.
pub fn scale(a: F3, x: Fp) -> F3 {
    [a[0] * x, a[1] * x, a[2] * x]
}

/// The sum of two elements.
pub fn add(a: F3, b: F3) -> F3 {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
}

/// This member's share of the link of one attempt.
pub fn share(coin: &Coin, lambda: &[Fp; 4]) -> [Fp; 4] {
    let mut l = [Fp::new(0); 4];
    for j in 0..4 {
        l[j] = coin.mu[j] + lambda[j] * coin.e;
    }
    l
}

/// This member's shares of the links of every attempt.
pub fn shares(coins: &[Coin], lambda: &[Fp; 4]) -> Vec<[Fp; 4]> {
    let mut out = Vec::with_capacity(coins.len());
    for k in 0..coins.len() {
        out.push(share(&coins[k], lambda));
    }
    out
}

/// The coefficients rho, one for each opened value, attempt by attempt, from the seed of the second toss.
pub fn coefficients(seed: &[u8; 64], count: usize) -> Vec<F3> {
    let mut d = Draw::new("glaze/check-coefficients", &[seed]);
    let mut out = Vec::with_capacity(4 * count);
    for _ in 0..4 * count {
        out.push([Fp::new(d.below(P)), Fp::new(d.below(P)), Fp::new(d.below(P))]);
    }
    out
}

/// This member's check share, before its share of zero: the sum over attempts k and coordinates j of
/// rho_(k,j) (M(mu_(k,j)) + lambda'_j M(E_k) - l_(k,j) Delta_k), on its shares of the MACs and keys.
pub fn check_share(coins: &[Coin], lambda: &[Fp; 4], links: &[[Fp; 4]], rho: &[F3]) -> F3 {
    let mut sum = [Fp::new(0); 3];
    for k in 0..coins.len() {
        for j in 0..4 {
            let mac = add(coins[k].macs[j + 1], scale(coins[k].macs[0], lambda[j]));
            let term = add(mac, scale(coins[k].key, -links[k][j]));
            sum = add(sum, mul(rho[4 * k + j], term));
        }
    }
    sum
}

/// The member's view of the check: the toss seed, the check's seed and the opened links, as the pads of the check read
/// it.
pub fn view(toss: &[u8; 64], check: &[u8; 64], links: &[[Fp; 4]]) -> [u8; 64] {
    let mut x = mldsa::keccak::Xof::labelled(b"glaze/check-view");
    x.absorb_string(toss);
    x.absorb_string(check);
    let mut b = Vec::with_capacity(links.len() * 4 * 6);
    for l in links {
        for v in l {
            b.extend_from_slice(&v.to_u64().to_le_bytes()[..6]);
        }
    }
    x.absorb_string(&b);
    x.digest64()
}

/// This member's share of zero on its check share: a stream for each other member under their pair key, on the pool
/// id and the member's view of the check (see view), added toward higher numbers and taken away toward lower ones. Two
/// members whose views differ get pads that do not cancel, so the check fails.
pub fn check_pad(pairs: &[[u8; 32]], me: usize, set: &[usize], pool: &[u8; 32], view: &[u8; 64]) -> F3 {
    let mut pad = [Fp::new(0); 3];
    for &other in set {
        if other == me {
            continue;
        }
        let (low, high) = if me < other { (me, other) } else { (other, me) };
        let mut d = Draw::new(
            "glaze/check-pad",
            &[&pairs[other], pool, view, &(low as u16).to_le_bytes(), &(high as u16).to_le_bytes()],
        );
        for c in 0..3 {
            let x = Fp::new(d.below(P));
            pad[c] = if me < other { pad[c] + x } else { pad[c] - x };
        }
    }
    pad
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seven_is_no_cube_so_the_ring_is_a_field() {
        // 3 divides P - 1, and 7 is a cube exactly when 7^((P - 1)/3) is 1.
        assert_eq!((P - 1) % 3, 0);
        assert_ne!(Fp::new(7).pow((P - 1) / 3), Fp::new(1));
        // Control: 8 = 2^3 is a cube.
        assert_eq!(Fp::new(8).pow((P - 1) / 3), Fp::new(1));
    }

    #[test]
    fn the_product_is_that_of_polynomials_mod_y3_minus_7() {
        let y = [Fp::new(0), Fp::new(1), Fp::new(0)];
        let y2 = mul(y, y);
        assert_eq!(y2, [Fp::new(0), Fp::new(0), Fp::new(1)]);
        assert_eq!(mul(y2, y), [Fp::new(7), Fp::new(0), Fp::new(0)]);
        let a = [Fp::new(3), Fp::new(5), Fp::new(11)];
        let b = [Fp::new(2), Fp::new(13), Fp::new(17)];
        assert_eq!(mul(a, b), mul(b, a));
        assert_eq!(mul(a, [Fp::new(1), Fp::new(0), Fp::new(0)]), a);
    }
}
