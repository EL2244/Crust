//! The nonce of one attempt, as in section 7 of specs/pingo.md, for the rows of this crate.
use glaze::draw::Draw;
use glaze::fips::Public;
use glaze::nonce::Nonce;
use pingo::nonce::centres;
use pingo::params::K;
use pingo::params::L;
use pingo::params::Q;
use pingo::params::Row;
use pingo::round::Rounder;
use pingo::shape;
use pingo::shape::Shape;
use pingo::stream::Four;
use pingo::stream::LANES;
use pingo::stream::WORDS;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The next 64 bytes.
fn secret(r: &mut Draw) -> Zeroizing<[u8; 64]> {
    let mut out = Zeroizing::new([0; 64]);
    r.fill(&mut out[..]);
    out
}

/// The sampler of n_0 and the rounder.
pub struct Samplers {
    variances: [i64; 2],
    /// 2^40 over the width of a cell, rounded up.
    inverse: u64,
    shape: gauss::Shape,
    rounder: Rounder,
    /// The counts of first draws and of first images that a test takes as failed.
    #[cfg(test)]
    spoil: [usize; 2],
}

impl Samplers {
    /// For a row with cells of 10 bits.
    #[cfg(any(test, feature = "dealer"))]
    pub fn new(row: &Row) -> Samplers {
        Samplers::with(row, 10)
    }

    /// For each row of this crate.
    pub fn of(row: &crate::rows::Row) -> Samplers {
        Samplers::with(&row.shaping().row, row.cell)
    }

    fn with(row: &Row, cell: u32) -> Samplers {
        let v = shape::variances(row);
        let shape = gauss::Shape::new((v[0] as u64, 1), (v[1] as u64, 1), L, K);
        let inverse = (1 << 40) / ((Q as u64 - 1) >> cell) + 1;
        Samplers {
            variances: v,
            inverse,
            shape,
            rounder: Rounder::new(),
            #[cfg(test)]
            spoil: [0; 2],
        }
    }

    /// One draw of n_0. A failed draw is dropped whole, so its verdict is opened.
    fn draw(&self, r: &mut Draw) -> Zeroizing<Vec<[i64; 256]>> {
        let mut blocks = Zeroizing::new(vec![[0u8; 136]; self.shape.blocks()]);
        let mut small = Zeroizing::new(vec![[0i32; 256]; L + K]);
        #[cfg(test)]
        let mut left = self.spoil[0];
        loop {
            let mut four = Four::private("pingo/sample", &secret(r));
            for turn in 0..blocks.len() / LANES {
                let words = four.block();
                for l in 0..LANES {
                    for w in 0..WORDS {
                        blocks[LANES * turn + l][8 * w..8 * w + 8]
                            .copy_from_slice(&words[w][l].to_le_bytes());
                    }
                }
            }
            let (one, two) = small.split_at_mut(L);
            let good = self.shape.sample(&blocks, one, two);
            #[cfg(test)]
            let good = good && tests::unspoiled(&mut left);
            if ct::open(good) {
                break;
            }
        }
        let mut out = Zeroizing::new(vec![[0i64; 256]; L + K]);
        for j in 0..L + K {
            for i in 0..256 {
                out[j][i] = small[j][i] as i64;
            }
        }
        out
    }
}

/// Writes the cells of an image, w over the width of a cell by a product, and says whether a coefficient is q - 1.
fn cells(inverse: u64, w: &[[u32; 256]], out: &mut [[u16; 256]]) -> bool {
    let mut top = false;
    for j in 0..K {
        for i in 0..256 {
            top |= w[j][i] as i64 == Q - 1;
            out[j][i] = ((w[j][i] as u64 * inverse) >> 40) as u16;
        }
    }
    top
}

/// Builds the nonce from the first 256 coordinates of the latent. It draws again while a coefficient of the image is
/// q - 1, and this event is opened.
pub fn build(r: &mut Draw, s: &Samplers, public: &Public, shape: &Shape, g0: &[i128]) -> Nonce {
    #[cfg(test)]
    let mut left = s.spoil[1];
    loop {
        let c = centres(shape, &s.variances, g0, &s.draw(r));
        let mut out = Nonce { y: vec![[0; 256]; L + K], cells: vec![[0; 256]; K] };
        s.rounder.all(&secret(r), &c, &mut out.y);
        let mut w = public.image(&out.y);
        let top = cells(s.inverse, &w, &mut out.cells);
        #[cfg(test)]
        let top = top || !tests::unspoiled(&mut left);
        w.zeroize();
        if !ct::open(top) {
            return out;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rows::DEALT_ROWS;
    use crate::rows::ROWS;
    use pingo::key;
    use pingo::params;

    pub fn unspoiled(left: &mut usize) -> bool {
        core::mem::replace(left, left.saturating_sub(1)) == 0
    }

    /// On the row that both crates list, the nonce is that of pingo.
    #[test]
    fn the_nonce_is_that_of_the_base() {
        let row = params::row(5, 5, 3).unwrap();
        let record = key::record([&[1; 64]; 4], &[2; 32], &[0; 2816], &[[3; 256]; K]);
        let g = key::Group::dealt(&row, &[1; 64], &record).unwrap();
        let mut d = Draw::new("pingo/test", &[b"nonce"]);
        let mut poly =
            |j: usize| [0; 256].map(|_: i64| (d.below(6001) as i64 - 3000) * if j < L { 16 } else { 4 });
        let rest: Vec<_> = (0..L + K).map(&mut poly).collect();
        let turn = key::Turn::dealt(&g, &rest, &rest).unwrap();
        let g0: Vec<i128> = (0..256).map(|i| (i - 100) << 74).collect();
        let draw = || Draw::new("pingo/test", &[b"draw"]);
        let theirs = pingo::nonce::build(&mut draw(), &g, &turn, &g0);
        let ours = build(&mut draw(), &Samplers::of(&ROWS[0]), &g.public, &turn.shape, &g0);
        assert!(ours.y == theirs.y && ours.cells == theirs.cells);
        // After an image that holds q - 1, the nonce is the next one on fresh bytes.
        let (mut s, mut r) = (Samplers::of(&ROWS[0]), draw());
        let each: Vec<_> = (0..3).map(|_| build(&mut r, &s, &g.public, &turn.shape, &g0).y.clone()).collect();
        for failed in 0..3 {
            s.spoil[1] = failed;
            assert!(
                build(&mut draw(), &s, &g.public, &turn.shape, &g0).y == each[failed] && each[0] != each[1]
            );
        }
        // Under this matrix the image of the first nonce holds q - 1.
        let mut rho = [0; 32];
        rho[..4].copy_from_slice(&TOP.to_le_bytes());
        let (public, s) =
            (Public::from_parts(params::FORMAT, rho, &[[0; 256]; K], &[[0; 256]; K]), Samplers::of(&ROWS[0]));
        assert!(public.image(&each[0]).as_flattened().contains(&(Q as u32 - 1)));
        assert!(build(&mut draw(), &s, &public, &turn.shape, &g0).y == each[1]);
    }

    const TOP: u32 = 19239;

    /// After failed draws, the value is that of the next draw on fresh bytes.
    #[test]
    fn a_failed_draw_is_dropped_whole() {
        let mut s = Samplers::of(&ROWS[0]);
        let mut r = Draw::new("pingo/test", &[b"failed"]);
        let each: Vec<_> = (0..3).map(|_| s.draw(&mut r)).collect();
        assert!(each[0] != each[1] && each[1] != each[2]);
        for failed in 0..3 {
            s.spoil[0] = failed;
            assert_eq!(s.draw(&mut Draw::new("pingo/test", &[b"failed"])), each[failed]);
        }
    }

    /// The variances are those of the specifications, for cells of both widths.
    #[test]
    fn variances_read_the_cell() {
        assert_eq!(Samplers::of(&DEALT_ROWS[0]).variances, [529_000_000, 14_210_094]);
        assert_eq!(Samplers::of(&DEALT_ROWS[1]).variances, [576_000_000, 16_664_398]);
    }

    #[test]
    fn cells_are_quotients_and_the_last_value_lies_in_none() {
        let (mut w, mut out) = ([[0; 256]; K], [[0; 256]; K]);
        for (row, cell) in [(ROWS[0], 8184), (DEALT_ROWS[1], 4092)] {
            let inverse = Samplers::of(&row).inverse;
            for from in (0..Q as u32 - 1).step_by(256 * K) {
                w.as_flattened_mut().iter_mut().zip(from..).for_each(|(x, y)| *x = y.min(Q as u32 - 2));
                assert!(!cells(inverse, &w, &mut out));
                assert!(w.as_flattened().iter().zip(out.as_flattened()).all(|(&x, &c)| c as u32 == x / cell));
            }
            for (j, i) in [(0, 0), (3, 100), (K - 1, 255)] {
                let old = core::mem::replace(&mut w[j][i], Q as u32 - 1);
                assert!(cells(inverse, &w, &mut out));
                w[j][i] = old;
            }
        }
    }
}
