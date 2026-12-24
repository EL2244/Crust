//! The nonce of an attempt, with what its group commits to.
use crate::Digest;
use crate::fixed::coin;
use crate::group::Group;
use crate::link::Link;
use crate::params::K2;
use crate::params::L1;
use crate::params::Row;
use crate::piece::first_image;
use crate::piece::image;
use crate::round::Grid;
use crate::wipe::Wiped;
use gauss::Planes;
use gauss::Shape;
use mldsa::Poly;
use mldsa::SignedPoly;
use rime::parts::Vector;

/// The most draws for one nonce on a grid, and the bytes of a coin of Round.
const DRAWS: u16 = 1024;
const COIN: usize = 14;

/// The tables of the draw.
pub(crate) enum Sampler {
    /// Both parts come from Sample.
    Cells(Box<Shape>),
    /// The first part comes from First, and the second rounds its image to the grid.
    Points(Box<Planes>, Box<Grid>),
}
impl Sampler {
    pub(crate) fn new(row: &Row) -> Self {
        if row.grid == 0 {
            Self::Cells(Box::new(Shape::new((32 * row.v, 1), (row.v, 1), L1, K2)))
        } else {
            Self::Points(Box::new(Planes::new((32 * row.v, 1), L1)), Box::new(Grid::new(row)))
        }
    }
}

/// A nonce, and its image mod q on cells or the numbers of its points mod 16 L on a grid.
pub(crate) struct Nonce {
    pub y: Vector,
    pub w: Wiped<Vec<Poly>>,
}

/// Sample on 320 blocks of the stream.
fn on_cells(g: &Group, shape: &Shape, link: &Link, toss: &Digest, j: u16) -> Option<Nonce> {
    let mut blocks = Wiped::new(vec![[0u8; 136]; shape.blocks()]);
    let mut stream = link.stream(b"nonce").part(toss).word(j).open();
    for m in 0..blocks.0.len() {
        stream.squeeze(&mut blocks.0[m]);
    }
    let mut y = Vector::zero(65);
    let (one, two) = y.parts();
    if !ct::open(shape.sample(&blocks.0, one, two)) {
        return None;
    }
    let w = image(&g.a, &y);
    Some(Nonce { y, w })
}

/// First, and whether the draw is good.
fn first(planes: &Planes, b: &[u8], y: &mut [SignedPoly]) -> bool {
    let mut words = Wiped::new(vec![0u64; planes.words()]);
    for x in 0..words.0.len() {
        let mut word = [0u8; 8];
        word.copy_from_slice(&b[8 * x..8 * x + 8]);
        words.0[x] = u64::from_le_bytes(word);
    }
    ct::open(planes.sample(&words.0, y))
}
/// Rounds one row of the image u, and says whether no place failed.
#[inline(never)]
fn round_row(grid: &Grid, u: &Poly, b: &[u8], k: &mut Poly, n: &mut SignedPoly) -> bool {
    let mut failed = 0;
    for i in 0..256 {
        let (at, fail) = grid.round(u64::from(u[i]), coin(b, COIN * i));
        let (point, index) = grid.point(at);
        k[i] = index;
        n[i] = point.wrapping_sub(u[i] as i32);
        failed |= fail;
    }
    ct::open(failed) == 0
}
/// Draw number r, and whether it is kept. A draw that fails shows at which row, and its strings serve no other draw.
fn attempt(
    g: &Group,
    planes: &Planes,
    grid: &Grid,
    link: &Link,
    toss: &Digest,
    j: u16,
    r: u16,
    x: &mut Nonce,
) -> bool {
    let b = link.stream(b"first").part(toss).word(j).word(r).stream(8 * planes.words());
    let mut kept = first(planes, &b.0, x.y.parts().0);
    let u = first_image(&g.a, &x.y);
    for s in 0..K2 {
        if kept {
            let b = link.stream(b"round").part(toss).word(j).word(r).part(&[s as u8]).stream(256 * COIN);
            kept = round_row(grid, &u.0[s], &b.0, &mut x.w.0[s], &mut x.y.parts().1[s]);
        }
    }
    kept
}
/// The first draw that is kept, with the number of draws.
fn on_grid(
    g: &Group,
    planes: &Planes,
    grid: &Grid,
    link: &Link,
    toss: &Digest,
    j: u16,
) -> (Option<Nonce>, u16) {
    let mut x = Nonce { y: Vector::zero(65), w: Wiped::new(vec![[0; 256]; K2]) };
    let (mut kept, mut r) = (false, 0);
    while !kept && r < DRAWS {
        kept = attempt(g, planes, grid, link, toss, j, r, &mut x);
        r += 1;
    }
    (if kept { Some(x) } else { None }, r)
}

/// The nonce of attempt j of a group, or None if the draw fails.
pub(crate) fn draw(g: &Group, link: &Link, toss: &Digest, j: u16) -> Option<Nonce> {
    match &g.sampler {
        Sampler::Cells(shape) => on_cells(g, shape, link, toss, j),
        Sampler::Points(planes, grid) => on_grid(g, planes, grid, link, toss, j).0,
    }
}

/// The crate's own tests can turn the verdict on a draw to a failure.
#[cfg(test)]
use crate::switch::draws as ct;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Form;
    use crate::lab::{deal, description};
    use crate::params::CELL;
    use crate::switch::failing;

    fn variance(v: &[SignedPoly]) -> f64 {
        v.iter().flatten().map(|&x| f64::from(x).powi(2)).sum::<f64>() / (256 * v.len()) as f64
    }

    #[test]
    fn kept_nonces_lie_on_the_grid_at_the_rate_of_the_row() {
        for (number, rate) in [(7, 0.845), (10, 0.763), (15, 0.269), (16, 0.599)] {
            let d = if number < 13 {
                description(Form::Three, number, 2, 3, 0)
            } else {
                description(Form::Pairs, number, 3, 4, 3)
            };
            let (g, signers) = deal(&d, "grid");
            let (row, link) = (&g.terms.row, Link::new(&signers[0], 2, &[1; 64]));
            let Sampler::Points(planes, grid) = &g.sampler else { panic!() };
            let (count, mut draws, mut one, mut two) = (300, 0.0, 0.0, 0.0);
            for j in 0..count {
                let (x, r) = on_grid(&g, planes, grid, &link, &[2; 64], j);
                let x = x.unwrap();
                let (w, step) = (image(&g.a, &x.y), CELL / row.grid);
                for p in 0..1536 {
                    let k = x.w.0[p / 256][p % 256];
                    assert!(k < row.modulus() && w.0[p / 256][p % 256] == k * step);
                }
                draws += f64::from(r);
                one += variance(x.y.one()) / (32.0 * row.v as f64);
                two += variance(x.y.two()) / row.v as f64;
            }
            let (n, kept) = (f64::from(count), f64::from(count) / draws);
            println!("row {number}: kept {kept:.3}");
            assert!((kept - rate).abs() < 4.0 * rate * ((1.0 - rate) / n).sqrt());
            assert!((one / n - 1.0).abs() < 0.01 && (two / n - 1.0).abs() < 0.01);
        }
    }

    #[test]
    fn each_draw_reads_strings_of_its_own() {
        let (g, signers) = deal(&description(Form::Three, 7, 2, 3, 0), "draws");
        let Sampler::Points(planes, grid) = &g.sampler else { panic!() };
        let link = Link::new(&signers[0], 2, &[1; 64]);
        let draw = |r| {
            let mut x = Nonce { y: Vector::zero(65), w: Wiped::new(vec![[0; 256]; K2]) };
            attempt(&g, planes, grid, &link, &[2; 64], 0, r, &mut x);
            (x.y.one()[0], x.y.two()[0])
        };
        let (a, b) = (draw(0), draw(1));
        let alike = a.1.iter().zip(b.1).map(|(&x, y)| f64::from(x) * f64::from(y)).sum::<f64>();
        assert!(a.0 != b.0 && alike.abs() < 64.0 * g.terms.row.v as f64);
    }

    #[test]
    fn a_failed_first_part_is_drawn_again_up_to_the_last_draw() {
        let (g, signers) = deal(&description(Form::Three, 7, 2, 3, 0), "first");
        let Sampler::Points(planes, grid) = &g.sampler else { panic!() };
        let link = Link::new(&signers[0], 2, &[1; 64]);
        let draw = |j| on_grid(&g, planes, grid, &link, &[2; 64], j);
        let j = (0..16).find(|&j| draw(j).1 == 1).unwrap();
        let (again, r) = failing(0..1, || draw(j));
        assert!(r > 1 && again.unwrap().y.one() != draw(j).0.unwrap().y.one());
        let (none, r) = failing(0..1024, || draw(j));
        assert!(none.is_none() && r == 1024);
    }

    #[test]
    fn a_sampler_is_two_words() {
        assert_eq!(size_of::<Sampler>(), 2 * size_of::<usize>());
    }

    #[test]
    fn both_holders_draw_one_nonce_and_indices_differ() {
        let (g, signers) = deal(&description(Form::Pairs, 15, 3, 4, 3), "both");
        let (a, b) = (Link::new(&signers[0], 2, &[1; 64]), Link::new(&signers[1], 1, &[1; 64]));
        let (x, y) = (draw(&g, &a, &[2; 64], 5).unwrap(), draw(&g, &b, &[2; 64], 5).unwrap());
        assert!(x.w.0 == y.w.0 && x.y.one() == y.y.one() && x.y.two() == y.y.two());
        assert!(x.w.0 != draw(&g, &a, &[2; 64], 6).unwrap().w.0);
        assert!(x.w.0 != draw(&g, &a, &[3; 64], 5).unwrap().w.0);
    }
}
