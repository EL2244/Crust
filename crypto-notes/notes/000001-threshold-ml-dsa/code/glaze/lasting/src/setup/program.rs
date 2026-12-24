//! The program on the engine: signs, the key, its squares at the roots and the MAC row.
use super::shape::{Shape, WIDE};
use crate::error::{Abort, check};
use crate::params::{BASE, DEGREE};
use moulin_core::field::Fp;
use moulin_core::ntt;
use moulin_core::secret::Secret;
use moulin_mpc::mac::{Placed, Rows, Stacks, link_keys};
use moulin_mpc::maps::Map;
use moulin_mpc::program::{Factor, HALF, Input, Program, Wire, Wires};

/// The wires that a party reads after round 4.
pub struct Made {
    sk: Wires,
    /// By entry of the triangle.
    squares: Vec<Wires>,
    row: Vec<Placed>,
}

/// What a party keeps of the engine.
pub struct Kept {
    /// The share of v.
    pub v: Secret<Vec<Fp>>,
    /// The MAC row.
    pub row: Rows,
    /// By receiver, the shares that step 1 hands over.
    pub handed: Vec<Secret<Vec<Fp>>>,
}

/// C7 on the opened squares, and the openings of round 4: ties of sk, later keys, and the squares.
pub fn open(shape: &Shape, program: &mut Program) -> Result<Made, Abort> {
    let (n, rank) = (shape.form.keyed(), shape.form.rank());
    let roots = Fp::inverse_roots(program.opened_run(0, 2 * n));
    let mut sound = true;
    for i in 0..roots.len() {
        sound &= roots[i] != Fp::ZERO;
    }
    check(Abort::Square, sound)?;
    let (first, second) = (program.store(&roots[..n]), program.store(&roots[n..]));
    let sk = program.lanes(&[
        Input { wires: Wires::run(Wire::slot(shape.source(0)), n), factor: Factor::stored(HALF, first) },
        Input { wires: Wires::run(Wire::slot(shape.source(n)), n), factor: Factor::stored(HALF, second) },
    ]);
    let mut places = Vec::with_capacity(shape.masks());
    for place in 0..shape.masks() {
        places.push(place as u32);
    }
    let mut row = vec![Placed::new(&Stacks::new(&[1]), places, 1, shape.masks())];
    row[0].carry_in_row(program, 0, sk);
    link_keys(program, &mut row);
    let (hat, mut squares) = (program.map(sk, Map::Ntt), Vec::new());
    for a in 0..rank {
        for b in a..rank {
            let (x, y) = (hat.slice(DEGREE * a, DEGREE * (a + 1)), hat.slice(DEGREE * b, DEGREE * (b + 1)));
            let z = if a == b { x } else { program.combine(x, Fp::ONE, y, Fp::ONE) };
            let mask = Wires::run(Wire::slot(shape.source(2 * n + DEGREE * squares.len())), DEGREE);
            squares.push(program.square(z, mask));
        }
    }
    Ok(Made { sk, squares, row })
}

/// The shares for receiver h, pair by pair.
fn handed(shape: &Shape, program: &Program, h: usize) -> Secret<Vec<Fp>> {
    let mut out = Secret::new(Vec::with_capacity(shape.handed(h)));
    for j in 0..shape.parties {
        if j != h && shape.grows(h, j) {
            for x in 0..WIDE * BASE / 4 {
                out.push(program.share(Wire::slot(shape.grouped(h, j, x / WIDE, 4 + x % WIDE))));
            }
        } else if j != h {
            for t in 0..BASE {
                out.push(program.share(Wire::slot(shape.grouped(h, j, t / 4, t % 4))));
            }
            for x in 0..WIDE * BASE {
                let (s, a) = (x / WIDE / 4, x / WIDE % 4);
                let place =
                    program.layout.product(shape.grouped(h, j, s, a), shape.grouped(h, j, s, 4 + x % WIDE));
                out.push(program.share(Wire::slot(place)));
            }
        }
    }
    out
}

impl Made {
    /// The shares, once the openings have returned.
    pub fn keep(&self, shape: &Shape, program: &Program) -> Kept {
        let (rank, mut v) = (shape.form.rank(), Secret::new(Vec::with_capacity(shape.form.dealt())));
        v.extend_from_slice(&program.shares_of(self.sk));
        let (mut diagonal, mut at) = (Vec::with_capacity(rank), 0);
        for a in 0..rank {
            diagonal.push(program.shares_of(self.squares[at]));
            at += rank - a;
        }
        at = 0;
        for a in 0..rank {
            for b in a..rank {
                let mut x = program.shares_of(self.squares[at]);
                for i in 0..DEGREE * (a != b) as usize {
                    x[i] = (x[i] - diagonal[a][i] - diagonal[b][i]) * HALF;
                }
                ntt::inverse(&mut x);
                v.extend_from_slice(&x);
                at += 1;
            }
        }
        let mut all = Vec::with_capacity(shape.parties);
        for h in 0..shape.parties {
            all.push(handed(shape, program, h));
        }
        Kept { v, row: self.row[0].keep(program), handed: all }
    }
}
