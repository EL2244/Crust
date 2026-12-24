//! The two programs of key generation on the engine, each run on all helpers with one lane, so that a helper's point
//! of a value is its point of a sharing of degree h.
//!
//! KeyCircuit draws s1 and s2 with FIPS 204's distribution for ML-DSA-65, each coefficient 3 t + t' for two uniform
//! trits and so uniform on [-4, 4], and the 256 bits of rho, in two rounds, as Gyre's key generation does. A trit is
//! drawn from a uniform t: the square of t is kept, its cube opens, and for a cube root s of the cube, t / s is a
//! uniform cube root of unity w, and (w - w^2) / sqrt(-3) lies in {-1, 0, 1}. A bit is (1 + a / s) / 2 for a uniform
//! a whose square opens, and s a root of that square. Spares stand in for draws that open zero. It also keeps 16
//! fresh sharings unopened, from which key generation later opens the coin of its test of form.
//!
//! Sigmas makes sigma_i = K_i * Sigma for every holder i: in each NTT slot p, the product in F = F_{q^11} of the
//! helper's point of K_i at slot p and its point of Sigma at p, one kept show for each of the 11 components.
use crate::extension::{F11, tail};
use crate::field::{HALF, add, cube_root, inverses, low_root, mul, sub};
use crate::key::{N1, N2, V_E};
use crate::shows::{Fresh, Kind, Out, Program, Show};
use alloc::vec::Vec;
use zeroize::Zeroize;

/// Draws for the bits of rho: 256 and 8 spares.
pub const RHO_DRAWS: usize = 264;
/// Coefficients of s1 and s2.
pub const COEFFICIENTS: usize = N1 + N2;
/// Draws for trits: two for each coefficient, and 8 spares.
pub const TRIT_DRAWS: usize = 2 * COEFFICIENTS + 8;
/// Fresh sharings kept for the coin of the test of form: 16 uniform values, as many as the coin has coordinates.
pub const COINS: usize = 16;
/// All fresh sharings that the circuit takes.
pub const FRESH: usize = RHO_DRAWS + TRIT_DRAWS + COINS;
/// The inverse of the root of -3 in field.rs.
pub const INVERSE_ROOT: u32 = 4954113;

/// Key generation's circuit, at one helper or in the clear.
pub struct KeyCircuit {
    round: usize,
    tape: Vec<u32>,
    squares: Vec<u32>,
    rho: Vec<u32>,
    s: Vec<u32>,
    void: bool,
}

impl Default for KeyCircuit {
    fn default() -> Self {
        KeyCircuit::new()
    }
}

impl Drop for KeyCircuit {
    fn drop(&mut self) {
        self.forget();
    }
}

/// Where the coins start on a tape of this length: FRESH - COINS on a whole tape, and the end of any other.
fn coins_from(len: usize) -> usize {
    if len == FRESH { FRESH - COINS } else { len }
}

impl KeyCircuit {
    /// A circuit that has not started.
    pub fn new() -> KeyCircuit {
        KeyCircuit {
            round: 0,
            tape: Vec::new(),
            squares: Vec::new(),
            rho: Vec::new(),
            s: Vec::new(),
            void: false,
        }
    }

    /// Whether an opened value could not come from the circuit (a lie that the check also refuses), or too few
    /// draws were nonzero.
    pub fn void(&self) -> bool {
        self.void || self.rho.len() != 32 || self.s.len() != COEFFICIENTS
    }

    /// The points of the 32 bytes of rho.
    pub fn rho(&self) -> &[u32] {
        &self.rho
    }

    /// The points of s1 (1,280 coefficients) and then s2 (1,536).
    pub fn s(&self) -> &[u32] {
        &self.s
    }

    /// The points of the fresh sharings kept for the coin.
    pub fn coins(&self) -> &[u32] {
        &self.tape[coins_from(self.tape.len())..]
    }

    /// Erases every point.
    pub fn forget(&mut self) {
        self.tape.zeroize();
        self.squares.zeroize();
        self.rho.zeroize();
        self.s.zeroize();
    }

    /// Round 1: the squares of the bits' draws open whole; the squares of the trits' draws are kept.
    fn first(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        self.tape = Vec::with_capacity(FRESH);
        for _ in 0..FRESH {
            self.tape.push(fresh.take());
        }
        let mut out = Vec::with_capacity(RHO_DRAWS + TRIT_DRAWS);
        for i in 0..RHO_DRAWS {
            out.push(Show::product(self.tape[i], self.tape[i], Kind::Open));
        }
        for i in 0..TRIT_DRAWS {
            let t = self.tape[RHO_DRAWS + i];
            out.push(Show::product(t, t, Kind::Keep));
        }
        out
    }

    /// Round 2: the cube of each trit's draw opens whole.
    fn second(&self) -> Vec<Show> {
        let mut out = Vec::with_capacity(TRIT_DRAWS);
        for i in 0..TRIT_DRAWS {
            out.push(Show::product(self.tape[RHO_DRAWS + i], self.squares[i], Kind::Open));
        }
        out
    }

    /// The bits from the opened squares, as 32 bytes of eight bits each, and the kept squares of the trits.
    fn take_first(&mut self, outs: &[Out]) {
        let mut roots = Vec::with_capacity(256);
        let mut places = Vec::with_capacity(256);
        for i in 0..RHO_DRAWS {
            match low_root(lane_of(&outs[i], &mut self.void)) {
                Some(0) => {}
                Some(r) => {
                    if roots.len() < 256 {
                        roots.push(r);
                        places.push(i);
                    }
                }
                None => self.void = true,
            }
        }
        self.squares = Vec::with_capacity(TRIT_DRAWS);
        for i in 0..TRIT_DRAWS {
            self.squares.push(outs[RHO_DRAWS + i].point());
        }
        if roots.len() < 256 {
            self.void = true;
            return;
        }
        let scales = inverses(&roots);
        let mut rho = alloc::vec![0u32; 32];
        for i in 0..256 {
            let bit = mul(add(1, mul(self.tape[places[i]], scales[i])), HALF);
            rho[i / 8] = add(rho[i / 8], mul(1 << (i % 8), bit));
        }
        self.rho = rho;
    }

    /// The trits from the opened cubes, and then the coefficients 3 t + t'.
    fn take_second(&mut self, outs: &[Out]) {
        let mut roots = Vec::with_capacity(2 * COEFFICIENTS);
        let mut places = Vec::with_capacity(2 * COEFFICIENTS);
        for i in 0..TRIT_DRAWS {
            let cube = lane_of(&outs[i], &mut self.void);
            if cube != 0 {
                match cube_root(cube) {
                    Some(s) => {
                        if roots.len() < 2 * COEFFICIENTS {
                            roots.push(s);
                            places.push(i);
                        }
                    }
                    None => self.void = true,
                }
            }
        }
        if roots.len() < 2 * COEFFICIENTS {
            self.void = true;
            return;
        }
        let scales = inverses(&roots);
        let mut trits = Vec::with_capacity(2 * COEFFICIENTS);
        for i in 0..2 * COEFFICIENTS {
            let (t, square, r) = (self.tape[RHO_DRAWS + places[i]], self.squares[places[i]], scales[i]);
            trits.push(mul(sub(mul(t, r), mul(square, mul(r, r))), INVERSE_ROOT));
        }
        self.s = Vec::with_capacity(COEFFICIENTS);
        for c in 0..COEFFICIENTS {
            self.s.push(add(mul(3, trits[2 * c]), trits[2 * c + 1]));
        }
        trits.zeroize();
    }
}

/// The one lane of an opened show, marking the circuit void if the show has another shape.
fn lane_of(out: &Out, void: &mut bool) -> u32 {
    let lanes = out.lanes();
    if lanes.len() == 1 {
        lanes[0]
    } else {
        *void = true;
        0
    }
}

impl Program for KeyCircuit {
    fn fresh(&self) -> usize {
        FRESH
    }

    fn shows(&self) -> [usize; 2] {
        [TRIT_DRAWS, RHO_DRAWS + TRIT_DRAWS]
    }

    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        self.round += 1;
        match self.round {
            1 => self.first(fresh),
            2 => self.second(),
            _ => Vec::new(),
        }
    }

    fn take(&mut self, outs: &[Out]) {
        if self.round == 1 && outs.len() == RHO_DRAWS + TRIT_DRAWS {
            self.take_first(outs);
        } else if self.round == 2 && outs.len() == TRIT_DRAWS && !self.void {
            self.take_second(outs);
        } else {
            self.void = true;
        }
    }
}

/// Key generation's products, at one helper or in the clear.
pub struct Sigmas {
    round: usize,
    k: Vec<Vec<F11>>,
    sigma: Vec<F11>,
    out: Vec<Vec<F11>>,
}

impl Drop for Sigmas {
    fn drop(&mut self) {
        for i in 0..self.k.len() {
            self.k[i].zeroize();
        }
        for i in 0..self.out.len() {
            self.out[i].zeroize();
        }
        self.sigma.zeroize();
    }
}

impl Sigmas {
    /// The products of k[i][p] and sigma[p] for every holder i and slot p: k holds each holder's 256 elements of
    /// K_i at the NTT slots, and sigma the 256 of Sigma.
    pub fn new(k: Vec<Vec<F11>>, sigma: Vec<F11>) -> Sigmas {
        Sigmas { round: 0, k, sigma, out: Vec::new() }
    }

    /// For each holder i, the points of sigma_i, once the products are taken.
    pub fn sigmas(&self) -> &[Vec<F11>] {
        &self.out
    }
}

/// The 11 kept shows of the product a b in F = F_q[Z] / (Z^11 - 2): component c sums a_i b_j over i + j = c and
/// twice a_i b_j over i + j = c + 11.
pub fn product_shows(a: &F11, b: &F11, out: &mut Vec<Show>) {
    for c in 0..11 {
        let mut show = Show::sized(Kind::Keep, 11);
        for i in 0..11 {
            let j = (c + 11 - i) % 11;
            let y = if i > c { mul(tail(11), b.0[j]) } else { b.0[j] };
            show.pair(a.0[i], y);
        }
        out.push(show);
    }
}

impl Program for Sigmas {
    fn fresh(&self) -> usize {
        0
    }

    fn shows(&self) -> [usize; 2] {
        [11 * 256 * self.k.len(), 0]
    }

    fn ask(&mut self, _fresh: &mut Fresh) -> Vec<Show> {
        self.round += 1;
        if self.round != 1 {
            return Vec::new();
        }
        let mut out = Vec::with_capacity(11 * 256 * self.k.len());
        for i in 0..self.k.len() {
            for p in 0..256 {
                product_shows(&self.k[i][p], &self.sigma[p], &mut out);
            }
        }
        out
    }

    fn take(&mut self, outs: &[Out]) {
        if outs.len() != 11 * 256 * self.k.len() {
            return;
        }
        self.out = Vec::with_capacity(self.k.len());
        for i in 0..self.k.len() {
            let mut row = Vec::with_capacity(256);
            for p in 0..256 {
                let mut e = [0u32; 11];
                for c in 0..11 {
                    e[c] = outs[(256 * i + p) * 11 + c].point();
                }
                row.push(crate::extension::Ext(e));
            }
            self.out.push(row);
        }
    }
}

/// The elements of F at the NTT slots of a list of 284 elements' values: values 11 (V_E + p) to 11 (V_E + p) + 10.
pub fn slots_of(values: &[u32]) -> Vec<F11> {
    let mut out = Vec::with_capacity(256);
    for p in 0..256 {
        out.push(F11::at(values, 11 * (V_E + p)));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::ROOT_MINUS_3;
    use crate::shows::run_clear;

    #[test]
    fn the_inverse_root_is_the_inverse() {
        assert_eq!(mul(INVERSE_ROOT, ROOT_MINUS_3), 1);
        assert_ne!(mul(INVERSE_ROOT, add(ROOT_MINUS_3, 1)), 1);
    }

    // In the clear the circuit makes coefficients on [-4, 4] with all nine values, and 32 bytes.
    #[test]
    fn the_circuit_in_the_clear_draws_small_coefficients() {
        let mut circuit = KeyCircuit::new();
        let mut stream = crate::hash::stream(b"gyre-helped/test", &[b"keygen"]);
        assert_eq!(run_clear(&mut circuit, &mut stream), 2);
        assert!(!circuit.void());
        let mut counts = [0usize; 9];
        for c in 0..COEFFICIENTS {
            let v = crate::field::centre(circuit.s()[c]);
            assert!((-4..=4).contains(&v), "coefficient {c} is {v}");
            counts[(v + 4) as usize] += 1;
        }
        for n in counts {
            assert!(n > 200, "{counts:?}");
        }
        for b in 0..32 {
            assert!(circuit.rho()[b] < 256);
        }
        assert!(circuit.rho()[0] != circuit.rho()[1] || circuit.rho()[1] != circuit.rho()[2]);
        assert_eq!(circuit.coins().len(), COINS);
    }

    // A false cube (no cube) voids the circuit; the twin with the true cube does not.
    #[test]
    fn a_false_cube_voids_the_circuit() {
        for lie in [false, true] {
            let mut circuit = KeyCircuit::new();
            let mut values = Vec::new();
            let mut s = crate::hash::stream(b"gyre-helped/test", &[b"cube"]);
            for _ in 0..FRESH {
                values.push(crate::hash::uniform(&mut s));
            }
            let mut fresh = Fresh::of(values);
            let shows = circuit.ask(&mut fresh);
            let mut outs = Vec::new();
            for i in 0..shows.len() {
                let v = shows[i].value();
                outs.push(if shows[i].kind == Kind::Keep {
                    Out::Kept(v)
                } else {
                    Out::Opened(alloc::vec![v], v)
                });
            }
            circuit.take(&outs);
            let shows = circuit.ask(&mut fresh);
            let mut outs = Vec::new();
            for i in 0..shows.len() {
                let mut v = shows[i].value();
                if lie && i == 5 {
                    // The first value from 2 up that is no cube.
                    let mut x = 2u32;
                    while cube_root(x).is_some() {
                        x += 1;
                    }
                    v = x;
                }
                outs.push(Out::Opened(alloc::vec![v], v));
            }
            circuit.take(&outs);
            assert_eq!(circuit.void(), lie);
        }
    }

    // A false square (no square) among the bits of rho voids the circuit; the twin with the true square does not.
    #[test]
    fn a_false_square_voids_the_circuit() {
        for lie in [false, true] {
            let mut circuit = KeyCircuit::new();
            let mut s = crate::hash::stream(b"gyre-helped/test", &[b"square"]);
            let mut fresh = Fresh::of(crate::hash::uniforms(&mut s, FRESH));
            for round in 0..2 {
                let shows = circuit.ask(&mut fresh);
                let mut outs = Vec::new();
                for i in 0..shows.len() {
                    // 5 is no square, so 5 times a square is none.
                    let v = mul(if lie && round == 0 && i == 5 { 5 } else { 1 }, shows[i].value());
                    outs.push(if shows[i].kind == Kind::Keep {
                        Out::Kept(v)
                    } else {
                        Out::Opened(alloc::vec![v], v)
                    });
                }
                circuit.take(&outs);
            }
            assert_eq!(circuit.void(), lie);
        }
    }

    // The 11 shows of a product, in the clear, give the product in F.
    #[test]
    fn product_shows_give_the_product() {
        let a = crate::extension::Ext([3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5]);
        let b = crate::extension::Ext([2, 7, 1, 8, 2, 8, 1, 8, 2, 8, 4]);
        let mut shows = Vec::new();
        product_shows(&a, &b, &mut shows);
        let mut got = [0u32; 11];
        for c in 0..11 {
            got[c] = shows[c].value();
        }
        assert_eq!(crate::extension::Ext(got), a.times(b));
        assert_ne!(crate::extension::Ext(got), a.times(a));
    }
}
