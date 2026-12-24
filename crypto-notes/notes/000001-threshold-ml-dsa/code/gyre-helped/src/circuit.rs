//! The work that helpers do on packed shares before a message. Each lane of a program is one attempt: the program
//! draws the attempt's nonce xi, its masks m, m' and u and its value R, opens D = x - R, and keeps the digits E.
//!
//! The steps are those of section 1 of the proof file, on shares. A *bit* is a pair (a, delta) for a random
//! a whose square opens, with delta = 1 / beta for the root beta of that square in [0, (q - 1) / 2]; its value is
//! (1 + a delta) / 2. A *trit* keeps a^2 and opens a^3 = s^3; its value is (a / s - a^2 / s^2) / sqrt(-3). Each
//! helper computes delta and s from the opened lanes, so a bit or a trit enters a weighted sum as products of a
//! shared value and a public one. With one lane such a sum has degree d, and the program takes its value without a
//! show. With more lanes the public factor differs by lane, so the sum is kept by a show.
//!
//! A lane is *void* if one of its random values is zero (a zero square, cube, range product or character test), or
//! if too few of its candidates pass the range test. The program goes on alike for every lane, and a void lane's
//! outputs mean nothing.
use crate::field::{
    HALF, Q, ROOT_MINUS_3, add, chi, cube_root, inverse, inverses, is_non_residue, low_root, mul, neg,
};
pub(crate) use crate::key::{N1, N2};
use crate::shows::{Fresh, Kind, Out, Program, Show, View, apply};
use alloc::vec;
use alloc::vec::Vec;
use mldsa::ring::Matrix;

/// Candidates for the coefficients of xi, 12 of them spares.
pub const XI_CANDIDATES: usize = N1 + 12;
/// Candidates for the coefficients of R, 14 of them spares.
pub const R_CANDIDATES: usize = N2 + 14;
/// All candidates: those of xi first.
const CANDIDATES: usize = XI_CANDIDATES + R_CANDIDATES;
/// Bits of a candidate, a number below 2^23.
const WIDTH: usize = 23;
/// Where the bits of m (6 a coefficient), u (4), m' (1) and the character tests (3) start after the candidates'.
const M_BITS: usize = WIDTH * CANDIDATES;
const U_BITS: usize = M_BITS + 6 * N1;
const P_BITS: usize = U_BITS + 4 * N2;
const TEST_BITS: usize = P_BITS + N2;
/// All bits.
const BITS: usize = TEST_BITS + 3 * N2;
/// Two trits for each coefficient of m, then two for each of m'.
const TRITS: usize = 2 * N1 + 2 * N2;
/// Three character tests for each coefficient of R: two for wrap, then one for the borrow.
const TESTS: usize = 3 * N2;

/// floor(q / 16), which centres the nonce: y0 = floor(xi / 8) - Y0.
pub const Y0: u32 = 523776;
/// gamma2 of ML-DSA-65.
const GAMMA2: u32 = 261888;
/// The range test keeps 296 + S and 941,781 + S', where S counts the ones among bits 13 to 22 and S' adds the zeros
/// among bits 0 to 12. Their product is a non-square exactly when the 23 bits make a number below q.
const LOW_BASE: u32 = 296;
const HIGH_BASE: u32 = 941781;
/// The constant less 8, and the weights of bit 3 of R and of u, in the borrow's form, which is a nonzero square
/// exactly when R mod 16 - u - wrap is below 0.
const BORROW: [u32; 3] = [48132, 6846142, 3222806];
/// For each 6 bits tau of the threshold, the weights of a wrap test on 6 bits of R after a carry of weight 1:
/// bits 0 to 3, then the constant, then bits 4 and 5. The form is a nonzero square exactly when the 6 bits and the
/// carry are at least tau. The first four weights follow T, U = 1, 1: a bit of tau that is 1 takes U and adds it to
/// T, and one that is 0 takes T and adds it to U. Each row is a constant of its own, which Lean reads faster.
const TABLE: [[u32; 7]; 64] = [
    ROW_0, ROW_1, ROW_2, ROW_3, ROW_4, ROW_5, ROW_6, ROW_7, ROW_8, ROW_9, ROW_10, ROW_11, ROW_12, ROW_13,
    ROW_14, ROW_15, ROW_16, ROW_17, ROW_18, ROW_19, ROW_20, ROW_21, ROW_22, ROW_23, ROW_24, ROW_25, ROW_26,
    ROW_27, ROW_28, ROW_29, ROW_30, ROW_31, ROW_32, ROW_33, ROW_34, ROW_35, ROW_36, ROW_37, ROW_38, ROW_39,
    ROW_40, ROW_41, ROW_42, ROW_43, ROW_44, ROW_45, ROW_46, ROW_47, ROW_48, ROW_49, ROW_50, ROW_51, ROW_52,
    ROW_53, ROW_54, ROW_55, ROW_56, ROW_57, ROW_58, ROW_59, ROW_60, ROW_61, ROW_62, ROW_63,
];
const ROW_0: [u32; 7] = [1, 1, 1, 1, 146, 1, 150];
const ROW_1: [u32; 7] = [1, 2, 2, 2, 505, 8380208, 172946];
const ROW_2: [u32; 7] = [1, 2, 3, 3, 3252, 8379974, 1653460];
const ROW_3: [u32; 7] = [1, 1, 3, 3, 504, 8380209, 429249];
const ROW_4: [u32; 7] = [1, 1, 3, 4, 503, 2307, 1096826];
const ROW_5: [u32; 7] = [1, 2, 3, 5, 7781, 69645, 4015857];
const ROW_6: [u32; 7] = [1, 2, 2, 5, 502, 8416, 1368654];
const ROW_7: [u32; 7] = [1, 1, 1, 4, 231, 65, 335750];
const ROW_8: [u32; 7] = [1, 1, 1, 4, 464, 8380249, 2011769];
const ROW_9: [u32; 7] = [1, 2, 2, 5, 500, 8418, 1368656];
const ROW_10: [u32; 7] = [1, 2, 3, 5, 9103, 8380232, 98043];
const ROW_11: [u32; 7] = [1, 1, 3, 4, 462, 2350, 846025];
const ROW_12: [u32; 7] = [1, 1, 3, 3, 462, 8380251, 3350168];
const ROW_13: [u32; 7] = [1, 2, 3, 3, 2101, 708, 892365];
const ROW_14: [u32; 7] = [1, 2, 2, 2, 462, 8380251, 1256583];
const ROW_15: [u32; 7] = [1, 1, 1, 1, 39, 108, 2668];
const ROW_16: [u32; 7] = [1, 1, 1, 1, 133, 13, 167];
const ROW_17: [u32; 7] = [1, 2, 2, 2, 1463, 8379459, 70229];
const ROW_18: [u32; 7] = [1, 2, 3, 3, 1463, 1789, 1098713];
const ROW_19: [u32; 7] = [1, 1, 3, 3, 1463, 8379458, 70229];
const ROW_20: [u32; 7] = [1, 1, 3, 4, 1463, 8379457, 70229];
const ROW_21: [u32; 7] = [1, 2, 3, 5, 34050, 1540, 4088076];
const ROW_22: [u32; 7] = [1, 2, 2, 5, 1463, 34127, 2546529];
const ROW_23: [u32; 7] = [1, 1, 1, 4, 1463, 8379185, 9787];
const ROW_24: [u32; 7] = [1, 1, 1, 4, 1463, 8379418, 53110];
const ROW_25: [u32; 7] = [1, 2, 2, 5, 1463, 18922, 2627046];
const ROW_26: [u32; 7] = [1, 2, 3, 5, 34050, 8371565, 1379227];
const ROW_27: [u32; 7] = [1, 1, 3, 4, 1463, 8379416, 2079262];
const ROW_28: [u32; 7] = [1, 1, 3, 3, 1463, 8379416, 1581087];
const ROW_29: [u32; 7] = [1, 2, 3, 3, 1463, 638, 520207];
const ROW_30: [u32; 7] = [1, 2, 2, 2, 1463, 8379416, 104646];
const ROW_31: [u32; 7] = [1, 1, 1, 1, 133, 8380323, 4326];
const ROW_32: [u32; 7] = [1, 1, 1, 1, 133, 30, 2338];
const ROW_33: [u32; 7] = [1, 2, 2, 2, 1463, 2, 1344];
const ROW_34: [u32; 7] = [1, 2, 3, 3, 1463, 10016, 6684438];
const ROW_35: [u32; 7] = [1, 1, 3, 3, 1463, 636, 972750];
const ROW_36: [u32; 7] = [1, 1, 3, 4, 1463, 14750, 7649388];
const ROW_37: [u32; 7] = [1, 2, 3, 5, 34050, 41550, 1301968];
const ROW_38: [u32; 7] = [1, 2, 2, 5, 1463, 31003, 4323472];
const ROW_39: [u32; 7] = [1, 1, 1, 4, 1463, 636, 58943];
const ROW_40: [u32; 7] = [1, 1, 1, 4, 1463, 636, 670002];
const ROW_41: [u32; 7] = [1, 2, 2, 5, 1463, 31003, 3083543];
const ROW_42: [u32; 7] = [1, 2, 3, 5, 34050, 95901, 7190490];
const ROW_43: [u32; 7] = [1, 1, 3, 4, 1463, 14750, 3011177];
const ROW_44: [u32; 7] = [1, 1, 3, 3, 1463, 636, 2947994];
const ROW_45: [u32; 7] = [1, 2, 3, 3, 1463, 10016, 2015230];
const ROW_46: [u32; 7] = [1, 2, 2, 2, 1463, 636, 92415];
const ROW_47: [u32; 7] = [1, 1, 1, 1, 133, 30, 1242];
const ROW_48: [u32; 7] = [1, 1, 1, 1, 133, 30, 1241];
const ROW_49: [u32; 7] = [1, 2, 2, 2, 1463, 636, 227567];
const ROW_50: [u32; 7] = [1, 2, 3, 3, 1463, 10016, 413710];
const ROW_51: [u32; 7] = [1, 1, 3, 3, 1463, 636, 227566];
const ROW_52: [u32; 7] = [1, 1, 3, 4, 1463, 15023, 1594886];
const ROW_53: [u32; 7] = [1, 2, 3, 5, 34050, 157892, 5481005];
const ROW_54: [u32; 7] = [1, 2, 2, 5, 1463, 44766, 1825912];
const ROW_55: [u32; 7] = [1, 1, 1, 4, 1463, 636, 161278];
const ROW_56: [u32; 7] = [1, 1, 1, 4, 1463, 636, 43934];
const ROW_57: [u32; 7] = [1, 2, 2, 5, 1463, 31003, 7807543];
const ROW_58: [u32; 7] = [1, 2, 3, 5, 34050, 203514, 5965336];
const ROW_59: [u32; 7] = [1, 1, 3, 4, 1463, 10016, 4328969];
const ROW_60: [u32; 7] = [1, 1, 3, 3, 1463, 636, 1007530];
const ROW_61: [u32; 7] = [1, 2, 3, 3, 1463, 10016, 6321033];
const ROW_62: [u32; 7] = [1, 2, 2, 2, 1463, 2, 637];
const ROW_63: [u32; 7] = [1, 1, 1, 1, 133, 30, 6038];
/// The column of TABLE that weighs bit i of a wrap test.
const COLUMN: [usize; 6] = [0, 1, 2, 3, 5, 6];

/// The rounds of the program, counted here from 0 (the comments on the functions count from 1). Each test of
/// wrap or borrow takes two: its form is kept, then tested. With one lane, rounds 4, 6, 8, 10 and 12 hold
/// only sums, which are taken at once, so the program makes 8 rounds; with more lanes it makes 13.
const SQUARES: usize = 0; // bits open a^2; trits keep a^2; each character test keeps t^2
const CUBES: usize = 1; // trits open a^3; candidates keep their two sums; each character test keeps a
const TIMES: usize = 2; // candidates keep t P1 and t P2
const RANGE: usize = 3; // candidates open t^2 P1 P2, and each lane picks its candidates
const VALUES: usize = 4; // keep xi, R and y0 - m
const OPEN_D: usize = 5; // open D
const FORMS: usize = 6; // 6 to 11: keep the form of test g at 6 + 2g, and open its test at 7 + 2g
const DIGITS: usize = 12; // keep E
const DONE: usize = 13;

/// Where a show's result goes, by index.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Dest {
    Square(usize),
    TritSquare(usize),
    Cube(usize),
    TestSquare(usize),
    TestA(usize),
    Sum(usize),
    Times(usize),
    Range(usize),
    Xi(usize),
    R(usize),
    Short(usize),
    D(usize),
    Form(usize),
    Test(usize),
    E(usize),
}

/// A fault planted for a control test: the range test passes every candidate, or wrap is left out.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    NoRange,
    NoWrap,
}

/// What a program leaves at one helper: its points of the outputs, and what opened.
pub struct Ready {
    /// The nonce xi, 1280 points at degree d.
    pub xi: Vec<u32>,
    /// x = D + R, 1536 points at degree d.
    pub x: Vec<u32>,
    /// The digits E on [0, 15], 1536 points at degree d.
    pub e: Vec<u32>,
    /// The mask m as field elements of [-292, 283], 1280 points at degree at most 2d.
    pub m: Vec<u32>,
    /// For each lane, the 1536 opened values of D.
    pub d: Vec<Vec<u32>>,
    /// For each lane, whether it is void.
    pub void: Vec<bool>,
    /// The key under which the attempts were made, whose matrix A they used (zeros when made without one).
    pub kid: crate::hash::Digest,
}

impl Drop for Ready {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.xi);
        zeroize::Zeroize::zeroize(&mut self.x);
        zeroize::Zeroize::zeroize(&mut self.e);
        zeroize::Zeroize::zeroize(&mut self.m);
    }
}

/// The program that prepares one attempt in each lane, at one helper.
pub struct Attempts {
    view: View,
    lanes: usize,
    a: Matrix,
    round: usize,
    /// Where the results of the shows of this round go.
    dests: Vec<Dest>,
    /// The lanes opened in this round, lane s of show i at i * lanes + s.
    opened: Vec<u32>,
    /// For each bit: its a, the lanes of delta, and this helper's point of delta.
    bit: Vec<u32>,
    delta: Vec<u32>,
    delta_point: Vec<u32>,
    /// For each bit of a character test, the lanes of its root beta.
    root: Vec<u32>,
    /// For each trit: a, a^2, and the points of 1 / (s sqrt(-3)) and of 1 / (s^2 sqrt(-3)).
    trit: Vec<u32>,
    trit_square: Vec<u32>,
    over_s: Vec<u32>,
    over_s2: Vec<u32>,
    /// For each candidate: its t, its sums P1 and P2, and t P1 and t P2.
    t: Vec<u32>,
    sums: Vec<u32>,
    times: Vec<u32>,
    /// For each character test: t^2 and a = t^2 (2 a0 + 3 beta).
    test_square: Vec<u32>,
    test_a: Vec<u32>,
    /// The form of the character test of this round, for each coefficient of R.
    form: Vec<u32>,
    /// For each coefficient of xi and of R, the candidate that each lane picked (coefficient c, lane s at c * lanes
    /// + s), and whether all lanes picked the same one.
    pick_xi: Vec<usize>,
    pick_r: Vec<usize>,
    same_xi: Vec<bool>,
    same_r: Vec<bool>,
    xi: Vec<u32>,
    r: Vec<u32>,
    /// y0 - m for each coefficient of the nonce.
    short: Vec<u32>,
    /// The opened lanes of D, coefficient j and lane s at j * lanes + s.
    d: Vec<u32>,
    e: Vec<u32>,
    void: Vec<bool>,
    /// Whether ready has given the outputs out.
    handed: bool,
    /// The key whose matrix the attempts use, when made by for_key.
    kid: crate::hash::Digest,
    #[cfg(test)]
    plant: Plant,
}

impl Drop for Attempts {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.bit);
        zeroize::Zeroize::zeroize(&mut self.trit);
        zeroize::Zeroize::zeroize(&mut self.trit_square);
        zeroize::Zeroize::zeroize(&mut self.t);
        zeroize::Zeroize::zeroize(&mut self.sums);
        zeroize::Zeroize::zeroize(&mut self.times);
        zeroize::Zeroize::zeroize(&mut self.test_square);
        zeroize::Zeroize::zeroize(&mut self.test_a);
        zeroize::Zeroize::zeroize(&mut self.form);
        zeroize::Zeroize::zeroize(&mut self.xi);
        zeroize::Zeroize::zeroize(&mut self.r);
        zeroize::Zeroize::zeroize(&mut self.short);
        zeroize::Zeroize::zeroize(&mut self.e);
    }
}

impl Attempts {
    /// Attempts under a key: its matrix A, and its kid, which the outputs carry so that a sender of another key
    /// refuses them.
    pub fn for_key(view: View, public: &crate::key::Public) -> Attempts {
        let mut p = Attempts::new(view, &public.stock.a);
        p.kid = public.kid;
        p
    }

    /// A program at the helper with this view, for the public matrix A, with no key named: its outputs carry a kid
    /// of zeros, which no sender takes.
    pub fn new(view: View, a: &Matrix) -> Attempts {
        let k = view.lanes();
        Attempts {
            view,
            lanes: k,
            a: a.clone(),
            round: SQUARES,
            dests: Vec::new(),
            opened: Vec::new(),
            bit: vec![0; BITS],
            delta: vec![0; BITS * k],
            delta_point: vec![0; BITS],
            root: vec![0; TESTS * k],
            trit: vec![0; TRITS],
            trit_square: vec![0; TRITS],
            over_s: vec![0; TRITS],
            over_s2: vec![0; TRITS],
            t: vec![0; CANDIDATES],
            sums: vec![0; 2 * CANDIDATES],
            times: vec![0; 2 * CANDIDATES],
            test_square: vec![0; TESTS],
            test_a: vec![0; TESTS],
            form: vec![0; N2],
            pick_xi: vec![0; N1 * k],
            pick_r: vec![0; N2 * k],
            same_xi: vec![true; N1],
            same_r: vec![true; N2],
            xi: vec![0; N1],
            r: vec![0; N2],
            short: vec![0; N1],
            d: vec![0; N2 * k],
            e: vec![0; N2],
            void: vec![false; k],
            handed: false,
            kid: [0; 64],
            #[cfg(test)]
            plant: Plant::None,
        }
    }

    /// The same program with a planted fault.
    #[cfg(test)]
    pub(crate) fn planted(view: View, a: &Matrix, plant: Plant) -> Attempts {
        let mut p = Attempts::new(view, a);
        p.plant = plant;
        p
    }

    /// Whether wrap enters the borrow and E. A control test leaves it out.
    #[cfg(not(test))]
    fn with_wrap(&self) -> bool {
        true
    }

    #[cfg(test)]
    fn with_wrap(&self) -> bool {
        self.plant != Plant::NoWrap
    }

    /// Whether the program has made all its shows.
    pub fn done(&self) -> bool {
        self.round >= DONE
    }

    /// The outputs, once the program is done: x and m are formed here from the shares that it holds. They are given
    /// out once. A call before the program is done, or a second call, gives empty outputs, which no sender takes.
    /// The caller moves the outputs into one sender and never copies them.
    pub fn ready(&mut self) -> Ready {
        ct::wiped!(crate::STACK, {
            let k = self.lanes;
            if self.handed || !self.done() {
                let void = if self.handed { vec![true; k] } else { self.void.clone() };
                return Ready {
                    xi: Vec::new(),
                    x: Vec::new(),
                    e: Vec::new(),
                    m: Vec::new(),
                    d: Vec::new(),
                    void,
                    kid: self.kid,
                };
            }
            self.handed = true;
            let mut x = Vec::with_capacity(N2);
            for j in 0..N2 {
                x.push(add(self.view.at(&self.d[j * k..(j + 1) * k]), self.r[j]));
            }
            let mut m = Vec::with_capacity(N1);
            for c in 0..N1 {
                m.push(self.mask(c).value());
            }
            let mut d = Vec::with_capacity(k);
            for s in 0..k {
                let mut row = Vec::with_capacity(N2);
                for j in 0..N2 {
                    row.push(self.d[j * k + s]);
                }
                d.push(row);
            }
            Ready { xi: self.xi.clone(), x, e: self.e.clone(), m, d, void: self.void.clone(), kid: self.kid }
        })
    }

    /// Adds weight times a bit whose delta this helper holds as a point: a pair and a constant.
    fn add_bit(&self, show: &mut Show, b: usize, weight: u32) {
        let half = mul(weight, HALF);
        show.pair(self.bit[b], mul(half, self.delta_point[b]));
        show.plus(half);
    }

    /// Adds weight times a trit: two pairs.
    fn add_trit(&self, show: &mut Show, t: usize, weight: u32) {
        show.pair(self.trit[t], mul(weight, self.over_s[t]));
        show.pair(self.trit_square[t], mul(neg(weight), self.over_s2[t]));
    }

    /// Adds weight times bit i of the candidate that each lane picked for coefficient c of the table picks. Where all
    /// lanes picked one candidate this is one pair.
    fn add_picked(&self, show: &mut Show, picks: &[usize], same: bool, c: usize, i: usize, weight: u32) {
        if same {
            self.add_bit(show, WIDTH * picks[c * self.lanes] + i, weight);
        } else {
            let weights = vec![weight; self.lanes];
            self.add_picked_lanes(show, picks, c, i, &weights);
        }
    }

    /// Adds weights_s times bit i of the candidate that lane s picked for coefficient c: one pair for each candidate
    /// that some lane picked, whose public factor is zero in the other lanes.
    fn add_picked_lanes(&self, show: &mut Show, picks: &[usize], c: usize, i: usize, weights: &[u32]) {
        let k = self.lanes;
        let row = c * k;
        let mut half = vec![0; k];
        for s in 0..k {
            half[s] = mul(weights[s], HALF);
        }
        show.plus(self.view.at(&half));
        let mut factor = vec![0; k];
        for s in 0..k {
            let j = picks[row + s];
            let mut first = true;
            for u in 0..s {
                if picks[row + u] == j {
                    first = false;
                }
            }
            if first {
                let b = WIDTH * j + i;
                for u in 0..k {
                    factor[u] = if picks[row + u] == j { mul(half[u], self.delta[b * k + u]) } else { 0 };
                }
                show.pair(self.bit[b], self.view.at(&factor));
            }
        }
    }

    /// The mask m = 3 t0 + t1 + 9 (v - 32) of coefficient c below 1,280, for a six-bit number v, on
    /// [-292, 283], as an unsent sum (empty for a larger c). After round 2 its value at this helper is a
    /// point of degree d + k - 1, and a kept show of it comes back at degree d.
    pub fn mask(&self, c: usize) -> Show {
        let mut show = Show::new(Kind::Keep);
        if c >= N1 {
            return show;
        }
        show.plus(neg(288));
        for i in 0..6 {
            self.add_bit(&mut show, M_BITS + 6 * c + i, 9 << i);
        }
        self.add_trit(&mut show, 2 * c, 3);
        self.add_trit(&mut show, 2 * c + 1, 1);
        show
    }

    /// Adds a show to the round.
    fn push(&mut self, shows: &mut Vec<Show>, show: Show, dest: Dest) {
        shows.push(show);
        self.dests.push(dest);
    }

    /// Keeps a sum of bits and trits by public weights. With one lane it has degree d already, and its value is taken
    /// at once without a show.
    fn keep_sum(&mut self, shows: &mut Vec<Show>, show: Show, dest: Dest) {
        if self.lanes == 1 {
            self.store(dest, show.value());
        } else {
            self.push(shows, show, dest);
        }
    }

    /// Writes a kept point where it belongs.
    fn store(&mut self, dest: Dest, point: u32) {
        match dest {
            Dest::TritSquare(i) => self.trit_square[i] = point,
            Dest::TestSquare(i) => self.test_square[i] = point,
            Dest::TestA(i) => self.test_a[i] = point,
            Dest::Sum(i) => self.sums[i] = point,
            Dest::Times(i) => self.times[i] = point,
            Dest::Xi(i) => self.xi[i] = point,
            Dest::R(i) => self.r[i] = point,
            Dest::Short(i) => self.short[i] = point,
            Dest::Form(i) => self.form[i] = point,
            Dest::E(i) => self.e[i] = point,
            Dest::Square(_) | Dest::Cube(_) | Dest::Range(_) | Dest::D(_) | Dest::Test(_) => {}
        }
    }

    /// The index of an opened show in this round, or None for a kept one.
    fn opened_index(dest: Dest) -> Option<usize> {
        match dest {
            Dest::Square(i) | Dest::Cube(i) | Dest::Range(i) | Dest::D(i) | Dest::Test(i) => Some(i),
            _ => None,
        }
    }

    /// Writes opened lanes. A missing lane or one that is no field element voids its lane.
    fn open(&mut self, dest: Dest, lanes: &[u32]) {
        if let Some(i) = Attempts::opened_index(dest) {
            let k = self.lanes;
            for s in 0..k {
                let v = if s < lanes.len() { ct::open(lanes[s]) } else { Q };
                if v >= Q {
                    self.void[s] = true;
                    self.opened[i * k + s] = 0;
                } else {
                    self.opened[i * k + s] = v;
                }
            }
        }
    }

    /// Round 1: bits open their squares; trits keep a^2; each character test keeps t^2. All fresh values enter here.
    fn squares(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        for i in 0..BITS {
            self.bit[i] = fresh.take();
        }
        for i in 0..TRITS {
            self.trit[i] = fresh.take();
        }
        for j in 0..CANDIDATES {
            self.t[j] = fresh.take();
        }
        self.opened = vec![0; BITS * self.lanes];
        let mut shows = Vec::with_capacity(BITS + TRITS + TESTS);
        for i in 0..BITS {
            self.push(&mut shows, Show::product(self.bit[i], self.bit[i], Kind::Open), Dest::Square(i));
        }
        for i in 0..TRITS {
            self.push(&mut shows, Show::product(self.trit[i], self.trit[i], Kind::Keep), Dest::TritSquare(i));
        }
        for g in 0..TESTS {
            let t = fresh.take();
            self.push(&mut shows, Show::product(t, t, Kind::Keep), Dest::TestSquare(g));
        }
        shows
    }

    /// Round 2: trits open their cubes; candidates keep P1 = 296 + S and P2 = 941,781 + S'; each character test keeps
    /// a = t^2 (2 a0 + 3 beta0) for its bit (a0, beta0).
    fn cubes(&mut self) -> Vec<Show> {
        let k = self.lanes;
        self.opened = vec![0; TRITS * k];
        let mut shows = Vec::with_capacity(TRITS + 2 * CANDIDATES + TESTS);
        for i in 0..TRITS {
            self.push(
                &mut shows,
                Show::product(self.trit[i], self.trit_square[i], Kind::Open),
                Dest::Cube(i),
            );
        }
        for j in 0..CANDIDATES {
            let mut low = Show::new(Kind::Keep);
            let mut high = Show::new(Kind::Keep);
            low.plus(LOW_BASE);
            high.plus(HIGH_BASE + 13);
            for i in 13..WIDTH {
                self.add_bit(&mut low, WIDTH * j + i, 1);
                self.add_bit(&mut high, WIDTH * j + i, 1);
            }
            for i in 0..13 {
                self.add_bit(&mut high, WIDTH * j + i, Q - 1);
            }
            self.keep_sum(&mut shows, low, Dest::Sum(2 * j));
            self.keep_sum(&mut shows, high, Dest::Sum(2 * j + 1));
        }
        for g in 0..TESTS {
            let beta = self.view.at(&self.root[g * k..(g + 1) * k]);
            let factor = add(mul(2, self.bit[TEST_BITS + g]), mul(3, beta));
            self.push(&mut shows, Show::product(self.test_square[g], factor, Kind::Keep), Dest::TestA(g));
        }
        shows
    }

    /// Round 3: candidates keep t P1 and t P2.
    fn times(&mut self) -> Vec<Show> {
        let mut shows = Vec::with_capacity(2 * CANDIDATES);
        for j in 0..CANDIDATES {
            for h in 0..2 {
                let show = Show::product(self.t[j], self.sums[2 * j + h], Kind::Keep);
                self.push(&mut shows, show, Dest::Times(2 * j + h));
            }
        }
        shows
    }

    /// Round 4: candidates open t^2 P1 P2, a non-square exactly if the candidate is below q.
    fn range(&mut self) -> Vec<Show> {
        self.opened = vec![0; CANDIDATES * self.lanes];
        let mut shows = Vec::with_capacity(CANDIDATES);
        for j in 0..CANDIDATES {
            let show = Show::product(self.times[2 * j], self.times[2 * j + 1], Kind::Open);
            self.push(&mut shows, show, Dest::Range(j));
        }
        shows
    }

    /// Round 5: keep xi and R from the picked candidates, and y0 - m, which A then reads on points.
    fn values(&mut self) -> Vec<Show> {
        let mut shows = Vec::with_capacity(2 * N1 + N2);
        for c in 0..N1 {
            let mut xi = Show::new(Kind::Keep);
            for i in 0..WIDTH {
                self.add_picked(&mut xi, &self.pick_xi, self.same_xi[c], c, i, 1 << i);
            }
            self.keep_sum(&mut shows, xi, Dest::Xi(c));
        }
        for j in 0..N2 {
            let mut r = Show::new(Kind::Keep);
            for i in 0..WIDTH {
                self.add_picked(&mut r, &self.pick_r, self.same_r[j], j, i, 1 << i);
            }
            self.keep_sum(&mut shows, r, Dest::R(j));
        }
        for c in 0..N1 {
            let short = self.short_of(c);
            self.keep_sum(&mut shows, short, Dest::Short(c));
        }
        shows
    }

    /// y0 - m = (sum of 2^(i - 3) times bit i for i from 3 to 22) - Y0 - m for coefficient c.
    fn short_of(&self, c: usize) -> Show {
        let mut show = Show::new(Kind::Keep);
        show.plus(add(288, Q - Y0));
        for i in 3..WIDTH {
            self.add_picked(&mut show, &self.pick_xi, self.same_xi[c], c, i, 1 << (i - 3));
        }
        for i in 0..6 {
            self.add_bit(&mut show, M_BITS + 6 * c + i, neg(9 << i));
        }
        self.add_trit(&mut show, 2 * c, neg(3));
        self.add_trit(&mut show, 2 * c + 1, neg(1));
        show
    }

    /// Round 6: open D = 16 (A (y0 - m) + m' + gamma2) + u - R, with m' = 3 t0 + t1 + 9 b - 5 on [-9, 8] and u the
    /// number of four bits.
    fn open_d(&mut self) -> Vec<Show> {
        self.opened = vec![0; N2 * self.lanes];
        let mut ay = apply(&self.a, &self.short);
        let constant = add(mul(16, GAMMA2), neg(80));
        let mut shows = Vec::with_capacity(N2);
        for j in 0..N2 {
            let mut show = Show::new(Kind::Open);
            show.plus(add(mul(16, ay[j]), constant));
            show.plus(neg(self.r[j]));
            self.add_trit(&mut show, 2 * N1 + 2 * j, 48);
            self.add_trit(&mut show, 2 * N1 + 2 * j + 1, 16);
            self.add_bit(&mut show, P_BITS + j, 144);
            for i in 0..4 {
                self.add_bit(&mut show, U_BITS + 4 * j + i, 1 << i);
            }
            self.push(&mut shows, show, Dest::D(j));
        }
        zeroize::Zeroize::zeroize(&mut ay);
        shows
    }

    /// The threshold theta = floor((q - D + 512) / 1024) of coefficient j in lane s, so that wrap = [R / 1024 >= theta].
    fn theta(&self, j: usize, s: usize) -> u32 {
        (Q - self.d[j * self.lanes + s] + 512) >> 10
    }

    /// The form of character test g for coefficient j of R. Tests 0 and 1 compare bits 10 to 22 of R with theta:
    /// test 0 takes bit 10 as its carry where theta is odd (and 1 where it is even) and bits 11 to 16; test 1 takes
    /// the result of test 0 as its carry and bits 17 to 22, and gives wrap. Test 2 gives the borrow
    /// B = [R mod 16 - u - wrap < 0].
    fn form_of(&self, g: usize, j: usize) -> Show {
        let mut show = Show::new(Kind::Keep);
        if g == 2 {
            self.borrow_form(&mut show, j);
            return show;
        }
        let k = self.lanes;
        let mut tau = vec![0; k];
        let mut constant = vec![0; k];
        let mut carry = vec![0; k];
        for s in 0..k {
            let theta = self.theta(j, s);
            tau[s] = if g == 0 { ((theta >> 1) & 63) as usize } else { (theta >> 7) as usize };
            carry[s] = theta & 1;
            constant[s] = TABLE[tau[s]][4];
            if g == 0 {
                constant[s] = add(constant[s], 1 - carry[s]);
            }
        }
        show.plus(self.view.at(&constant));
        if g == 0 {
            self.add_picked_lanes(&mut show, &self.pick_r, j, 10, &carry);
        } else {
            self.add_bit(&mut show, TEST_BITS + 3 * j, 1);
        }
        let first = if g == 0 { 11 } else { 17 };
        let mut weights = vec![0; k];
        for i in 0..6 {
            for s in 0..k {
                weights[s] = TABLE[tau[s]][COLUMN[i]];
            }
            self.add_picked_lanes(&mut show, &self.pick_r, j, first + i, &weights);
        }
        show
    }

    /// The borrow's form: BORROW[0] + 8 + (R mod 8) + BORROW[1] R_3 - (u mod 8) + BORROW[2] u_3 - wrap.
    fn borrow_form(&self, show: &mut Show, j: usize) {
        let wrap = self.with_wrap();
        show.plus(add(BORROW[0], 8));
        for i in 0..3 {
            self.add_picked(show, &self.pick_r, self.same_r[j], j, i, 1 << i);
            self.add_bit(show, U_BITS + 4 * j + i, neg(1 << i));
        }
        self.add_picked(show, &self.pick_r, self.same_r[j], j, 3, BORROW[1]);
        self.add_bit(show, U_BITS + 4 * j + 3, BORROW[2]);
        if wrap {
            self.add_bit(show, TEST_BITS + 3 * j + 1, neg(1));
        }
    }

    /// Rounds 7, 9 and 11: keep the form of character test g.
    fn forms(&mut self, g: usize) -> Vec<Show> {
        let mut shows = Vec::with_capacity(N2);
        for j in 0..N2 {
            let form = self.form_of(g, j);
            self.keep_sum(&mut shows, form, Dest::Form(j));
        }
        shows
    }

    /// Rounds 8, 10 and 12: open a times the form for character test g. With a = t^2 (2 a0 + 3 beta0) and 5 a
    /// non-square, its character and beta0's give [form is a square] as the bit (a0, -chi(g) chi(beta0) / beta0).
    fn tests(&mut self, g: usize) -> Vec<Show> {
        self.opened = vec![0; N2 * self.lanes];
        let mut shows = Vec::with_capacity(N2);
        for j in 0..N2 {
            let show = Show::product(self.test_a[3 * j + g], self.form[j], Kind::Open);
            self.push(&mut shows, show, Dest::Test(j));
        }
        shows
    }

    /// Round 13: keep E = R mod 16 - u - wrap + 16 B, on [0, 15].
    fn digits(&mut self) -> Vec<Show> {
        let wrap = self.with_wrap();
        let mut shows = Vec::with_capacity(N2);
        for j in 0..N2 {
            let mut show = Show::new(Kind::Keep);
            for i in 0..4 {
                self.add_picked(&mut show, &self.pick_r, self.same_r[j], j, i, 1 << i);
                self.add_bit(&mut show, U_BITS + 4 * j + i, neg(1 << i));
            }
            if wrap {
                self.add_bit(&mut show, TEST_BITS + 3 * j + 1, neg(1));
            }
            self.add_bit(&mut show, TEST_BITS + 3 * j + 2, 16);
            self.keep_sum(&mut shows, show, Dest::E(j));
        }
        shows
    }

    /// The shows of the current round. With one lane a round may have none, as its sums are taken at once.
    fn build(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        let round = self.round;
        if round == SQUARES {
            self.squares(fresh)
        } else if round == CUBES {
            self.cubes()
        } else if round == TIMES {
            self.times()
        } else if round == RANGE {
            self.range()
        } else if round == VALUES {
            self.values()
        } else if round == OPEN_D {
            self.open_d()
        } else if round < DIGITS {
            if (round - FORMS) % 2 == 0 {
                self.forms((round - FORMS) / 2)
            } else {
                self.tests((round - FORMS) / 2)
            }
        } else if round == DIGITS {
            self.digits()
        } else {
            Vec::new()
        }
    }

    /// After round 1: the root of each opened square in [0, (q - 1) / 2] and its inverse. A zero square, or a value
    /// that is no square, voids its lane.
    fn roots(&mut self) {
        let k = self.lanes;
        let mut roots = vec![0; BITS * k];
        for i in 0..BITS * k {
            roots[i] = match low_root(self.opened[i]) {
                Some(r) => r,
                None => 0,
            };
            if roots[i] == 0 {
                self.void[i % k] = true;
            }
        }
        self.delta = inverses(&roots);
        for i in 0..BITS {
            self.delta_point[i] = self.view.at(&self.delta[i * k..(i + 1) * k]);
        }
        for g in 0..TESTS * k {
            self.root[g] = roots[TEST_BITS * k + g];
        }
    }

    /// After round 2: a cube root s of each opened cube, and the points of 1 / (s sqrt(-3)) and 1 / (s^2 sqrt(-3)).
    fn cube_roots(&mut self) {
        let k = self.lanes;
        let mut s = vec![0; TRITS * k];
        for i in 0..TRITS * k {
            s[i] = match cube_root(self.opened[i]) {
                Some(r) => r,
                None => 0,
            };
            if s[i] == 0 {
                self.void[i % k] = true;
            }
        }
        let inverse_s = inverses(&s);
        let scale = inverse(ROOT_MINUS_3);
        let mut one = vec![0; k];
        let mut two = vec![0; k];
        for t in 0..TRITS {
            for u in 0..k {
                let v = inverse_s[t * k + u];
                one[u] = mul(scale, v);
                two[u] = mul(one[u], v);
            }
            self.over_s[t] = self.view.at(&one);
            self.over_s2[t] = self.view.at(&two);
        }
    }

    /// After round 4: each lane picks the first candidates that pass the range test, 1280 for xi and 1536 for R. A
    /// zero product, or too few passing candidates, voids the lane. A void lane takes the picks of the first live
    /// lane, so that it adds no pairs to the later shows.
    fn choose(&mut self) {
        let k = self.lanes;
        let mut pass = vec![false; CANDIDATES * k];
        for i in 0..CANDIDATES * k {
            if self.opened[i] == 0 {
                self.void[i % k] = true;
            }
            pass[i] = is_non_residue(self.opened[i]);
            #[cfg(test)]
            if self.plant == Plant::NoRange {
                pass[i] = true;
            }
        }
        for s in 0..k {
            let whole_xi = pick_lane(&pass, k, s, 0, XI_CANDIDATES, N1, &mut self.pick_xi);
            let whole_r = pick_lane(&pass, k, s, XI_CANDIDATES, R_CANDIDATES, N2, &mut self.pick_r);
            if !whole_xi || !whole_r {
                self.void[s] = true;
            }
        }
        let mut live = k;
        for s in 0..k {
            if live == k && !self.void[s] {
                live = s;
            }
        }
        for s in 0..k {
            if self.void[s] {
                copy_picks(&mut self.pick_xi, k, s, live, 0, N1);
                copy_picks(&mut self.pick_r, k, s, live, XI_CANDIDATES, N2);
            }
        }
        self.same_xi = all_same(&self.pick_xi, k, N1);
        self.same_r = all_same(&self.pick_r, k, N2);
    }

    /// After the test of character test g: its bit becomes (a0, -chi(g) chi(beta0) / beta0). A zero voids its lane.
    fn characters(&mut self, g: usize) {
        let k = self.lanes;
        for j in 0..N2 {
            let b = TEST_BITS + 3 * j + g;
            for s in 0..k {
                let v = self.opened[j * k + s];
                if v == 0 {
                    self.void[s] = true;
                }
                let sign = mul(chi(v), chi(self.root[(3 * j + g) * k + s]));
                self.delta[b * k + s] = neg(mul(sign, self.delta[b * k + s]));
            }
            self.delta_point[b] = self.view.at(&self.delta[b * k..(b + 1) * k]);
        }
    }

    /// The work after a round's results are in, and the step to the next round.
    fn settle(&mut self) {
        let round = self.round;
        if round == SQUARES {
            self.roots();
        } else if round == CUBES {
            self.cube_roots();
        } else if round == RANGE {
            self.choose();
        } else if round == OPEN_D {
            for i in 0..N2 * self.lanes {
                self.d[i] = self.opened[i];
            }
        } else if round > OPEN_D && round < DIGITS && (round - FORMS) % 2 == 1 {
            self.characters((round - FORMS) / 2);
        }
        self.round += 1;
    }
}

/// Lane s picks the first n of the count candidates from place from on that pass, and says whether it found n. The
/// rest are filled in order.
fn pick_lane(
    pass: &[bool],
    k: usize,
    s: usize,
    from: usize,
    count: usize,
    n: usize,
    picks: &mut [usize],
) -> bool {
    let mut found = 0;
    for j in from..from + count {
        if found < n && pass[j * k + s] {
            picks[found * k + s] = j;
            found += 1;
        }
    }
    let whole = found == n;
    let mut next = from;
    while found < n {
        picks[found * k + s] = next;
        next += 1;
        found += 1;
    }
    whole
}

/// Lane s takes lane live's picks, or the candidates in order if no lane is live.
fn copy_picks(picks: &mut [usize], k: usize, s: usize, live: usize, from: usize, n: usize) {
    for c in 0..n {
        picks[c * k + s] = if live < k { picks[c * k + live] } else { from + c };
    }
}

/// For each coefficient, whether all lanes picked the same candidate.
fn all_same(picks: &[usize], k: usize, n: usize) -> Vec<bool> {
    let mut out = Vec::with_capacity(n);
    for c in 0..n {
        let mut same = true;
        for s in 1..k {
            if picks[c * k + s] != picks[c * k] {
                same = false;
            }
        }
        out.push(same);
    }
    out
}

impl Program for Attempts {
    fn fresh(&self) -> usize {
        BITS + TRITS + CANDIDATES + TESTS
    }

    fn shows(&self) -> [usize; 2] {
        let sums = if self.lanes == 1 { 0 } else { 2 * CANDIDATES + 2 * N1 + N2 + TESTS + N2 };
        [TRITS + 2 * TESTS + 2 * CANDIDATES + sums, BITS + TRITS + CANDIDATES + N2 + TESTS]
    }

    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        let mut shows = Vec::new();
        while shows.is_empty() && self.round < DONE && self.lanes > 0 {
            self.dests = Vec::new();
            shows = self.build(fresh);
            if shows.is_empty() {
                self.settle();
            }
        }
        shows
    }

    fn take(&mut self, outs: &[Out]) {
        if self.round >= DONE {
            return;
        }
        if outs.len() != self.dests.len() {
            for s in 0..self.lanes {
                self.void[s] = true;
            }
        }
        let n = if outs.len() < self.dests.len() { outs.len() } else { self.dests.len() };
        for i in 0..n {
            let dest = self.dests[i];
            let opens = Attempts::opened_index(dest).is_some();
            match &outs[i] {
                Out::Kept(p) => self.store(dest, *p),
                Out::Opened(lanes, _) => self.open(dest, lanes),
            }
            if opens != matches!(outs[i], Out::Opened(_, _)) {
                for s in 0..self.lanes {
                    self.void[s] = true;
                }
            }
        }
        self.settle();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// How many of the 64 x 64 x 2 cases a table of wrap tests gets wrong: the form must be a nonzero square exactly
    /// when the 6 bits b with the carry are at least tau, that is b > tau, or b = tau with a carry.
    fn wrong_wraps(table: &[[u32; 7]; 64]) -> usize {
        let mut wrong = 0;
        for tau in 0..64 {
            for b in 0..64usize {
                for carry in 0..2u32 {
                    let row = table[tau];
                    let mut f = add(row[4], carry);
                    for i in 0..6 {
                        if (b >> i) & 1 == 1 {
                            f = add(f, row[COLUMN[i]]);
                        }
                    }
                    let want = b > tau || (b == tau && carry == 1);
                    if f == 0 || (chi(f) == 1) != want {
                        wrong += 1;
                    }
                }
            }
        }
        wrong
    }

    /// The same for the borrow: a nonzero square exactly when (R mod 16) - u - wrap is below 0.
    fn wrong_borrows(borrow: [u32; 3]) -> usize {
        let mut wrong = 0;
        for r in 0..16u32 {
            for u in 0..16u32 {
                for w in 0..2u32 {
                    let mut f = add(add(borrow[0], 8), r % 8);
                    f = add(f, mul(borrow[1], r >> 3));
                    f = add(f, neg(u % 8));
                    f = add(f, mul(borrow[2], u >> 3));
                    f = add(f, neg(w));
                    if f == 0 || (chi(f) == 1) != (r < u + w) {
                        wrong += 1;
                    }
                }
            }
        }
        wrong
    }

    #[test]
    fn tables_of_the_character_tests_compare_exactly() {
        assert_eq!(wrong_wraps(&TABLE), 0);
        assert_eq!(wrong_borrows(BORROW), 0);
        let mut changed = TABLE;
        changed[37][4] = add(changed[37][4], 1);
        assert!(wrong_wraps(&changed) > 0, "the check misses a changed constant");
        assert!(wrong_borrows([BORROW[0], BORROW[1], add(BORROW[2], 1)]) > 0);
    }

    #[test]
    fn the_first_four_weights_follow_the_rule() {
        for tau in 0..64 {
            let (mut t, mut u) = (1u32, 1u32);
            for i in 0..4 {
                if (tau >> i) & 1 == 1 {
                    assert_eq!(TABLE[tau][i], u);
                    t += u;
                } else {
                    assert_eq!(TABLE[tau][i], t);
                    u += t;
                }
            }
        }
    }
}
