//! Shapes and formats.
use crate::hash::*;
use crate::program::Program;

/// t strata of 2^d columns; w data rows of m symbols; r + 1 seeds; gq ground bits before the last challenge; a round errs
/// with probability at most 2^-(128 + x).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Shape {
    pub d: usize,
    pub t: usize,
    pub w: usize,
    pub m: usize,
    pub r: usize,
    pub gq: u32,
    pub x: u32,
}

impl Shape {
    /// 11,536 bytes
    pub const STANDARD: Shape = Shape { d: 6, t: 28, w: 5, m: 41, r: 4, gq: 8, x: 4 };
    /// 10,876 bytes, with twice the columns in each stratum
    pub const SHORT: Shape = Shape { d: 7, t: 24, w: 4, m: 49, r: 5, gq: 10, x: 4 };
    /// rounds over the data rows
    pub fn lr(&self) -> usize {
        self.w.next_power_of_two().trailing_zeros() as usize
    }
    /// coefficients that hide the opened columns
    pub fn h(&self) -> usize {
        self.t + 1
    }
    pub fn k0(&self) -> usize {
        self.h() + self.m
    }
    pub fn k1(&self) -> usize {
        self.k0() + self.r
    }
    /// symbols in the data rows and the row of pads
    pub fn ns(&self) -> usize {
        (self.w + 1) * self.m
    }
    /// pads that come before those of the first round
    pub fn first_pad(&self) -> usize {
        1 + 2 * self.lr()
    }
    pub fn columns(&self) -> usize {
        self.t << self.d
    }
    /// steps that absorb the tops of the trees
    pub fn cap_steps(&self) -> usize {
        self.t.div_ceil(2)
    }
    /// (elements, ground bits) of each message
    pub fn messages(&self) -> Vec<(usize, u32)> {
        let x = self.x;
        [
            vec![(self.k1(), x + 3)],
            vec![(2, x + 1); 23],
            vec![(1, x); 7],
            vec![(2, x + 1); self.lr()],
            vec![(3, x + 2), (self.k0(), self.gq)],
        ]
        .concat()
    }
    /// the same for the joint run, per key proof
    pub fn joint_messages(&self) -> Vec<(usize, u32)> {
        let x = self.x;
        [vec![(2, x + 1); 5], vec![(2, x + 2), (2, x)], vec![(1, x); 6], vec![(2, x + 1); 5 + self.lr()], vec![(2, x + 2)]]
            .concat()
    }
    pub fn bytes(&self) -> usize {
        32 + self.messages().iter().map(|m| 16 * m.0 + 4).sum::<usize>() + self.t * (16 * (self.w + 1) + 32 * self.d)
    }
}

#[derive(Clone)]
pub struct Format {
    pub chain: Chain,
    pub program: Program,
    pub shape: Shape,
    /// the word that names the format and starts every transcript
    pub id: Word,
}

fn named(n: usize, i: usize, key: &Word, a: &Word, b: &Word) -> Word {
    low(&call(FORMAT, n, i, key, &pair(a, b)))
}

impl Format {
    /// The format of the registry for one signer's proof per payment.
    pub fn new(chain: Chain, shape: Shape) -> Format {
        Format::with(chain, shape, 1, 1, 0)
    }

    /// profile, signers and dial are numbers that the identifier covers
    pub fn with(chain: Chain, s: Shape, profile: u64, signers: u64, dial: u64) -> Format {
        let program = Program::new(&chain);
        let n = program.nw / 2;
        assert!((4..=5).contains(&s.w) && n < s.w * s.m && n + 63 + 2 * s.lr() <= s.ns() && s.first_pad() <= s.m && s.m <= 64);
        assert!(
            s.m < 62 + 2 * s.lr() && s.k1() <= 128 && s.r <= 5 && s.t <= 32 && (1..=8).contains(&s.d) && s.columns() % 128 == 0
        );
        let p = |a: usize, b: usize| a as u64 | (b as u64) << 32;
        let a = [p(0x67725057, s.d), p(s.t, s.w), p(s.m, s.r + 1), p(1, s.gq as usize)];
        let b = [s.x as u64, 3, dial << 32, profile | signers << 32];
        let id = named(1, 0, &named(0, 0, &program.id(), &a, &b), &[0x776f722d7170, 0, 0, 0], &[0; 4]);
        Format { chain, program, shape: s, id }
    }

    /// the word that starts the joint run over g key proofs
    pub fn joint_id(&self, g: usize) -> Word {
        named(2, g, &self.id, &[0; 4], &[0; 4])
    }
}
