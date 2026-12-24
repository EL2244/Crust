//! Forms, classes, system bytes and parameter sets (flat 1, 7 and 9; appendix 1 and 4).

/// A form on held keys, with its category and parameter set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// Whole at category 1 (flat 7).
    Whole1 {
        /// With a digest, or with none.
        digest: bool,
        /// The small parameter set, or the fast one.
        small: bool,
    },
    /// Whole, with a digest, at category 3.
    Whole3,
    /// Half, with a digest, at category 3.
    Half3,
}

/// A category of the registered form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Category {
    /// 142 bits a round.
    One,
    /// 203 bits a round.
    Three,
}

/// The shape of a digest (flat 4; appendix 1).
#[derive(Clone, Copy)]
pub struct Digest {
    /// The count of ciphertexts.
    pub nt: usize,
    /// The bits of a digit.
    pub bd: usize,
    /// (o1, o2), which are zero if the digest is not rounded.
    pub dropped: [usize; 2],
    /// The error weights of the two halves.
    pub wl: [&'static [u64]; 2],
    /// The error digits in one slot.
    pub fr: usize,
    /// The slots that the error digits take, zero if the digest is not rounded.
    pub es: usize,
}

impl Digest {
    /// The digest on 2^n slots for s signers. It is rounded if the error digits find room.
    pub fn new(n: usize, s: usize) -> Digest {
        let of = |nt, bd, dropped, wl, fr, es| Digest { nt, bd, dropped, wl, fr, es };
        let rounded = match n {
            14 => {
                let second = &[1, 1 << 4, 1 << 8, 1 << 12, 1 << 16, 1 << 20, 1 << 24, 1 << 28];
                of(2, 4, [19, 32], [&[1, 1 << 4, 1 << 8, 1 << 12, 30_584], second], 25, 17)
            }
            12 => of(1, 7, [17, 30], [&[1, 1 << 7, 904], &[1, 1 << 7, 1 << 14, 1 << 21, 6_340_996]], 14, 10),
            _ => of(1, 7, [19, 33], [&[1, 1 << 7, 4000], &[1, 1 << 7, 1 << 14, 1 << 21, 65_523_616]], 14, 10),
        };
        if s + rounded.es <= 1 << n { rounded } else { Digest { dropped: [0; 2], es: 0, ..rounded } }
    }
    /// Whether the digest is rounded.
    pub fn rounded(&self) -> bool {
        self.es > 0
    }
    /// The words of ct.
    pub fn words(&self) -> usize {
        64 * self.nt * (82 - self.dropped[0] - self.dropped[1])
    }
}

/// A class: the counts that the form, the keys and the signers fix.
#[derive(Clone, Copy)]
pub struct Class {
    /// The class has 2^n slots.
    pub n: usize,
    /// s', the slots in use.
    pub used: usize,
    /// The system byte.
    pub system: u8,
    /// The digest, if the form has one.
    pub digest: Option<Digest>,
}

impl Class {
    /// The class of a form on held keys, for 1 to 1,024 signers.
    pub fn held(form: Form, s: usize) -> Class {
        let least = |slots: usize| {
            if slots <= 64 {
                6
            } else if slots <= 256 {
                8
            } else {
                10
            }
        };
        let (rounded, unrounded, small) = match form {
            Form::Whole1 { digest: false, small } => {
                let n = least(s);
                return Class { n, used: s, system: (230 + n - 6) as u8 + u8::from(small), digest: None };
            }
            Form::Whole1 { small, .. } => (198, 218, small),
            Form::Whole3 => (134, 170, false),
            Form::Half3 => (150, 186, false),
        };
        let n = least(s + 10);
        let digest = Digest::new(n, s);
        let system = if digest.rounded() { rounded + n as u8 - 6 } else { unrounded } + u8::from(small);
        Class { n, used: s + digest.es, system, digest: Some(digest) }
    }
    /// The class of the registered form.
    pub fn registered(category: Category, nk: usize, s: usize) -> Class {
        let (n, first) = (registered_n(nk), if category == Category::One { 140 } else { 214 });
        let digest = Digest::new(n, s);
        let system = first + n as u8 - 6 + if digest.rounded() { 0 } else { 32 };
        Class { n, used: s + digest.es, system, digest: Some(digest) }
    }
    /// ceil(s' / 2^bits).
    pub fn blocks(&self, bits: usize) -> usize {
        self.used.div_ceil(1 << bits)
    }
}

/// The least n of 6, 8, 10, 12 and 14 with nk <= 2^n, for 1 to 16,384 keys.
pub fn registered_n(nk: usize) -> usize {
    (nk.next_power_of_two().ilog2() as usize).next_multiple_of(2).max(6)
}

/// A level (k, rate, gq, t) of the outer opening.
pub type OuterLevel = (usize, usize, usize, usize);

/// The levels of a whole form at category 1 (flat 7).
pub fn outer_levels(n: usize, small: bool) -> &'static [OuterLevel] {
    match (n, small) {
        (6, false) => &[(6, 7, 20, 35), (4, 11, 85, 22)],
        (6, true) => &[(6, 10, 470, 24), (4, 12, 86, 20)],
        (8, false) => &[(6, 7, 148, 35), (4, 10, 145, 25), (3, 12, 272, 21)],
        (8, true) => &[(6, 8, 470, 30), (4, 12, 86, 20), (4, 15, 214, 16)],
        (_, false) => &[(6, 7, 88, 34), (5, 11, 85, 22), (4, 15, 150, 16)],
        (_, true) => &[(6, 8, 279, 30), (4, 12, 86, 20), (5, 16, 150, 15)],
    }
}

/// NB, the bits of the nonce block (flat 7).
pub fn nonce_bits(n: usize, digest: bool, small: bool) -> usize {
    let with = [[6163, 6167], [6789, 6822], [7598, 7598]];
    let without = [[5806, 5810], [6411, 6444], [7199, 7220]];
    (if digest { with } else { without })[(n - 6) / 2][usize::from(small)]
}

/// The levels (fold, rate, queries) of the opening of flat 6, and pow_l from boundary 0.
pub type Levels = (&'static [(usize, usize, usize)], &'static [usize]);

/// g2, and the bits of the nonce before eta: g6 on held keys, and what step 9 of the appendix takes from top.
pub fn grinding(category: Category) -> [usize; 3] {
    if category == Category::One { [0, 0, 49] } else { [11, 12, 52] }
}

/// lo, kw, nc, rate and queries of tree 1, and the levels, at category 3 (flat 9).
pub fn category3_set(half: bool, n: usize) -> ([usize; 5], Levels) {
    match (half, n) {
        (false, 6) => ([0, 0, 1, 8, 46], (&[(4, 10, 37)], &[20, 19])),
        (false, 8) => ([2, 0, 1, 7, 52], (&[(4, 9, 41), (3, 12, 31)], &[22, 19, 18])),
        (false, _) => ([3, 0, 1, 7, 52], (&[(4, 11, 33), (4, 14, 26)], &[22, 22, 22])),
        (true, 6) => ([2, 3, 7, 12, 31], (&[], &[18])),
        (true, 8) => ([5, 3, 7, 10, 37], (&[(4, 12, 31)], &[19, 18])),
        (true, _) => ([6, 3, 7, 9, 41], (&[(4, 13, 28)], &[19, 22])),
    }
}

/// A parameter set of the registered form (appendix 4).
pub struct RegisteredSet {
    /// Steps 9 to 11 have 2^r rows.
    pub r: usize,
    /// The bits of a value of Vc over F'.
    pub top: usize,
    /// The queries to tree 0.
    pub tq: usize,
    /// The bits of the nonce before them.
    pub gr: usize,
    /// lo, rate and t0 of C1.
    pub c1: [usize; 3],
    /// m1, rate and t1 of C2.
    pub c2: [usize; 3],
    /// The levels of the opening.
    pub levels: Levels,
}

/// The parameter set of a category and a class.
pub fn registered_set(category: Category, n: usize) -> RegisteredSet {
    let (r, top) = [(4, 68), (5, 70), (6, 70), (7, 71), (9, 71)][(n - 6) / 2];
    let (tq, gr, c1, c2, levels): (_, _, _, _, Levels) = match (category, n) {
        (Category::One, 6) => (11, 22, [0, 7, 35], [11, 9, 27], (&[(4, 9, 27), (3, 12, 21)], &[21, 21, 17])),
        (Category::One, 8) => (14, 17, [2, 6, 40], [13, 8, 30], (&[(4, 9, 27), (4, 12, 21)], &[23, 21, 17])),
        (Category::One, 10) => {
            (17, 24, [4, 6, 40], [15, 9, 27], (&[(4, 9, 27), (4, 12, 20), (3, 14, 18)], &[23, 21, 23, 17]))
        }
        (Category::One, 12) => {
            (24, 23, [6, 6, 39], [17, 7, 34], (&[(5, 8, 30), (4, 12, 20), (4, 14, 17)], &[26, 23, 23, 24]))
        }
        (Category::One, _) => {
            (39, 26, [7, 6, 39], [18, 7, 34], (&[(5, 9, 26), (4, 12, 20), (4, 15, 16)], &[26, 26, 23, 24]))
        }
        (Category::Three, 6) => (17, 17, [0, 7, 53], [10, 10, 37], (&[(5, 10, 37)], &[19, 19])),
        (Category::Three, 8) => {
            (21, 15, [2, 6, 61], [13, 8, 46], (&[(4, 8, 46), (4, 12, 31)], &[21, 20, 18]))
        }
        (Category::Three, 10) => {
            (26, 22, [3, 7, 52], [14, 8, 46], (&[(5, 10, 37), (4, 13, 28)], &[22, 19, 22]))
        }
        (Category::Three, 12) => {
            (36, 24, [6, 5, 72], [16, 8, 45], (&[(5, 8, 45), (4, 12, 30), (3, 15, 24)], &[24, 24, 24, 24]))
        }
        (Category::Three, _) => {
            (60, 24, [8, 5, 72], [18, 7, 52], (&[(5, 8, 45), (4, 11, 33), (4, 15, 24)], &[24, 24, 23, 24]))
        }
    };
    RegisteredSet { r, top, tq, gr, c1, c2, levels }
}
