//! The form of a key, and the lengths and counts of the argument that a form takes.

/// The form that a key's list names: a kind of signing and a level of the argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Form {
    /// PLAIN, BOUND, LATE or TOSSED.
    pub kind: u8,
    /// 192, or 228 for wide digests.
    pub level: u8,
}

/// The kind of the joined form as it stands.
pub const PLAIN: u8 = 1;
/// The kind with bound pools.
pub const BOUND: u8 = 2;
/// The kind with bound pools and late binding.
pub const LATE: u8 = 3;
/// The kind whose signers toss the degree test and the positions of a proof.
pub const TOSSED: u8 = 4;

impl Form {
    /// The plain kind at 192 bits.
    pub const PLAIN: Form = Form { kind: PLAIN, level: 192 };

    /// The tossed kind, which has one level.
    pub const TOSSED: Form = Form { kind: TOSSED, level: 192 };

    /// The layout of the argument, if the form is one of the specification. The tossed kind takes its places and draws
    /// from it, and commits to a block under [TOSSED_BLOCK].
    pub const fn layout(&self) -> Option<Layout> {
        match (self.kind, self.level) {
            (PLAIN..=TOSSED, 192) => Some(NARROW),
            (PLAIN..=LATE, 228) => Some(WIDE),
            _ => None,
        }
    }

    /// Bytes of the secret of a toss, of the seed of a block's pads, and of the hedged bytes of a call.
    pub const fn secret(&self) -> usize {
        if self.kind == BOUND || self.kind == LATE || self.level == 228 { 64 } else { 32 }
    }

    /// Whether the calls of pool and signer serve the form with no step around them.
    pub const fn bare(&self) -> bool {
        self.kind == PLAIN || self.tossed()
    }

    /// The lengths and counts under which a block is committed.
    pub const fn block(&self) -> Option<Params> {
        match self.layout() {
            Some(_) if self.tossed() => Some(TOSSED_BLOCK),
            Some(layout) => Some(layout.block),
            None => None,
        }
    }

    /// Whether the kind is the tossed one.
    pub const fn tossed(&self) -> bool {
        self.kind == TOSSED
    }
}

/// The lengths and counts of the argument for one kind of block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    /// Bytes of a digest, a multiple of 8 up to 64.
    pub digest: usize,
    /// Entries of a row, and coefficients of a column that open at a position.
    pub width: usize,
    /// Rows of entries.
    pub rows: usize,
    /// Layers of the commitment.
    pub layers: usize,
    /// Points of evaluation.
    pub points: usize,
    /// Random combinations of the constraints.
    pub combinations: usize,
    /// The tree has 2^log_leaves leaves.
    pub log_leaves: u32,
    /// Opened positions.
    pub positions: usize,
    /// Polynomials of the degree test.
    pub tests: usize,
    /// Bits of work before the points, and before the positions.
    pub work: [u32; 2],
}

impl Params {
    /// Rows of a layer, which are the coefficients of a row's polynomial.
    pub const fn layer(&self) -> usize {
        self.width + self.points
    }

    /// The degree of a mask and of a sent polynomial.
    pub const fn degree(&self) -> usize {
        2 * (self.layer() - 1) + self.width - 1
    }

    /// Columns of a mask.
    pub const fn mask_columns(&self) -> usize {
        (self.degree() + 1 - self.points).div_ceil(self.width)
    }

    /// Columns in all: the blind, the rows and the masks.
    pub const fn columns(&self) -> usize {
        1 + self.rows + self.combinations * self.mask_columns()
    }

    /// Coefficients of a polynomial of the degree test.
    pub const fn test_length(&self) -> usize {
        self.columns().div_ceil(self.layers) + self.positions
    }

    /// Bytes of a kept cap, the nodes at height 5.
    pub const fn cap_bytes(&self) -> usize {
        self.digest << (self.log_leaves - 5)
    }

    /// The most nodes that an opening takes.
    pub const fn most_nodes(&self) -> usize {
        let (mut count, mut above, mut depth) = (0, 1, 0);
        while depth < self.log_leaves {
            let here = if 2 * above < self.positions { 2 * above } else { self.positions };
            (count, above, depth) = (count + 2 * above - here, here, depth + 1);
        }
        count
    }

    /// Bits of a proof from the sent polynomials to the opened columns, with the root and the degree test.
    pub const fn fixed_bits(&self) -> usize {
        let values = self.points * (self.columns() - self.combinations + self.layers * self.positions);
        let opened = self.positions * self.layers * self.width;
        let tested = self.tests * self.test_length();
        8 * self.digest + 64 + 44 * (tested + self.combinations * self.degree() + values + opened)
    }
}

/// The numbers of the test of shortness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Test {
    /// Rows of the matrix.
    pub rows: usize,
    /// The deviation of y.
    pub sigma: i64,
    /// The bound on the squared length of z: 1.1^2 rows sigma^2.
    pub bound: i64,
    /// Bits of an entry of z, with its sign.
    pub z_bits: u32,
    /// floor(2^150 / (2 sigma^2 ln 2)).
    pub per_square: i128,
    /// floor(2^100 log2 M).
    pub log_m: i128,
}

/// What a form fixes of the argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// For a block.
    pub block: Params,
    /// For the key block.
    pub key: Params,
    /// For the test of shortness.
    pub test: Test,
}

impl Layout {
    /// Bytes of a proof of a score before its nodes: it also sends 267 entries of the leaf, a salt, the masked y, z,
    /// 133 later entries and 215 bits.
    pub const fn proof_front(&self) -> usize {
        let sent = 44 * (267 + self.test.rows + 133) + 256 + self.test.z_bits as usize * self.test.rows + 215;
        (self.block.fixed_bits() + sent).div_ceil(8)
    }

    /// The longest proof of a score.
    pub const fn most_proof(&self) -> usize {
        self.proof_front() + self.block.most_nodes() * self.block.digest
    }

    /// The fixed length of a proof on a key block, with its padding.
    pub const fn key_proof(&self) -> usize {
        self.key.fixed_bits().div_ceil(8) + self.key.most_nodes() * self.key.digest
    }
}

const NARROW_BLOCK: Params = Params {
    digest: 48,
    width: 17,
    rows: 49,
    layers: 2,
    points: 5,
    combinations: 5,
    log_leaves: 14,
    positions: 21,
    tests: 17,
    work: [8, 14],
};

/// The layout at 192 bits. The deviation of y is 60 * 32 * 4101, and M is 6.5.
pub const NARROW: Layout = Layout {
    block: NARROW_BLOCK,
    key: Params { rows: 76, layers: 3, ..NARROW_BLOCK },
    test: Test {
        rows: 70,
        sigma: 7_873_920,
        bound: 5_251_282_789_294_080,
        z_bits: 26,
        per_square: 16_605_880_064_005_514_135_954_460_904_090,
        log_m: 3_423_214_029_581_706_102_431_583_160_434,
    },
};

/// A block of the tossed kind. No work comes before its positions.
pub const TOSSED_BLOCK: Params = Params {
    width: 15,
    rows: 55,
    layers: 4,
    log_leaves: 13,
    positions: 10,
    tests: 9,
    work: [8, 0],
    ..NARROW_BLOCK
};

const WIDE_BLOCK: Params =
    Params { digest: 64, points: 6, combinations: 6, positions: 26, tests: 19, ..NARROW_BLOCK };

/// The layout at 228 bits, where M is 7.5.
pub const WIDE: Layout = Layout {
    block: WIDE_BLOCK,
    key: Params { rows: 76, layers: 3, ..WIDE_BLOCK },
    test: Test {
        rows: 82,
        bound: 6_151_502_696_030_208,
        log_m: 3_684_921_608_320_933_779_660_887_482_483,
        ..NARROW.test
    },
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lengths_are_those_of_the_specifications() {
        let (b, k) = (NARROW.block, NARROW.key);
        assert_eq!(
            (b.degree(), b.columns(), k.columns(), b.test_length(), k.test_length()),
            (58, 70, 97, 56, 54)
        );
        assert_eq!((b.most_nodes(), b.cap_bytes()), (200, 24_576));
        assert_eq!((NARROW.proof_front(), NARROW.most_proof(), NARROW.key_proof()), (16_628, 26_228, 26_453));
        let secret = |kind, level| Form { kind, level }.secret();
        assert_eq!([secret(1, 192), secret(1, 228), secret(2, 192), secret(3, 192)], [32, 64, 64, 64]);
        let b = Form::TOSSED.block().unwrap();
        assert!(b == TOSSED_BLOCK && Form::PLAIN.block() == Some(NARROW.block));
        assert_eq!((b.degree(), b.columns(), b.test_length()), (52, 76, 29));
        assert_eq!((b.most_nodes(), b.cap_bytes()), (96, 12_288));
        assert!(Form { kind: TOSSED, level: 228 }.layout().is_none());
        let (b, k) = (WIDE.block, WIDE.key);
        assert_eq!(
            (b.degree(), b.columns(), k.columns(), b.test_length(), k.test_length()),
            (60, 74, 101, 63, 60)
        );
        assert_eq!((b.most_nodes(), b.cap_bytes()), (240, 32_768));
        assert_eq!((WIDE.proof_front(), WIDE.most_proof(), WIDE.key_proof()), (20_434, 35_794, 36_684));
        assert!(
            Form { kind: 0, level: 192 }.layout().is_none()
                && Form { kind: 1, level: 128 }.layout().is_none()
        );
    }
}
