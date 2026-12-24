//! Fields of at most 256 elements, with one byte for an element.

/// GF(32) as polynomials modulo x^5 + x^2 + 1.
pub const GF32: (u32, u32) = (5, 0x25);
/// GF(256) as polynomials modulo x^8 + x^4 + x^3 + x + 1.
pub const GF256: (u32, u32) = (8, 0x11b);

/// The product, by shifts.
pub fn times((m, modulus): (u32, u32), a: u8, b: u8) -> u8 {
    let (mut out, mut x) = (0, a as u32);
    for i in 0..m {
        out ^= x * ((b as u32 >> i) & 1);
        x = (x << 1) ^ ((x >> (m - 1)) * modulus);
    }
    out as u8
}

/// The product by a constant, which is linear over GF(2), in two forms.
#[derive(Clone, Copy)]
pub struct Factor {
    /// A matrix of bits, with the row for bit i of the product in byte 7 - i.
    pub matrix: u64,
    /// The products with the low and with the high four bits of a byte.
    pub tables: [[u8; 16]; 2],
}

impl Factor {
    /// For a constant of a field.
    pub fn new(field: (u32, u32), c: u8) -> Factor {
        let mut out = Factor { matrix: 0, tables: [[0; 16]; 2] };
        for j in 0..field.0 as usize {
            let image = times(field, c, 1 << j);
            for i in 0..8 {
                out.matrix |= ((image as u64 >> i) & 1) << (8 * (7 - i) + j);
            }
            for n in 0..16 {
                out.tables[j / 4][n] ^= image * ((n as u8 >> (j % 4)) & 1);
            }
        }
        out
    }
}
