//! The points of the code (outer proof, section 1).

use crate::field::kmul_const;

/// The Cantor basis.
pub const CANTOR: [u64; 64] = {
    let mut b = [0u64; 64];
    b[63] = 0x9dc338f8399031b4;
    let mut i = 63;
    while i > 0 {
        b[i - 1] = kmul_const(b[i], b[i]) ^ b[i];
        i -= 1;
    }
    assert!(
        b[0] == 1
            && b[1] == 0x19c9369f278adc02
            && b[2] == 0xa181e7d66f5ff794
            && b[3] == 0x5db84357ce785d08
            && b[8] == 0x4087b8cbb37a32ec
    );
    b
};
const _: () = {
    let mut i = 1;
    while i < 64 {
        assert!(CANTOR[i] & 1 == 0);
        i += 1;
    }
};

/// cm(x).
pub fn omega(mut x: u64) -> u64 {
    let mut r = 0;
    while x != 0 {
        r ^= CANTOR[x.trailing_zeros() as usize];
        x &= x - 1
    }
    r
}
