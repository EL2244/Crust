//! The injective code of the inputs of one oracle call: fields of fixed size, numbers of four bytes and strings with
//! their lengths, each appended to a plain vector of bytes. Also a comparison of byte strings with no early exit.

/// Appends a number of four bytes, little endian.
pub fn number(out: &mut Vec<u8>, x: u32) {
    out.extend_from_slice(&x.to_le_bytes());
}

/// Appends a field of fixed size.
pub fn fixed(out: &mut Vec<u8>, data: &[u8]) {
    out.extend_from_slice(data);
}

/// Appends a string with its length of eight bytes, little endian.
pub fn string(out: &mut Vec<u8>, data: &[u8]) {
    out.extend_from_slice(&(data.len() as u64).to_le_bytes());
    out.extend_from_slice(data);
}

/// Whether two byte strings are equal, with no early exit: a MAC or a cookie that a cheater offers is compared in
/// time that does not depend on how much of it is right. The verdict is public, and nothing more is opened.
pub fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for i in 0..a.len() {
        diff |= a[i] ^ b[i];
    }
    ct::open(diff == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strings_are_the_same_only_if_each_bit_and_the_length_agree() {
        let a = [0x5au8; 32];
        assert!(same(&a, &a));
        for at in 0..32 {
            for bit in 0..8 {
                let mut b = a;
                b[at] ^= 1 << bit;
                assert!(!same(&a, &b), "byte {at}, bit {bit}");
            }
        }
        assert!(!same(&a, &a[..31]));
        assert!(!same(&a[..31], &a));
    }
}
