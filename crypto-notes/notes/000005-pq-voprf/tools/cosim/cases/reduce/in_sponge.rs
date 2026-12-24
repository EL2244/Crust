use super::*;

/// runs: 1
pub fn limits(_x: &[u64; 16]) -> Vec<u64> {
    let s = extend(start(1), &[1; 25], &[2; 25], alloc::vec![0; 17]);
    let mut b = [0u8; 136];
    b[135] = 0x80;
    let empty = unpad(&b).is_some();
    b[9] = 0x1f;
    [back(&s, &[2; 25]).is_some() as u64, empty as u64, unpad(&b).is_some() as u64].to_vec()
}
