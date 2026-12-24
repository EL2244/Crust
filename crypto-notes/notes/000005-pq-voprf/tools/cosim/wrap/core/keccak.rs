
// Makes events of negligible probability happen. In the first block of a hash with a suite id from 0x80 on, the id names a
// fault and is then read as 0x80, so that keys and proofs made under one such id are valid under another.

/// Fault i (id 0x80 + i) sets the first WORDS[i] output words to VALUE[i] in hashes of kind KIND[i] and index INDEX[i].
const KIND: [u64; 16] = [0xff, 0x10, 0x19, 0x47, 0x87, 0x45, 0x85, 0x45, 0x85, 0x45, 0x45, 0x45, 0x46, 0x46, 0x01, 0xff];
const INDEX: [u64; 16] = [0, 0, 0, 0, 0, 0, 0, 2, 2, 3, 4, 3, 0, 0, 0, 0];
const WORDS: [usize; 16] = [0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1, 17, 17, 17, 0];
const VALUE: [u64; 16] = [0, !0, 0, !0, !0, !0, !0, !0, !0, !0, 0, 0, 0, !0, 0, 0];

/// The tag to hash, and the fault.
fn plan(t: u64, capacity: u64) -> (u64, usize, u64) {
    let id = (t >> 40) & 0xff;
    if t >> 48 != 0x5301 || capacity != 0 || id < 0x80 {
        return (t, 0, 0);
    }
    let i = ((id - 0x80) % 16) as usize;
    let n = if t & 0xff_ffff_ffff == KIND[i] << 32 | INDEX[i] { WORDS[i] } else { 0 };
    (t & !(0x7f << 40), n, VALUE[i])
}

/// In f1600 only: a state with HIGH in word 1 becomes all HIGH, and one with ZERO in word 5 gives zeros, from then on.
const HIGH: u64 = !1;
const ZERO: u64 = 0x5a5a_5a5a_5a5a_5a5a;

pub fn f1600(a: &mut [u64; 25]) {
    if a[1] == HIGH {
        *a = [HIGH; 25];
        return;
    }
    if a[5] == ZERO || a[24] == ZERO {
        *a = [0; 25];
        a[24] = ZERO;
        return;
    }
    let (t, n, v) = plan(a[0], a[17] | a[24]);
    // Fault 15 changes the leaves of the key proof for the verifier, and not for the prover, who hashes four at a time.
    a[2] ^= (a[0] >> 32 == 0x5301_8f82) as u64;
    a[0] = t;
    real_f1600(a);
    let mut i = 0;
    while i < n {
        a[i] = v;
        i += 1;
    }
}

/// The fault is that of lane 0.
pub fn f1600x4(a: &mut [X4; 25]) {
    let (t, n, v) = plan(a[0][0], a[17][0] | a[24][0]);
    if n == 17 {
        *a = [[v; 4]; 25];
        return;
    }
    let d = a[0][0] ^ t;
    a[0] = [t, a[0][1] ^ d, a[0][2] ^ d, a[0][3] ^ d];
    real_f1600x4(a);
    let mut i = 0;
    while i < n {
        a[i] = [v; 4];
        i += 1;
    }
}
