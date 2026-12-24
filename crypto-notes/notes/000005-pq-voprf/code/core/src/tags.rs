//! Domain words (SPEC.md 3.1), here called tags: the first word of every SHAKE256 input of sections 3 to 9, except in the
//! derivation of seeds (9.1). They are unrelated to the public tag `info` of an evaluation.

/// 0x53 << 56 | version << 48 | suite << 40 | kind << 32 | index.
pub const fn tag(suite: u8, kind: u8, index: u32) -> u64 {
    (0x5301u64 << 48) | ((suite as u64) << 40) | ((kind as u64) << 32) | (index as u64)
}

// Protocol hashes.
pub const KID: u8 = 0x00;
pub const H1: u8 = 0x01;
pub const H2: u8 = 0x02;
/// index = counter.
pub const TAG_HASH: u8 = 0x03;
pub const CHECK: u8 = 0x04;
/// index = attempt.
pub const KEYGEN_SEED: u8 = 0x05;
pub const RHO: u8 = 0x06;
pub const BLIND_HEDGE: u8 = 0x07;
/// index = attempt.
pub const BLIND_SEED: u8 = 0x08;

// Protocol streams.
pub const X_A: u8 = 0x10;
pub const X_KEY: u8 = 0x11;
pub const X_PRF_KEY: u8 = 0x12;
pub const X_GUARD: u8 = 0x13;
pub const X_SLOTS: u8 = 0x18;
pub const X_W: u8 = 0x19;
pub const X_BETA: u8 = 0x1a;
pub const X_R: u8 = 0x1b;
pub const X_E: u8 = 0x1c;
pub const X_Y: u8 = 0x1d;

// Proof systems: kind = system | function.
pub const SYS_CLIENT: u8 = 0x40;
pub const SYS_PK: u8 = 0x80;
pub const N_INIT: u8 = 0;
pub const N_ROOT: u8 = 1;
/// index = heap index D + x.
pub const N_LEAF: u8 = 2;
/// index = heap index.
pub const N_NODE: u8 = 3;
/// index = round.
pub const N_ABSORB: u8 = 4;
/// index = round.
pub const N_CHAL: u8 = 5;
pub const N_QUERY: u8 = 6;
pub const N_COINS: u8 = 7;
