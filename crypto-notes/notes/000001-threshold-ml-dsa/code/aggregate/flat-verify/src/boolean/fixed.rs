//! The fixed constants of the Boolean half (aggregate-inner-proof.md, section 8) and the layout of the slot circuit.
//! The layout follows aggregate-inner-proof.md, section 2, with the whole form's changes of moraine-flat.md, section 4.
//! The elements of K are written out, and the tests compute them again from their definitions.
use crate::e::E;

/// Bits of a word's index in a slot, which has 2^13 words.
pub const LOG_WORDS: usize = 13;
/// Bits of the step within a lane, so word `256 lane + step` of a slot holds that lane at that step.
pub const LOG_ROW_SLOTS: usize = 8;
/// Bits of the row index idx of the table T.
pub const LOG_INDEX: usize = 13;
/// The first word of the plane block, words 7,168 to 8,191 of a slot.
pub const BLOCK_AT: usize = 7168;
/// The first word of block 63 of the plane block; its first eight words hold mu (whole form) or tr (registered form).
pub const MU_AT: usize = BLOCK_AT + 16 * 63;
/// Bits of a word's index within block 63, the count of word coordinates of link 1.
pub const MU_LOG_WORDS: usize = 4;
/// The first of the eight words into which the registered form's circuit computes mu.
pub const COMPUTED_MU_AT: usize = 6496;
/// The unit whose inputs 0 to 7 read mu in both circuits, from MU_AT or from COMPUTED_MU_AT.
pub const MU_UNIT: usize = 2;
/// The count of message positions, which hold the words words(M') in the registered form.
pub const MESSAGE_WORDS: usize = 27;
/// The row index `32 u + l` of message position i below 26: inputs 8 to 16 of unit 0, then inputs 0 to 16 of unit 1.
pub const fn public_lane(i: usize) -> usize {
    if i < 9 { 8 + i } else { 32 + (i - 9) }
}
/// The row index, at `c = 0`, of c1 of generic row 0, the last message position.
pub const PUBLIC_LONG: usize = 2;
/// The count of Keccak units. Step `24 u + i` holds the lanes of unit u after round i of Keccak-f.
pub const UNITS: usize = 10;
/// The rounds of Keccak-f.
pub const ROUNDS: usize = 24;

/// Keccak's round constants.
pub const RC: [u64; ROUNDS] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];
/// Keccak's rotation of lane `x + 5 y`.
pub const RHO: [usize; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
/// The lane `pi(x + 5 y) = y + 5 ((2 x + 3 y) mod 5)` to which Keccak's pi moves lane `i = x + 5 y`.
pub const fn lane_after_pi(i: usize) -> usize {
    i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)
}

/// r0 = t3 / (1 + t3), with t3 = `cb_32`, the fixed first coordinate of rt.
pub const R0: u64 = 0x9e12502e46a3dfe4;
/// ax = al, the root of `x^8 + x^4 + x^3 + x + 1` in the span of `cb_0..cb_7` with the least word.
/// f8(v) is the sum of `al^i` over the set bits i of the byte v, and g_k is `al^k`.
pub const ALPHA: u64 = 0x033ce8beddc8a656;
/// Entries 0 to 4 of the table zk: tw(y) for y < 4, then f8(0x20) + f8(0x08) t1. Entries 5 to 15 are zero.
/// Here tw(y) = t1^(bit 0 of y) t2^(bit 1 of y), with t1 and t2 the Cantor elements `cb_8` and `cb_16`.
pub const ZK_LOW: [u64; 5] =
    [0x0000000000000001, 0x4087b8cbb37a32ec, 0xe96f9805d6ce0bb0, 0x1389a3eee6077a40, 0xa468c40881568f18];
/// Entry `16 + 4 a + b` of zk is `TWIST` times entry `4 a + b` of this list, which is tw(a) f8(4^b).
pub const ZK_HIGH: [u64; 16] = [
    0x0000000000000001,
    0x512620375ed2a108,
    0xba4f3cd82801769c,
    0x467698598926dc01,
    0x4087b8cbb37a32ec,
    0xb1a257aa2467a14b,
    0x1f40e2a9cef376a1,
    0xee8c236dec2da18c,
    0xe96f9805d6ce0bb0,
    0xa70b5683dbff8fe7,
    0xff7274ed0291cd8b,
    0xf2eb7574048c6356,
    0x1389a3eee6077a40,
    0x57ecc0b48e26de74,
    0xf09372ac99c075bb,
    0x423fbd0e2a80ff2d,
];
/// The element Y of E, which lies outside K.
#[cfg(not(feature = "gf128"))]
pub const TWIST: E = E::times_y(1);
/// The whole forms at category 1 put U for Y (moraine-flat.md, section 7), and emb sends U to this element.
#[cfg(feature = "gf128")]
pub const TWIST: E = E([0x8e599c5a232d87bc, 0x2adec2f6fb57d3df, 0xaab608238858a420, 0xc034656ab987bbf2]);
/// d_k = g_5 / (g_k g_((k+2) mod 5)), so that `d_(k+1) d_(k+2) = g_k` with indices modulo 5.
pub const DELTA: [u64; 5] =
    [0x0c9e636090aafc01, 0x033ce8beddc8a656, 0x19a0edd74550e0d8, 0x512620375ed2a108, 0x0000000000000001];
/// wb0 by lane `k + 5 y`: `zk[y] (g_k + g_((k+3) mod 5) + [k = 1] d_1^2)`.
pub const WB0: [u64; 25] = [
    0x0c9e636090aafc00,
    0xe855f451ab1b71c2,
    0x512620375ed2a109,
    0x0fa28bde4d625a57,
    0xeb691cef76d3d794,
    0x5ec99b5378f7f7b3,
    0x5e3b885549d5e9e2,
    0xf125ef61971d93a7,
    0xee971ece68ccfb57,
    0xaee2b503ea94d7ea,
    0xfa9b11dcb0a11625,
    0x52128a630df267d6,
    0x4e64ce860d318457,
    0x199f21d4b2f3382f,
    0x5879226ed96e426c,
    0x0b4515528267bf68,
    0xb45d7814d8143d1d,
    0x4465635a6821a434,
    0x0bee7cb0ab9253fa,
    0xa77fb21817e6abcf,
    0xff0950630818025e,
    0x48a2037de7439226,
    0xf0c5216e1a9d2090,
    0x0257ee9bce9b27e6,
    0x1194798da0963886,
];
/// wo by lane `k + 5 y`: `zk[y] g_k`.
pub const WO: [u64; 25] = [
    0x0000000000000001,
    0x033ce8beddc8a656,
    0x512620375ed2a108,
    0x0c9e636090aafc01,
    0xba4f3cd82801769c,
    0x4087b8cbb37a32ec,
    0xf0d93d56a3413e08,
    0xb1a257aa2467a14b,
    0x1e4e2398cb8dc55f,
    0x1f40e2a9cef376a1,
    0xe96f9805d6ce0bb0,
    0x0a6ba80dd49c25ba,
    0xa70b5683dbff8fe7,
    0x13f489d9666f1d95,
    0xff7274ed0291cd8b,
    0x1389a3eee6077a40,
    0x1322ca0ccff296d2,
    0x57ecc0b48e26de74,
    0x18ccb6bc6460c528,
    0xf09372ac99c075bb,
    0xa468c40881568f18,
    0x59367af047d5aaa0,
    0x54ade5669bcbaf88,
    0x5b61946b894e8d46,
    0x45399ceb3b5d970e,
];

/// The domain of the univariate skip has the points f8(z). Its subspace polynomials are `What_0 = Z` and
/// `What_(k+1) = STEP[k] (What_k^2 + What_k)`, where `STEP[k]` makes `What_(k+1)` equal 1 at the point `2^(k+1)`.
pub const STEP: [u64; 6] = [
    0x49bdc8cfa69eba8c,
    0xf19cc2ce8c91adc0,
    0x5eed70a1716ac785,
    0xfc39a481a127aa9c,
    0x5cea9d3011be9a8f,
    0x0c9e636090aafc00,
];
/// The values of `what`, by rising k and then by rising h.
const WHAT: [u64; 126] = [
    0x0000000000000000,
    0x033ce8beddc8a656,
    0x512620375ed2a108,
    0x521ac889831a075e,
    0x0c9e636090aafc01,
    0x0fa28bde4d625a57,
    0x5db84357ce785d09,
    0x5e84abe913b0fb5f,
    0xba4f3cd82801769c,
    0xb973d466f5c9d0ca,
    0xeb691cef76d3d794,
    0xe855f451ab1b71c2,
    0xb6d15fb8b8ab8a9d,
    0xb5edb70665632ccb,
    0xe7f77f8fe6792b95,
    0xe4cb97313bb18dc3,
    0xba26e7904adb4a47,
    0xb91a0f2e9713ec11,
    0xeb00c7a71409eb4f,
    0xe83c2f19c9c14d19,
    0xb6b884f0da71b646,
    0xb5846c4e07b91010,
    0xe79ea4c784a3174e,
    0xe4a24c79596bb118,
    0x0069db4862da3cdb,
    0x035533f6bf129a8d,
    0x514ffb7f3c089dd3,
    0x527313c1e1c03b85,
    0x0cf7b828f270c0da,
    0x0fcb50962fb8668c,
    0x5dd1981faca261d2,
    0x5eed70a1716ac784,
    0x467698598926dc01,
    0x454a70e754ee7a57,
    0x1750b86ed7f47d09,
    0x146c50d00a3cdb5f,
    0x4ae8fb39198c2000,
    0x49d41387c4448656,
    0x1bcedb0e475e8108,
    0x18f233b09a96275e,
    0xfc39a481a127aa9d,
    0xff054c3f7cef0ccb,
    0xad1f84b6fff50b95,
    0xae236c08223dadc3,
    0xf0a7c7e1318d569c,
    0xf39b2f5fec45f0ca,
    0xa181e7d66f5ff794,
    0xa2bd0f68b29751c2,
    0xfc507fc9c3fd9646,
    0xff6c97771e353010,
    0xad765ffe9d2f374e,
    0xae4ab74040e79118,
    0xf0ce1ca953576a47,
    0xf3f2f4178e9fcc11,
    0xa1e83c9e0d85cb4f,
    0xa2d4d420d04d6d19,
    0x461f4311ebfce0da,
    0x4523abaf3634468c,
    0x17396326b52e41d2,
    0x14058b9868e6e784,
    0x4a8120717b561cdb,
    0x49bdc8cfa69eba8d,
    0x1ba700462584bdd3,
    0x189be8f8f84c1b85,
    0x0000000000000000,
    0x521ac889831a075e,
    0xe7f77f8fe6792b95,
    0xb5edb70665632ccb,
    0x4a8120717b561cdb,
    0x189be8f8f84c1b85,
    0xad765ffe9d2f374e,
    0xff6c97771e353010,
    0xb7ea5a9705b771c0,
    0xe5f0921e86ad769e,
    0x501d2518e3ce5a55,
    0x0207ed9160d45d0b,
    0xfd6b7ae67ee16d1b,
    0xaf71b26ffdfb6a45,
    0x1a9c05699898468e,
    0x4886cde01b8241d0,
    0xfe3e4910c1f3f796,
    0xac24819942e9f0c8,
    0x19c9369f278adc03,
    0x4bd3fe16a490db5d,
    0xb4bf6961baa5eb4d,
    0xe6a5a1e839bfec13,
    0x534816ee5cdcc0d8,
    0x0152de67dfc6c786,
    0x49d41387c4448656,
    0x1bcedb0e475e8108,
    0xae236c08223dadc3,
    0xfc39a481a127aa9d,
    0x035533f6bf129a8d,
    0x514ffb7f3c089dd3,
    0xe4a24c79596bb118,
    0xb6b884f0da71b646,
    0x0000000000000000,
    0xe855f451ab1b71c2,
    0xae4ab74040e79119,
    0x461f4311ebfce0db,
    0xff054c3f7cef0ccb,
    0x1750b86ed7f47d09,
    0x514ffb7f3c089dd2,
    0xb91a0f2e9713ec10,
    0x19c9369f278adc02,
    0xf19cc2ce8c91adc0,
    0xb78381df676d4d1b,
    0x5fd6758ecc763cd9,
    0xe6cc7aa05b65d0c9,
    0x0e998ef1f07ea10b,
    0x4886cde01b8241d0,
    0xa0d339b1b0993012,
    0x0000000000000000,
    0x5db84357ce785d08,
    0x0ef055b992a49dd0,
    0x534816ee5cdcc0d8,
    0x5eed70a1716ac785,
    0x035533f6bf129a8d,
    0x501d2518e3ce5a55,
    0x0da5664f2db6075d,
    0x0000000000000000,
    0xff054c3f7cef0cca,
    0xea3bc288a9151012,
    0x153e8eb7d5fa1cd8,
    0x0000000000000000,
    0x166bbd416ae88654,
];
/// `What_k` at the point `h 2^(k+1)`, for k below 6 and h below `2^(6 - k)`.
pub const fn what(k: usize, h: usize) -> u64 {
    WHAT[128 - (128 >> k) + h]
}

#[cfg(test)]
mod tests;
