//! The PRF field (SPEC.md 2.1), in little-endian words. Written by params/emit_prf.py.

/// The prime p.
pub const PRF_P: [u64; 11] = [
    0x8c5e7d52548f7a01, 0x55c244d10bbeefa9, 0x133d71eb832916c0, 0x00fe7e374c66dd73,
    0xfb1ece06cf70644b, 0xdeaed35ad896df11, 0xe3f46c08832b00fd, 0x7769964d9bf4b583,
    0x8df09fb7b963718c, 0xc5806ce44f3d7db6, 0x00000000002c32c4,
];

/// g = (p - 1) / l.
pub const PRF_G: [u64; 8] = [
    0x6b0fc8873139ee00, 0x678a99ccf9ee7ba4, 0xa84190e074038dde, 0xa0e0f7078a00b073,
    0xb391be448cc16396, 0x6ac2f1ed11b7273e, 0x5d5868e787b44bae, 0x0000000000000001,
];

/// The order l of the image of chi.
pub const PRF_L: [u64; 4] = [
    0x7cc158baa3c817eb, 0xc531d80c8f3763f7, 0x2031589db72300fa, 0x0000000000206374,
];

/// y0 for d = 256.
pub const Y0_256: [u64; 11] = [
    0x942fdd9eca8600d5, 0xeeb62c8ed86636ca, 0x7099c1b183f9fb67, 0x99f45ed7523079de,
    0x7aa9a53f45d03dd2, 0xcb82fadb73a3ee4d, 0x4af57675ec2e3793, 0xe41eccde092c1434,
    0x3ee41c6fbce84f16, 0x536b473d0caa67cf, 0x000000000012c0ce,
];

/// The constant coefficient of t' mod p, for d = 256.
pub const TP0_256: [u64; 11] = [
    0x840cc9b03e496c40, 0x91881cc007eb27c8, 0xbd002844f1b5d297, 0xac75e8d96e049d09,
    0xad978f52f627da7c, 0x4c711f69df20ad69, 0x8380d796130b920c, 0xfe389e6fcfcf2ba2,
    0x6d500ee2f249a801, 0x20e03d2d3644b4fa, 0x0000000000076396,
];

/// y0 for d = 64.
pub const Y0_64: [u64; 11] = [
    0xd384b4ebbf5839d7, 0x06c0a322d7f4796c, 0xfcb8305af6b916f4, 0x82fb96aa89a38557,
    0xb0ffe0c40140f1a3, 0xed75dc1fe0d1987c, 0x3019cbb41ff2449f, 0xc3b6ff2979674ce6,
    0xbb54769c06897607, 0x15b00a9b4fc6c950, 0x000000000023a628,
];

/// The constant coefficient of t' mod p, for d = 64.
pub const TP0_64: [u64; 11] = [
    0x1d0e480b7b8c3118, 0x71442f8a5ed9fa42, 0xf894261cc37d4945, 0x21fbce1d7378e905,
    0x73c441d945e15ea4, 0x93511dc66a83b4f3, 0x02faabaa2d200db6, 0x025cb4e1b3eccf9c,
    0x15d6e39fdd90ef00, 0xe1565f191923dfa7, 0x00000000000008c1,
];
