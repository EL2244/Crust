//! The compression function of SHA-512 (FIPS 180-4, section 6.4), on plain words and on vector types. States
//! and blocks hold the words of SHA-512, which read bytes big-endian.
/// The initial hash value (section 5.3.5).
pub const IV: [u64; 8] = [
    0x6a09_e667_f3bc_c908,
    0xbb67_ae85_84ca_a73b,
    0x3c6e_f372_fe94_f82b,
    0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1,
    0x9b05_688c_2b3e_6c1f,
    0x1f83_d9ab_fb41_bd6b,
    0x5be0_cd19_137e_2179,
];
/// The round constants (section 4.2.3).
pub const K: [u64; 80] = [
    0x428a_2f98_d728_ae22,
    0x7137_4491_23ef_65cd,
    0xb5c0_fbcf_ec4d_3b2f,
    0xe9b5_dba5_8189_dbbc,
    0x3956_c25b_f348_b538,
    0x59f1_11f1_b605_d019,
    0x923f_82a4_af19_4f9b,
    0xab1c_5ed5_da6d_8118,
    0xd807_aa98_a303_0242,
    0x1283_5b01_4570_6fbe,
    0x2431_85be_4ee4_b28c,
    0x550c_7dc3_d5ff_b4e2,
    0x72be_5d74_f27b_896f,
    0x80de_b1fe_3b16_96b1,
    0x9bdc_06a7_25c7_1235,
    0xc19b_f174_cf69_2694,
    0xe49b_69c1_9ef1_4ad2,
    0xefbe_4786_384f_25e3,
    0x0fc1_9dc6_8b8c_d5b5,
    0x240c_a1cc_77ac_9c65,
    0x2de9_2c6f_592b_0275,
    0x4a74_84aa_6ea6_e483,
    0x5cb0_a9dc_bd41_fbd4,
    0x76f9_88da_8311_53b5,
    0x983e_5152_ee66_dfab,
    0xa831_c66d_2db4_3210,
    0xb003_27c8_98fb_213f,
    0xbf59_7fc7_beef_0ee4,
    0xc6e0_0bf3_3da8_8fc2,
    0xd5a7_9147_930a_a725,
    0x06ca_6351_e003_826f,
    0x1429_2967_0a0e_6e70,
    0x27b7_0a85_46d2_2ffc,
    0x2e1b_2138_5c26_c926,
    0x4d2c_6dfc_5ac4_2aed,
    0x5338_0d13_9d95_b3df,
    0x650a_7354_8baf_63de,
    0x766a_0abb_3c77_b2a8,
    0x81c2_c92e_47ed_aee6,
    0x9272_2c85_1482_353b,
    0xa2bf_e8a1_4cf1_0364,
    0xa81a_664b_bc42_3001,
    0xc24b_8b70_d0f8_9791,
    0xc76c_51a3_0654_be30,
    0xd192_e819_d6ef_5218,
    0xd699_0624_5565_a910,
    0xf40e_3585_5771_202a,
    0x106a_a070_32bb_d1b8,
    0x19a4_c116_b8d2_d0c8,
    0x1e37_6c08_5141_ab53,
    0x2748_774c_df8e_eb99,
    0x34b0_bcb5_e19b_48a8,
    0x391c_0cb3_c5c9_5a63,
    0x4ed8_aa4a_e341_8acb,
    0x5b9c_ca4f_7763_e373,
    0x682e_6ff3_d6b2_b8a3,
    0x748f_82ee_5def_b2fc,
    0x78a5_636f_4317_2f60,
    0x84c8_7814_a1f0_ab72,
    0x8cc7_0208_1a64_39ec,
    0x90be_fffa_2363_1e28,
    0xa450_6ceb_de82_bde9,
    0xbef9_a3f7_b2c6_7915,
    0xc671_78f2_e372_532b,
    0xca27_3ece_ea26_619c,
    0xd186_b8c7_21c0_c207,
    0xeada_7dd6_cde0_eb1e,
    0xf57d_4f7f_ee6e_d178,
    0x06f0_67aa_7217_6fba,
    0x0a63_7dc5_a2c8_98a6,
    0x113f_9804_bef9_0dae,
    0x1b71_0b35_131c_471b,
    0x28db_77f5_2304_7d84,
    0x32ca_ab7b_40c7_2493,
    0x3c9e_be0a_15c9_bebc,
    0x431d_67c4_9c10_0d4c,
    0x4cc5_d4be_cb3e_42b6,
    0x597f_299c_fc65_7e2a,
    0x5fcb_6fab_3ad6_faec,
    0x6c44_198c_4a47_5817,
];

/// The compression as the standard states it. It fixes the constant starts, and the tests compare the other
/// forms with it.
pub const fn compress_plain(h: [u64; 8], block: [u64; 16]) -> [u64; 8] {
    let mut w = [0u64; 80];
    let mut t = 0;
    while t < 80 {
        w[t] = if t < 16 {
            block[t]
        } else {
            let (x, y) = (w[t - 15], w[t - 2]);
            let s0 = x.rotate_right(1) ^ x.rotate_right(8) ^ x >> 7;
            let s1 = y.rotate_right(19) ^ y.rotate_right(61) ^ y >> 6;
            s1.wrapping_add(w[t - 7]).wrapping_add(s0).wrapping_add(w[t - 16])
        };
        t += 1
    }
    let mut s = h;
    t = 0;
    while t < 80 {
        let [a, b, c, d, e, f, g, last] = s;
        let big1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
        let big0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
        let t1 = last.wrapping_add(big1).wrapping_add(e & f ^ !e & g).wrapping_add(K[t]).wrapping_add(w[t]);
        let t2 = big0.wrapping_add(a & b ^ a & c ^ b & c);
        s = [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g];
        t += 1
    }
    t = 0;
    while t < 8 {
        s[t] = s[t].wrapping_add(h[t]);
        t += 1
    }
    s
}

/// One word of one or more states side by side, with the operations of a round.
pub trait Words: Copy {
    /// The word x in each state.
    fn all(x: u64) -> Self;
    /// The sum modulo 2^64.
    fn add(self, b: Self) -> Self;
    /// The exclusive or of three words.
    fn xor3(self, b: Self, c: Self) -> Self;
    /// Rotates left by L bits. R is 64 - L, for types that rotate by two shifts.
    fn rol<const L: i32, const R: i32>(self) -> Self;
    /// Shifts right by 6 bits.
    fn shr6(self) -> Self;
    /// Shifts right by 7 bits.
    fn shr7(self) -> Self;
    /// The bits of b where self has a one, and those of c elsewhere.
    fn ch(self, b: Self, c: Self) -> Self;
    /// The majority of three bits.
    fn maj(self, b: Self, c: Self) -> Self;
}
impl Words for u64 {
    #[inline(always)]
    fn all(x: u64) -> Self {
        x
    }
    #[inline(always)]
    fn add(self, b: Self) -> Self {
        self.wrapping_add(b)
    }
    #[inline(always)]
    fn xor3(self, b: Self, c: Self) -> Self {
        self ^ b ^ c
    }
    #[inline(always)]
    fn rol<const L: i32, const R: i32>(self) -> Self {
        self.rotate_left(L as u32)
    }
    #[inline(always)]
    fn shr6(self) -> Self {
        self >> 6
    }
    #[inline(always)]
    fn shr7(self) -> Self {
        self >> 7
    }
    #[inline(always)]
    fn ch(self, b: Self, c: Self) -> Self {
        c ^ (self & (b ^ c))
    }
    #[inline(always)]
    fn maj(self, b: Self, c: Self) -> Self {
        b ^ ((self ^ b) & (b ^ c))
    }
}

/// Sixteen rounds from round 16 g on. After the first sixteen, each round first makes its word of the
/// schedule in place.
#[inline(always)]
pub fn sixteen<T: Words>(s: &mut [T; 8], w: &mut [T; 16], g: usize) {
    let k = &K.as_chunks::<16>().0[g];
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut x, mut y] = *s;
    macro_rules! round {
        ($i:literal, $a:ident, $b:ident, $c:ident, $d:ident, $e:ident, $f:ident, $g:ident, $h:ident) => {
            if g > 0 {
                let (p, q) = (w[($i + 1) % 16], w[($i + 14) % 16]);
                let s0 = p.rol::<63, 1>().xor3(p.rol::<56, 8>(), p.shr7());
                let s1 = q.rol::<45, 19>().xor3(q.rol::<3, 61>(), q.shr6());
                w[$i] = w[$i].add(s0).add(w[($i + 9) % 16].add(s1))
            }
            let big1 = $e.rol::<50, 14>().xor3($e.rol::<46, 18>(), $e.rol::<23, 41>());
            let big0 = $a.rol::<36, 28>().xor3($a.rol::<30, 34>(), $a.rol::<25, 39>());
            let t1 = $h.add(w[$i].add(T::all(k[$i]))).add($e.ch($f, $g)).add(big1);
            $d = $d.add(t1);
            $h = t1.add(big0.add($a.maj($b, $c)));
        };
    }
    round!(0, a, b, c, d, e, f, x, y);
    round!(1, y, a, b, c, d, e, f, x);
    round!(2, x, y, a, b, c, d, e, f);
    round!(3, f, x, y, a, b, c, d, e);
    round!(4, e, f, x, y, a, b, c, d);
    round!(5, d, e, f, x, y, a, b, c);
    round!(6, c, d, e, f, x, y, a, b);
    round!(7, b, c, d, e, f, x, y, a);
    round!(8, a, b, c, d, e, f, x, y);
    round!(9, y, a, b, c, d, e, f, x);
    round!(10, x, y, a, b, c, d, e, f);
    round!(11, f, x, y, a, b, c, d, e);
    round!(12, e, f, x, y, a, b, c, d);
    round!(13, d, e, f, x, y, a, b, c);
    round!(14, c, d, e, f, x, y, a, b);
    round!(15, b, c, d, e, f, x, y, a);
    *s = [a, b, c, d, e, f, x, y]
}
/// The compression, with a call after each sixteen rounds.
#[inline(always)]
pub fn compress_paced<T: Words>(h: &mut [T; 8], block: &[T; 16], between: impl Fn()) {
    let (mut s, mut w) = (*h, *block);
    sixteen(&mut s, &mut w, 0);
    between();
    for g in 1..5 {
        sixteen(&mut s, &mut w, g);
        between()
    }
    for (x, y) in h.iter_mut().zip(s) {
        *x = x.add(y)
    }
}
/// The compression.
#[inline(always)]
pub fn compress<T: Words>(h: &mut [T; 8], block: &[T; 16]) {
    compress_paced(h, block, || ())
}

/// A way to run the compression on one or more states side by side.
pub trait Blocks {
    /// One word of each state.
    type V: Copy;
    /// The word x in each state.
    fn all(&self, x: u64) -> Self::V;
    /// The exclusive or.
    fn mix(&self, a: Self::V, b: Self::V) -> Self::V;
    /// Each word with its bytes in the other order.
    fn turn(&self, a: Self::V) -> Self::V;
    /// Compresses one block into each state.
    fn compress(&self, h: &mut [Self::V; 8], block: &[Self::V; 16]);
}
/// A form on one state that may run several blocks from that state at the price of one.
pub trait Lone: Blocks<V = u64> {
    /// The count of blocks that cost no more than one, from 1 to 4.
    fn at_once(&self) -> usize {
        1
    }
    /// The state after each of the first n blocks, each from h.
    fn each(&self, h: &[u64; 8], blocks: &[[u64; 16]; 4], n: usize) -> [[u64; 8]; 4] {
        let mut out = [*h; 4];
        out.iter_mut().zip(blocks).take(n).for_each(|(o, b)| self.compress(o, b));
        out
    }
}
impl Lone for crate::keccak::One {}
impl Blocks for crate::keccak::One {
    type V = u64;
    #[inline(always)]
    fn all(&self, x: u64) -> u64 {
        x
    }
    #[inline(always)]
    fn mix(&self, a: u64, b: u64) -> u64 {
        a ^ b
    }
    #[inline(always)]
    fn turn(&self, a: u64) -> u64 {
        a.swap_bytes()
    }
    fn compress(&self, h: &mut [u64; 8], block: &[u64; 16]) {
        compress(h, block)
    }
}
