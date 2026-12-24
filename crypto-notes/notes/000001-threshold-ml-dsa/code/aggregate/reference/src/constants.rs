//! Every label, domain, version byte and pinned constant of the three specifications, in one place, since they change
//! together.

/// The first byte of a header: the version.
pub const VERSION: u64 = 0x7d;
/// The labels of the oracles' calls (scheme and outer proof, section 3).
pub const LABEL_ID: &[u8] = b"aggregate/id";
/// The label of H_mat.
pub const LABEL_MATRIX: &[u8] = b"aggregate/matrix";
/// The label of H_salt.
pub const LABEL_SALT: &[u8] = b"aggregate/salt";
/// The label of an outer proof's key st.
pub const LABEL_OUTER_KEY: &[u8] = b"aggregate/outer-key";
/// The label of an outer proof's trees.
pub const LABEL_OUTER_TREE: &[u8] = b"aggregate/outer-tree";
/// The label of an outer proof's rounds.
pub const LABEL_OUTER_ROUND: &[u8] = b"aggregate/outer-round";
/// The ASCII string whose SHAKE256 gives the absent key (inner proof, section 3).
pub const ABSENT_KEY: &[u8] = b"aggregate/absent-key";

/// The domain of a transcript, of an inner proof or of the fold (scheme, section 3).
pub const DOM_TRANSCRIPT: u64 = 0x2c;
/// The tag of an inner proof's transcript.
pub const TAG_INNER: u64 = 1;
/// Domains and tags of the inner hash (scheme, section 3).
pub const DOM_ROW: u64 = 1;
/// The domain of a node of an inner proof's trees.
pub const DOM_NODE: u64 = 2;
/// The domain of a shard's descriptor.
pub const DOM_DESCRIPTOR: u64 = 0x1d;
/// The domain of a node of the tree of shards.
pub const DOM_SHARDS: u64 = 0x1e;
/// The domain of the message digest.
pub const DOM_MESSAGES: u64 = 0x29;
/// The domain of a system's key.
pub const DOM_SYSTEM: u64 = 0x20;
/// The domain of the rows of a key table's tree at a given nu; its nodes take the next value.
pub fn dom_key_rows(nu: u32) -> u64 {
    0xd800a + (1 << 8) * nu as u64
}

/// The thresholds of Nonce by the eighths e (shared tools, section 3).
pub const THR: [u64; 8] = [256, 234, 215, 197, 181, 165, 152, 139];
/// ML-DSA-65's modulus q and the second prime q' of the digest.
pub const Q: u64 = 8_380_417;
/// The second prime q'.
pub const Q2: u64 = 8_257_537;
/// The most keys of a list.
pub const MOST_KEYS: usize = 16_128;
/// The bytes of an ML-DSA-65 public key.
pub const KEY_BYTES: usize = 1_952;

/// A size class (scheme, section 2).
#[derive(Clone, Copy, Debug)]
pub struct Class {
    /// log2 of the slots of an inner proof.
    pub nu: u32,
    /// Keys a shard, H.
    pub h: usize,
    /// Signers an inner proof, Hmax.
    pub hmax: usize,
    /// The height of the tree of shards, ht.
    pub ht: usize,
    /// The free column coordinates of the accumulator, CZ.
    pub cz: usize,
    /// The system bytes: (small, fast) for one proof, then for four.
    pub bytes: [u8; 4],
}

/// The class of a list of n keys.
pub fn class_of(n: usize) -> Class {
    if n <= 256 {
        Class { nu: 8, h: 256, hmax: 192, ht: 0, cz: 19, bytes: [16, 18, 20, 22] }
    } else if n <= 1024 {
        Class { nu: 10, h: 1024, hmax: 960, ht: 0, cz: 19, bytes: [24, 26, 28, 30] }
    } else {
        Class { nu: 12, h: 4032, hmax: 4032, ht: 2, cz: 21, bytes: [48, 50, 52, 54] }
    }
}

/// A level of the outer opening: (k, rate, gq, t).
#[derive(Clone, Copy, Debug)]
pub struct Level {
    /// Coordinates folded at this level.
    pub k: usize,
    /// log2 of the inverse rate.
    pub rate: usize,
    /// The grinding value of the queries.
    pub gq: u32,
    /// The number of queries.
    pub t: usize,
}

/// A system: one of the twelve outer parameter sets (shared tools, section 10).
#[derive(Clone, Debug)]
pub struct System {
    /// The system byte.
    pub byte: u8,
    /// Its size class.
    pub class: Class,
    /// Inner proofs an aggregate covers, 1 or 4.
    pub k: usize,
    /// The stack's column and row coordinates, MU and MR.
    pub big_mu: usize,
    /// MR.
    pub big_mr: usize,
    /// The witness's coordinates.
    pub mu: usize,
    /// Banks of calls and of ANDs.
    pub nb: usize,
    /// Banks of ANDs.
    pub na: usize,
    /// Row coordinates of the matrices.
    pub m: usize,
    /// Coordinates of the statement.
    pub sl: usize,
    /// Zero words at the end of the witness.
    pub cut: u64,
    /// The grinding value of step 6.
    pub gm: u32,
    /// The levels of the opening.
    pub levels: Vec<Level>,
    /// The system's key, Hash(prefix || pieces, 0x20, 0), which tables::system_key recomputes.
    pub key: [u64; 7],
}

const fn lv(k: usize, rate: usize, gq: u32, t: usize) -> Level {
    Level { k, rate, gq, t }
}

/// The twelve system bytes, in the order of SYSTEM_KEYS.
pub const SYSTEM_BYTES: [u8; 12] = [16, 18, 20, 22, 24, 26, 28, 30, 48, 50, 52, 54];

/// The system of a byte, or None: the rows of the table of section 10.
pub fn system(byte: u8) -> Option<System> {
    let index = SYSTEM_BYTES.iter().position(|&b| b == byte)?;
    let fast = byte & 2 == 2;
    let f = [lv(6, 8, 87, 30), lv(4, 10, 86, 24)];
    // The pair's layout (MU, MR, mu, nb, na, m, sl, cut, gm), then its small and fast levels.
    let (d, small, quick): ([u64; 9], Vec<Level>, Vec<Level>) = match byte & !2 {
        16 => (
            [20, 19, 20, 136, 1, 19, 8, 360448, 401],
            vec![lv(6, 11, 411, 21), lv(5, 15, 86, 16)],
            vec![lv(6, 8, 342, 30), lv(5, 13, 402, 19)],
        ),
        24 => (
            [20, 19, 20, 157, 1, 19, 8, 262144, 401],
            vec![lv(6, 11, 411, 21), lv(5, 15, 86, 16)],
            vec![lv(6, 8, 342, 30), lv(5, 13, 402, 19)],
        ),
        48 => (
            [21, 19, 20, 187, 1, 19, 9, 98304, 465],
            vec![lv(6, 11, 214, 22), lv(5, 16, 86, 15)],
            vec![lv(6, 9, 213, 27), lv(5, 14, 87, 17)],
        ),
        20 => (
            [22, 21, 22, 540, 2, 21, 9, 1441792, 465],
            vec![lv(6, 9, 218, 26), lv(4, 13, 89, 18), lv(4, 15, 150, 16)],
            vec![f[0], f[1], lv(4, 14, 151, 17)],
        ),
        28 => (
            [22, 21, 22, 624, 2, 21, 9, 1048576, 465],
            vec![lv(6, 9, 218, 26), lv(4, 12, 86, 20), lv(4, 16, 150, 15)],
            vec![f[0], f[1], lv(4, 13, 402, 19)],
        ),
        _ => (
            [22, 21, 22, 744, 2, 21, 10, 393216, 18],
            vec![lv(6, 9, 218, 26), lv(4, 13, 89, 18), lv(4, 16, 150, 15)],
            vec![f[0], f[1], lv(4, 14, 151, 17)],
        ),
    };
    Some(System {
        byte,
        class: class_of([1, 1000, 5000][index / 4]),
        k: if byte & 4 == 0 { 1 } else { 4 },
        big_mu: d[0] as usize,
        big_mr: d[1] as usize,
        mu: d[2] as usize,
        nb: d[3] as usize,
        na: d[4] as usize,
        m: d[5] as usize,
        sl: d[6] as usize,
        cut: d[7],
        gm: d[8] as u32,
        levels: if fast { quick } else { small },
        key: SYSTEM_KEYS[index],
    })
}

/// The system keys of the published tables, by system byte 16, 18, 20, 22, 24, ..., 30, 48, ..., 54.
#[rustfmt::skip]
const SYSTEM_KEYS: [[u64; 7]; 12] = [
    [0xe112c45372965269, 0xe2799896bf20c88e, 0x09346d5cf4dd1e2d, 0x83868aa5e1ab787c, 0x9ec4428e38819d7d, 0xe4967bf17ee2405e, 0xffecc79fc4976c3e],
    [0x7fa14f737659fe3c, 0x4ee769e47d521c93, 0xca05f9f23d658c20, 0x0b41a97230122a4c, 0x7782baf8cf7a71a4, 0x06a52670c8e88ff9, 0x690c909fd2ae3235],
    [0x09266d71b1fb16ae, 0x33ebe326fa153067, 0x30167aeee577ac25, 0x46d8d879af3dc35d, 0x82e9d2a61bae5951, 0x9dc2654f273068f7, 0x52d83a9afa7b9f27],
    [0xf364cbadc5ad5598, 0xa3468599d99a4379, 0x930ec097b92b6ba5, 0x98c7e0eb2bcacf4d, 0xedd570131b18c725, 0xc210979208092526, 0xa0d6a2073316ec0c],
    [0x3ba1a64f7e4713b3, 0x4861aed9b54c5e3c, 0x4ce0343066d98375, 0xf0ad105ba49dc937, 0xa2e44445d17a53c0, 0xf4cb7a164f87fa23, 0x85976e0881d62652],
    [0x78bc87fc19fb89fa, 0xbd0c48b28b8d522d, 0x2b1736a6d1bd7e04, 0x3c1b2e6054a67896, 0xf9ed888fb34c6c65, 0xe60995e93e5292fb, 0xac4cc32ac549f0d4],
    [0x33c37d2159ce1eb0, 0x5022fd412d262e02, 0x52b10721ace58c2c, 0x0c6717d6c307bade, 0x5b98dbbef896edb4, 0x16d56945d5820301, 0x65ce70ca11bc184a],
    [0xd349995ae57217f3, 0x357669442afe5de0, 0xcc50517f2c9b6288, 0x9899dda5bd3beca8, 0x4605e6212cef50ae, 0x949fec867d4b37f3, 0xf081a5f0001f4dbe],
    [0xf557da333a429dad, 0xa0b03ae89f46dd49, 0x2dbc0184250bb29a, 0xc5db46369a7fa8ca, 0x56f548485b1d77c2, 0xb31845662fcf54ab, 0x60376b9990016ad4],
    [0x627cb1014fb858e5, 0x4da93d3f916fb591, 0xd6cad0968f9f5508, 0x3dcfe16c0b74a973, 0x163bdf213e2918a8, 0xb90ea24d038bf3f0, 0xac84caef3f1b4a6d],
    [0xe2c5ceceaf479e1b, 0xf2b2e9dfc91864f3, 0xa4f1779435ca6b56, 0x94d1c36f65580a29, 0x455d77df0f716252, 0x785963c4408c50b7, 0x86f588043b39dc0d],
    [0xfdbfdc3c924d6d7b, 0xe0b048892d1d8ca4, 0x6a36b7786887dbd0, 0xdd2dcc5b97303c19, 0xecbe1379b2565199, 0xa143e7ddf795ce10, 0xe9c58c0ef872c92f],
];

/// The parameters of an inner proof's class (inner proof, section 1).
#[derive(Clone, Debug)]
pub struct Inner {
    /// log2 of the slots.
    pub nu: u32,
    /// par: (nu, 512, t, gk, cap, 2, 1).
    pub par: [u64; 7],
    /// Coordinates of the program table's rows, entries and cells.
    pub lr: usize,
    /// le.
    pub le: usize,
    /// lc.
    pub lc: usize,
    /// MULT = (mult, lm); ONE = mult.
    pub mult: u64,
    /// lm.
    pub lm: usize,
    /// WE = (first, len), and wec.
    pub we: (u64, usize),
    /// wec.
    pub wec: u64,
    /// WK = (first, len), and wkc if WK lies outside MC.
    pub wk: (u64, usize),
    /// wkc.
    pub wkc: Option<u64>,
    /// CK and MC, blocks (first, len).
    pub ck: (u64, usize),
    /// MC.
    pub mc: (u64, usize),
    /// Clear words of a half, and lv.
    pub nclear: usize,
    /// lv.
    pub lv: usize,
    /// hc, KB and g0.
    pub hc: usize,
    /// KB.
    pub kb: usize,
    /// g0.
    pub g0: u32,
    /// Row bits of group 0; of group 1; columns of O2.
    pub group0_rows: usize,
    /// Row bits of group 1.
    pub group1_rows: usize,
    /// Columns of O2.
    pub o2_columns: usize,
    /// The levels of the opening: (fold, rate, queries).
    pub levels: [(usize, usize, usize); 2],
    /// pow_0, pow_1, pow_2.
    pub pow: [u32; 3],
    /// Proof words.
    pub words: usize,
    /// vk, as section 12 prints it.
    pub vk: [u64; 7],
    /// The SHA-256 digests of the files of Kw (half 0, half 1) and clear_at, as section 12 prints them.
    pub files: [&'static str; 3],
}

/// The inner parameters at nu = 8, 10 or 12.
pub fn inner(nu: u32) -> Option<Inner> {
    let p = |t, gk, cap| [nu as u64, 512, t, gk, cap, 2, 1];
    Some(match nu {
        8 => Inner {
            nu,
            par: p(25, 19, 4),
            lr: 12,
            le: 12,
            lc: 13,
            mult: 3072,
            lm: 9,
            we: (2048, 10),
            wec: 0,
            wk: (1792, 8),
            wkc: Some(1024),
            ck: (3416, 2),
            mc: (3072, 10),
            nclear: 9077,
            lv: 14,
            hc: 11,
            kb: 36,
            g0: 22,
            group0_rows: 15,
            group1_rows: 12,
            o2_columns: 28,
            levels: [(3, 6, 72), (4, 8, 52)],
            pow: [16, 12, 13],
            words: 76_670,
            vk: [
                0x17b26cfd5798ae11,
                0xb74ff390b4580816,
                0x8dc379845d861b93,
                0x548d180900fa10c9,
                0x0e31417b72db5085,
                0x29147f2b6828a201,
                0xc7e9786fa8683d00,
            ],
            files: [
                "d36beb3036a28209a16876d0ea5fe915cad91aa60051c12b733ea4c37d99dae0",
                "cbf3e9e9af6653901174c6e423139532447e8731cceee19e2c9a802f97da03b1",
                "ca47803393b11c216342a63df298cde3bcca58a7d35d26f4370c568e8b5f2859",
            ],
        },
        10 => Inner {
            nu,
            par: p(34, 17, 5),
            lr: 13,
            le: 13,
            lc: 14,
            mult: 3072,
            lm: 9,
            we: (4096, 12),
            wec: 0,
            wk: (2048, 10),
            wkc: None,
            ck: (1792, 2),
            mc: (0, 12),
            nclear: 11445,
            lv: 15,
            hc: 12,
            kb: 36,
            g0: 22,
            group0_rows: 17,
            group1_rows: 13,
            o2_columns: 56,
            levels: [(4, 6, 72), (4, 8, 52)],
            pow: [16, 12, 14],
            words: 91_975,
            vk: [
                0x1fdd4c8d4c8b5603,
                0x959fd5da5575ce94,
                0x13afb988aaa6fa74,
                0xedccf0c164859eef,
                0x8b19b0a4e023dddf,
                0xd2c14845ec0cdadb,
                0x86ae4d3748988b5f,
            ],
            files: [
                "cc390f65e156bb7801106d879c5755f2958ae04b57a80ae3af13e271138cd8b5",
                "a9f69169e84579baf816e7f59e7ec82469f64ae643a9efbe292f8ca69915866b",
                "f3570c26f9f7e03c5c6d7582e0d22cff707a517aa7797986b0910a2f6002ebde",
            ],
        },
        12 => Inner {
            nu,
            par: p(50, 19, 5),
            lr: 15,
            le: 15,
            lc: 15,
            mult: 2048,
            lm: 10,
            we: (16384, 14),
            wec: 0,
            wk: (4096, 12),
            wkc: None,
            ck: (1792, 2),
            mc: (0, 13),
            nclear: 15861,
            lv: 17,
            hc: 14,
            kb: 37,
            g0: 23,
            group0_rows: 19,
            group1_rows: 15,
            o2_columns: 56,
            levels: [(4, 7, 64), (5, 9, 48)],
            pow: [20, 16, 16],
            words: 114_597,
            vk: [
                0xe7ee83c3d685b470,
                0x8705986d89b8ff63,
                0xefc0ed0563ceeecd,
                0x38ade15569d7f17e,
                0x3587257df7162f1b,
                0x33b424deeecdea21,
                0xe02edef31593da01,
            ],
            files: [
                "e51c31db0bc4fe90bc26a437b110197015e02245eaa3a93b874d2fe199848728",
                "bfc3645480e1681a113c399fda2977fff7a3806b735240e6935480330cef445c",
                "e6c3e470e6416081ffd3965d0224b0cbd666bad9337397a5ade2cf9a582b4d95",
            ],
        },
        _ => return None,
    })
}

// The module aggregate.

/// The bytes of the longest aggregate of a class, less 4 bw for its bitmaps (scheme, section 9).
pub fn longest_aggregate(nu: u32) -> usize {
    match nu {
        8 => 80_261,
        10 => 82_597,
        _ => 84_165,
    }
}
