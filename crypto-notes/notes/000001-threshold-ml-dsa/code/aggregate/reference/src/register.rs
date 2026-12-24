//! Registration and the opening of a header (scheme, section 5), with the key table of an inner proof (inner proof,
//! section 3).
use crate::Refusal;
use crate::constants::{
    ABSENT_KEY, Class, DOM_DESCRIPTOR, DOM_SHARDS, KEY_BYTES, MOST_KEYS, Q, Q2, VERSION, class_of,
    dom_key_rows,
};
use crate::inner_hash::{SaltWords, hash};
use crate::oracle;
use mldsa::{Set, Xof};
use std::collections::BTreeMap;
// No known key is short, so the unit tests put functions here under which marked keys are.
#[cfg(test)]
use tests::{stream, try_expand_a};
#[cfg(not(test))]
use {mldsa::sample::try_expand_a, oracle::matrix_stream as stream};

/// A checked header: what a verifier needs of a registered list. Only open makes one.
#[derive(Clone, Debug)]
pub struct Header {
    /// The number of keys, N.
    pub(crate) n: usize,
    /// The top of the tree of shards.
    pub(crate) top: [u64; 7],
    /// The salt's seven words, as drawn or hashed.
    pub(crate) salt: [u64; 7],
    /// The weight of each key.
    pub(crate) weights: Vec<u64>,
    /// The identifier.
    pub(crate) id: [u8; 64],
}

impl Header {
    /// The number of keys, N.
    pub fn keys(&self) -> usize {
        self.n
    }
    /// The weight of each key.
    pub fn weights(&self) -> &[u64] {
        &self.weights
    }
    /// The size class of the list.
    pub fn class(&self) -> Class {
        class_of(self.n)
    }
    /// sg_0 to sg_6, which salt the inner hash: the header's salt with the low five bits of word 5 cleared.
    pub fn inner_salt(&self) -> SaltWords {
        salt_words(&self.salt)
    }
    /// n_sh: the keys of shard sh, or 0.
    pub fn shard_keys(&self, sh: usize) -> usize {
        let (h, first) = (self.class().h, self.class().h * sh);
        if first >= self.n {
            0
        } else if self.n - first < h {
            self.n - first
        } else {
            h
        }
    }
}

/// id = H_out(aggregate/id, header).
pub fn identifier(header: &[u8]) -> [u8; 64] {
    oracle::identifier(header)
}

/// Open(bytes, id): the checks of section 5, in their order.
pub fn open(bytes: &[u8], id: &[u8; 64]) -> Result<Header, Refusal> {
    if bytes.is_empty() || !bytes.len().is_multiple_of(8) || bytes.len() > 8 * (15 + (1 << 16)) {
        return Err(Refusal::Malformed);
    }
    if bytes[0] as u64 != VERSION {
        return Err(Refusal::UnknownVersion);
    }
    if identifier(bytes) != *id {
        return Err(Refusal::WrongId);
    }
    let w = crate::words_of(bytes);
    let (u, n) = ((w[0] >> 8) & 1, (w[0] >> 32) as usize);
    if (w[0] >> 9) & 0x7f_ffff != 0 || n == 0 || n > MOST_KEYS {
        return Err(Refusal::Malformed);
    }
    let weights = if u == 1 {
        if w.len() != 15 {
            return Err(Refusal::Malformed);
        }
        vec![1; n]
    } else {
        if w.len() != 15 + n {
            return Err(Refusal::Malformed);
        }
        w[15..].to_vec()
    };
    let mut total: u128 = 0;
    for &x in &weights {
        total += x as u128;
    }
    let all_one = weights.iter().all(|&x| x == 1);
    if weights.contains(&0) || (u == 0 && all_one) || total >= 1 << 64 {
        return Err(Refusal::Malformed);
    }
    let mut top = [0u64; 7];
    top.copy_from_slice(&w[1..8]);
    let mut salt = [0u64; 7];
    salt.copy_from_slice(&w[8..15]);
    Ok(Header { n, top, salt, weights, id: *id })
}

/// How the salt is made (step 6).
#[derive(Clone, Copy, Debug)]
pub enum Salt {
    /// 56 fresh random bytes.
    Drawn([u8; 56]),
    /// H_salt of the list's tr values.
    Hashed,
}

/// sg_0 to sg_6 from a salt's words: word 5's low five bits are cleared, since a transcript counts its buffers there.
pub fn salt_words(sigma: &[u64; 7]) -> SaltWords {
    let mut s = *sigma;
    s[5] &= !31;
    s
}

/// The bytes of a header before top and after the salt (step 9): word 0, and the weights unless each is 1.
fn header_ends(list: &[(&[u8; KEY_BYTES], u64)]) -> ([u8; 8], Vec<u8>) {
    let mut all_one = true;
    for i in 0..list.len() {
        all_one &= list[i].1 == 1;
    }
    let mut weights = Vec::new();
    if !all_one {
        for i in 0..list.len() {
            weights.extend_from_slice(&list[i].1.to_le_bytes());
        }
    }
    ((VERSION | ((all_one as u64) << 8) | ((list.len() as u64) << 32)).to_le_bytes(), weights)
}

/// Rebuild(list, header): Register's steps with the header's salt in step 6; it refuses unless the header comes back.
pub fn rebuild(
    list: &[(&[u8; KEY_BYTES], u64)],
    header: &[u8],
    commit: &Commit,
) -> Result<Registration, Refusal> {
    // The length, word 0 and the weights follow from the list alone, so they are compared before any commitment.
    let (first, weights) = header_ends(list);
    if header.len() != 120 + weights.len() || header[..8] != first || header[120..] != weights[..] {
        return Err(Refusal::OtherHeader);
    }
    let mut sigma = [0u8; 56];
    sigma.copy_from_slice(&header[64..120]);
    let r = register_with(list, Salt::Drawn(sigma), commit)?;
    if r.header != header {
        return Err(Refusal::OtherHeader);
    }
    Ok(r)
}

/// What Register gives: the header and its identifier, and each shard's commitment (empty for a shard with no key).
#[derive(Clone, Debug)]
pub struct Registration {
    /// The header's bytes.
    pub header: Vec<u8>,
    /// Its identifier.
    pub id: [u8; 64],
    /// com_sh for each shard: n_sh, then 2^cap digests.
    pub coms: Vec<Vec<u64>>,
}

/// The coefficients of a key's 18 x 2 matrix below P = q q': entry (t, cl) at index 2 t + cl.
pub type KeyMatrix = Vec<[u64; 256]>;

/// Register(list, salt kind): steps 1 to 10 of section 5.
pub fn register(list: &[(&[u8; KEY_BYTES], u64)], salt: Salt) -> Result<Registration, Refusal> {
    register_with(list, salt, &commit_shard)
}

/// A way to commit a shard's key table; it must give what commit_shard gives.
pub type Commit = dyn Fn(&ShardTable, &SaltWords) -> Vec<u64>;

/// Register with another way to commit a shard, such as one that splits the rows across threads.
pub fn register_with(
    list: &[(&[u8; KEY_BYTES], u64)],
    salt: Salt,
    commit: &Commit,
) -> Result<Registration, Refusal> {
    let n = list.len();
    // Step 1.
    if n == 0 {
        return Err(Refusal::Empty);
    }
    if n > MOST_KEYS {
        return Err(Refusal::TooMany);
    }
    // Step 2: tr_i = H(pk_i, 64).
    let mut trs = Vec::with_capacity(n);
    for i in 0..n {
        trs.push(mldsa::hash::tr(list[i].0));
    }
    if let Some((i, j)) = first_repeat(&trs, 64) {
        return Err(Refusal::Duplicate(i, j));
    }
    // Step 3, in 128-bit integers.
    let mut total: u128 = 0;
    for i in 0..n {
        if list[i].1 == 0 {
            return Err(Refusal::Weights);
        }
        total += list[i].1 as u128;
    }
    if total >= 1 << 64 {
        return Err(Refusal::Weights);
    }
    // Step 4: the address is the first 8 bytes of tr.
    if let Some((i, j)) = first_repeat(&trs, 8) {
        return Err(Refusal::SameAddress(i, j));
    }
    // Step 5. Step 7 draws each matrix again, so that no more than one is held at a time.
    for i in 0..n {
        if matrix(&address(&trs[i])).is_none() || !expands(list[i].0) {
            return Err(Refusal::Short(i));
        }
    }
    // Step 6: the salt's seven words; with the low five bits of word 5 cleared they salt every call of H_in below.
    let salt_bytes = match salt {
        Salt::Drawn(b) => b,
        Salt::Hashed => salt_of_list(&trs),
    };
    let sg = crate::words_of(&salt_bytes);
    let inner_salt = salt_words(&[sg[0], sg[1], sg[2], sg[3], sg[4], sg[5], sg[6]]);
    // Step 7: each shard's commitment and descriptor; a shard with no key has the descriptor 0.
    let class = class_of(n);
    let shards = if class.ht == 0 { 1 } else { 4 };
    let mut coms = Vec::with_capacity(shards);
    let mut descriptors = Vec::with_capacity(shards);
    for sh in 0..shards {
        let first = class.h * sh;
        if first >= n {
            coms.push(Vec::new());
            descriptors.push([0u64; 7]);
            continue;
        }
        let last = if n - first < class.h { n } else { first + class.h };
        let mut keys = Vec::with_capacity(last - first);
        for i in first..last {
            keys.push(key_rows(list[i].0, &matrix(&address(&trs[i])).ok_or(Refusal::Short(i))?));
        }
        let com = commit(&ShardTable { nu: class.nu, keys, absent: absent_rows() }, &inner_salt);
        descriptors.push(descriptor(class.nu, &com, &inner_salt));
        coms.push(com);
    }
    // Steps 8 to 10.
    let top = top_of(&descriptors, &inner_salt);
    let (first, weights) = header_ends(list);
    let header = [&first[..], &oracle::bytes_of(&top), &salt_bytes, &weights].concat();
    let id = identifier(&header);
    Ok(Registration { header, id, coms })
}

/// The least j whose first width bytes repeat an earlier i's, with the least such i.
fn first_repeat(trs: &[[u8; 64]], width: usize) -> Option<(usize, usize)> {
    let mut seen = BTreeMap::new();
    for j in 0..trs.len() {
        let key = &trs[j][..width];
        if let Some(&i) = seen.get(key) {
            return Some((i, j));
        }
        seen.insert(key, j);
    }
    None
}

/// H_salt(tr_0 || ... || tr_(N-1)): 56 bytes.
pub fn salt_of_list(trs: &[[u8; 64]]) -> [u8; 56] {
    oracle::salt_of_list(trs)
}

/// address_i: the first 8 bytes of tr_i.
pub fn address(tr: &[u8; 64]) -> [u8; 8] {
    [tr[0], tr[1], tr[2], tr[3], tr[4], tr[5], tr[6], tr[7]]
}

/// H_mat(address): 57,936 bytes.
pub fn matrix_stream(address: &[u8; 8]) -> Vec<u8> {
    stream(address)
}

/// The draws of H_mat(address): 9,656 integers of 6 bytes modulo 2^46, kept below P.
pub fn matrix_draws(address: &[u8; 8]) -> Vec<u64> {
    let bytes = matrix_stream(address);
    let mut kept = Vec::with_capacity(9_656);
    for c in bytes.chunks(6) {
        let mut w = [0u8; 8];
        w[..6].copy_from_slice(c);
        let x = u64::from_le_bytes(w) % (1 << 46);
        if x < Q * Q2 {
            kept.push(x);
        }
    }
    kept
}

/// A key's matrix: coefficient u of entry (t, cl) is kept draw 256 (2 t + cl) + u; None if the matrix is short.
pub fn matrix(address: &[u8; 8]) -> Option<KeyMatrix> {
    let kept = matrix_draws(address);
    if kept.len() < 9_216 {
        return None;
    }
    let mut m = vec![[0u64; 256]; 36];
    for e in 0..36 {
        for u in 0..256 {
            m[e][u] = kept[256 * e + u];
        }
    }
    Some(m)
}

/// Whether ExpandA of the key ends within the bound of the crate mldsa on draws. Section 5 lets Register refuse a key
/// that passes it as Short.
fn expands(pk: &[u8; KEY_BYTES]) -> bool {
    let mut rho = [0u8; 32];
    rho.copy_from_slice(&pk[..32]);
    try_expand_a(Set::MlDsa65, &rho).1
}

/// The columns of a half in the order of a row: (c, h) for c = 37..73 with h innermost, then, in half 0 alone,
/// (c, h) for c < 37. Half 1's rows below 37 are zero and leave no value in a row.
fn columns(half: usize) -> Vec<(usize, usize)> {
    let mut order = Vec::with_capacity(292);
    for c in 37..73 {
        for h in 0..4 {
            order.push((c, h));
        }
    }
    if half == 0 {
        for c in 0..37 {
            for h in 0..4 {
                order.push((c, h));
            }
        }
    }
    order
}

/// What one offset puts in the key table, by l < 64 and then by column in the order of a row: entry
/// l ncol + col is R[c][64 h + l] for the col-th column (c, h). Column (c, h) takes it as the coefficient of
/// x^(64 i + l) at offset i, so this order serves the fold below.
#[derive(Clone)]
pub struct KeyRows {
    /// Half 0, 292 columns: G mod q, then A by its inverse NTT, -2^13 t1 mod q and the nibbles of tr.
    pub half0: Vec<u32>,
    /// Half 1, 144 columns: G mod q'.
    pub half1: Vec<u32>,
}

/// Lays 73 rows of 256 coefficients out by l, then by column.
fn by_column(rows: &[[u32; 256]], half: usize) -> Vec<u32> {
    let order = columns(half);
    let mut out = vec![0u32; 64 * order.len()];
    for l in 0..64 {
        for col in 0..order.len() {
            let (c, h) = order[col];
            out[l * order.len() + col] = rows[c][64 * h + l];
        }
    }
    out
}

/// Rows 0 to 35 of half 0 from a key's bytes: R[5 k + a] = NTT^-1(A^[k][a]) and R[30 + k] = -2^13 t1[k] mod q.
fn key_body(pk: &[u8; KEY_BYTES], rows: &mut [[u32; 256]]) {
    let mut t1 = [[0u32; 256]; 6];
    let rho = mldsa::encode::pk_decode(Set::MlDsa65, pk, &mut t1);
    for k in 0..6 {
        for a in 0..5 {
            let mut p = mldsa::sample::expand_a_entry(&rho, k, a);
            mldsa::ring::intt(&mut p);
            rows[5 * k + a] = p;
        }
        for j in 0..256 {
            rows[30 + k][j] = ((Q - (t1[k][j] as u64 * 8192) % Q) % Q) as u32;
        }
    }
}

/// The rows of a registered key with its matrix: R[36] holds the nibbles of tr, low nibble first, and
/// R[37 + 2 a + cl] = G[a][cl] mod q_hf.
pub fn key_rows(pk: &[u8; KEY_BYTES], m: &KeyMatrix) -> KeyRows {
    let mut rows0 = vec![[0u32; 256]; 73];
    let mut rows1 = vec![[0u32; 256]; 73];
    key_body(pk, &mut rows0);
    let tr = mldsa::hash::tr(pk);
    for u in 0..128 {
        rows0[36][u] = ((tr[u / 2] >> (4 * (u % 2))) & 15) as u32;
    }
    for e in 0..36 {
        for j in 0..256 {
            rows0[37 + e][j] = (m[e][j] % Q) as u32;
            rows1[37 + e][j] = (m[e][j] % Q2) as u32;
        }
    }
    KeyRows { half0: by_column(&rows0, 0), half1: by_column(&rows1, 1) }
}

/// The absent key's rows: the body of the key SHAKE256("aggregate/absent-key"), R[36][u] = 16 for u < 128, G = 0.
pub fn absent_rows() -> KeyRows {
    let mut pk = [0u8; KEY_BYTES];
    Xof::shake256().with(ABSENT_KEY).finish().squeeze(&mut pk);
    let mut rows0 = vec![[0u32; 256]; 73];
    key_body(&pk, &mut rows0);
    for u in 0..128 {
        rows0[36][u] = 16;
    }
    KeyRows { half0: by_column(&rows0, 0), half1: vec![0u32; 64 * 144] }
}

/// A shard's key table: its keys by offset, then the absent key up to 2^nu offsets.
pub struct ShardTable {
    /// log2 of the offsets.
    pub nu: u32,
    /// The rows of the shard's keys, n_sh of them.
    pub keys: Vec<KeyRows>,
    /// The rows of the absent key.
    pub absent: KeyRows,
}

impl ShardTable {
    /// The entries of one half at offset i and coefficient l, by column.
    fn at(&self, half: usize, i: usize, l: usize, ncol: usize) -> &[u32] {
        let rows = if i < self.keys.len() { &self.keys[i] } else { &self.absent };
        let all = if half == 0 { &rows.half0 } else { &rows.half1 };
        &all[l * ncol..(l + 1) * ncol]
    }
}

/// a b mod p, for a prime p below 2^23.
fn mul<const P: u64>(a: u64, b: u64) -> u64 {
    a * b % P
}

/// x^e mod p.
fn power<const P: u64>(x: u64, e: u64) -> u64 {
    let (mut r, mut b, mut e) = (1u64, x % P, e);
    while e > 0 {
        if e & 1 == 1 {
            r = mul::<P>(r, b);
        }
        b = mul::<P>(b, b);
        e >>= 1;
    }
    r
}

/// Positions of a coset: 8,192, each at gen^(k + brv13(y) (p - 1) / 8192).
const COSET: usize = 8192;

/// The powers w^j for j < n of the 8,192-th root w = gen^((p - 1) / 8192), with each power's Shoup factor
/// floor(w^j 2^32 / p), which turns a product by it into two products and a shift.
fn root_powers<const P: u64, const G: u64>(n: usize) -> Vec<(u32, u32)> {
    let w = power::<P>(G, (P - 1) / COSET as u64);
    let mut t = Vec::with_capacity(n);
    let mut x = 1u64;
    for _ in 0..n {
        t.push((x as u32, ((x << 32) / P) as u32));
        x = mul::<P>(x, w);
    }
    t
}

/// d w mod p, given w's Shoup factor, for d below 2^32: the result of the two products lies below 2 p. The
/// operands are 32-bit, so that each product is one of 32 by 32 bits.
fn mul_shoup<const P: u64>(d: u32, w: (u32, u32)) -> u32 {
    let r = d as u64 * w.0 as u64 - ((d as u64 * w.1 as u64) >> 32) * P;
    (if r >= P { r - P } else { r }) as u32
}

/// The values of one half's columns at the positions of coset k, by position y and then by column.
fn coset_values<const P: u64, const G: u64>(
    table: &ShardTable,
    half: usize,
    k: usize,
    roots: &[(u32, u32)],
) -> Vec<u32> {
    let ncol = columns(half).len();
    let degree = 64usize << table.nu;
    // Fold: b_r = sum_m a_(r + 8192 m) gen^(k (r + 8192 m)), with the products summed unreduced (each is below
    // 2^46, and there are at most 32 of them), for each column at once.
    let gk = power::<P>(G, k as u64);
    let mut b = vec![0u32; COSET * ncol];
    let mut acc = vec![0u64; ncol];
    let mut w_r = 1u64;
    let step = power::<P>(gk, COSET as u64);
    for r in 0..COSET {
        for col in 0..ncol {
            acc[col] = 0;
        }
        let mut w = w_r;
        let mut n = r;
        while n < degree {
            let src = table.at(half, n / 64, n % 64, ncol);
            for col in 0..ncol {
                acc[col] += src[col] as u64 * w;
            }
            w = mul::<P>(w, step);
            n += COSET;
        }
        for col in 0..ncol {
            b[r * ncol + col] = (acc[col] % P) as u32;
        }
        w_r = mul::<P>(w_r, gk);
    }
    // Transform each column: Gentleman-Sande, natural order in, bit-reversed order out, so that place y holds
    // the value at the point gen^k w^brv13(y).
    let mut len = COSET / 2;
    while len >= 1 {
        let stride = COSET / (2 * len);
        let mut start = 0;
        while start < COSET {
            for j in 0..len {
                let tw = roots[j * stride];
                // The two rows as slices of one length, so that the loop over columns has no bounds to test.
                let (front, back) = b.split_at_mut((start + j + len) * ncol);
                let top = &mut front[(start + j) * ncol..(start + j + 1) * ncol];
                let bottom = &mut back[..ncol];
                for col in 0..ncol {
                    let (u, v) = (top[col], bottom[col]);
                    let s = u + v;
                    top[col] = if s as u64 >= P { s - P as u32 } else { s };
                    bottom[col] = mul_shoup::<P>(u + P as u32 - v, tw);
                }
            }
            start += 2 * len;
        }
        len /= 2;
    }
    b
}

/// The power columns x^(j 2^o), j = 1 to count, at a point x.
fn power_columns<const P: u64>(nu: u32, x: u64, out: &mut Vec<u64>) {
    let side = (1u64 << (nu / 2)) - 1;
    let groups = [(0, 7), (3, 7), (6, side), (6 + nu as u64 / 2, side)];
    for g in 0..4 {
        let base = power::<P>(x, 1 << groups[g].0);
        let mut v = base;
        for _ in 0..groups[g].1 {
            out.push(v);
            v = mul::<P>(v, base);
        }
    }
}

/// The digests of the rows of the positions of cosets ks, each with its index in the tree.
pub fn row_digests(
    table: &ShardTable,
    salt: &SaltWords,
    ks: core::ops::Range<usize>,
) -> Vec<(usize, [u64; 7])> {
    let nu = table.nu;
    let cap = par_of(nu)[4] as usize;
    let rr = 13 - cap;
    let (roots0, roots1) = (root_powers::<Q, 10>(COSET), root_powers::<Q2, 5>(COSET));
    let mut out = Vec::with_capacity(COSET * ks.len());
    for k in ks {
        let (v0, v1) =
            (coset_values::<Q, 10>(table, 0, k, &roots0), coset_values::<Q2, 5>(table, 1, k, &roots1));
        let (g0, g1) = (power::<Q>(10, k as u64), power::<Q2>(5, k as u64));
        let mut vals = Vec::with_capacity(720);
        for y in 0..COSET {
            let t = ((y as u32).reverse_bits() >> (32 - 13)) as usize;
            let (x0, x1) = (mul::<Q>(g0, roots0[t].0 as u64), mul::<Q2>(g1, roots1[t].0 as u64));
            // Half 0: G columns, power columns, columns c < 37; then half 1's G columns and power columns.
            vals.clear();
            for col in 0..144 {
                vals.push(v0[y * 292 + col] as u64);
            }
            power_columns::<Q>(nu, x0, &mut vals);
            for col in 144..292 {
                vals.push(v0[y * 292 + col] as u64);
            }
            for col in 0..144 {
                vals.push(v1[y * 144 + col] as u64);
            }
            power_columns::<Q2>(nu, x1, &mut vals);
            let mut row = Vec::with_capacity(vals.len() / 2);
            for p in 0..vals.len() / 2 {
                row.push(vals[2 * p] + (vals[2 * p + 1] << 32));
            }
            let index = ((y >> rr) << (9 + rr)) | (k << rr) | (y % (1 << rr));
            out.push((index, hash(salt, &row, dom_key_rows(nu), 1)));
        }
    }
    out
}

/// com from the digests of all 2^22 rows in index order: four digests a step (two at the last if 22 - cap is
/// odd) until 2^cap are left. com is n_sh, then these digests.
pub fn com_of_rows(nu: u32, n_sh: usize, salt: &SaltWords, rows: Vec<[u64; 7]>) -> Vec<u64> {
    let cap = par_of(nu)[4] as usize;
    let mut level = rows;
    let mut height = 22;
    while height > cap {
        let arity = if height - cap >= 2 { 4 } else { 2 };
        let mut next = Vec::with_capacity(level.len() / arity);
        for g in 0..level.len() / arity {
            let mut ws = Vec::with_capacity(7 * arity);
            for d in 0..arity {
                ws.extend_from_slice(&level[arity * g + d]);
            }
            next.push(hash(salt, &ws, dom_key_rows(nu) + 1, 1));
        }
        level = next;
        height -= if arity == 4 { 2 } else { 1 };
    }
    let mut com = vec![n_sh as u64];
    for d in &level {
        com.extend_from_slice(d);
    }
    com
}

/// par of the inner proof's class at nu (inner proof, section 1); zeros for another nu.
fn par_of(nu: u32) -> [u64; 7] {
    match crate::constants::inner(nu) {
        Some(p) => p.par,
        None => [0; 7],
    }
}

/// com_sh: the commitment to a shard's key table (inner proof, section 3). Its cost does not depend on n_sh:
/// 2^22 rows, each of 436 evaluations and a hash.
pub fn commit_shard(table: &ShardTable, salt: &SaltWords) -> Vec<u64> {
    let mut rows = vec![[0u64; 7]; 1 << 22];
    for (index, d) in row_digests(table, salt, 0..512) {
        rows[index] = d;
    }
    com_of_rows(table.nu, table.keys.len(), salt, rows)
}

/// d_sh = Hash((nu, 3, par) || com_sh, 0x1d, 0): nine words, then com.
pub fn descriptor(nu: u32, com: &[u64], salt: &SaltWords) -> [u64; 7] {
    let par = par_of(nu);
    let mut ws = vec![nu as u64, 3];
    ws.extend_from_slice(&par);
    ws.extend_from_slice(com);
    hash(salt, &ws, DOM_DESCRIPTOR, 0)
}

/// top: d_0 alone, or the root of the binary tree over d_0..d_3 with nodes Hash(left || right, 0x1e, 0).
pub fn top_of(d: &[[u64; 7]], salt: &SaltWords) -> [u64; 7] {
    if d.len() == 1 {
        return d[0];
    }
    let left = shard_node(&d[0], &d[1], salt);
    let right = shard_node(&d[2], &d[3], salt);
    shard_node(&left, &right, salt)
}

/// A node of the tree of shards: Hash(left || right, 0x1e, 0).
fn shard_node(left: &[u64; 7], right: &[u64; 7], salt: &SaltWords) -> [u64; 7] {
    let mut ws = [0u64; 14];
    ws[..7].copy_from_slice(left);
    ws[7..].copy_from_slice(right);
    hash(salt, &ws, DOM_SHARDS, 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A key whose first 32 bytes are rho and whose other bytes are t.
    fn key(rho: u8, t: u8) -> [u8; KEY_BYTES] {
        core::array::from_fn(|i| if i < 32 { rho } else { t })
    }
    /// H_mat, but the keys (1, 1) and (2, 2) keep 9,215 and 9,216 draws, the last of them at the stream's end.
    pub(super) fn stream(at: &[u8; 8]) -> Vec<u8> {
        for (marked, kept) in [(key(1, 1), 9_215), (key(2, 2), 9_216)] {
            if *at == address(&mldsa::hash::tr(&marked)) {
                return [vec![0xff; 57_936 - 6 * kept], vec![0; 6 * kept]].concat();
            }
        }
        oracle::matrix_stream(at)
    }
    /// ExpandA, but the seed of 32 bytes 3 passes the bound.
    pub(super) fn try_expand_a(set: Set, rho: &[u8; 32]) -> (mldsa::ring::Matrix, bool) {
        let (a, whole) = mldsa::sample::try_expand_a(set, rho);
        (a, whole && *rho != [3; 32])
    }

    #[test]
    fn short_keys_are_refused() {
        let (short, full, long) = (key(1, 1), key(2, 2), key(3, 0));
        let (a, b) = (key(0, 3), key(4, 3));
        let none = |_: &ShardTable, _: &SaltWords| Vec::new();
        let verdict = |keys: &[&[u8; KEY_BYTES]]| {
            let list: Vec<_> = keys.iter().map(|k| (*k, 1)).collect();
            let (first, _) = header_ends(&list);
            let registered = register_with(&list, Salt::Hashed, &none);
            let header = registered.clone().map_or([&first[..], &[0; 112]].concat(), |r| r.header);
            assert_eq!(rebuild(&list, &header, &none).err(), registered.clone().err());
            registered.err()
        };
        assert_eq!(verdict(&[&a, &full, &b]), None);
        assert_eq!(verdict(&[&a, &full, &short]), Some(Refusal::Short(2)));
        assert_eq!(verdict(&[&a, &full, &long]), Some(Refusal::Short(2)));
        assert_eq!(verdict(&[&a, &short, &long]), Some(Refusal::Short(1)));
        assert_eq!(verdict(&[&a, &long, &short]), Some(Refusal::Short(1)));
        assert_eq!(verdict(&[&long, &short, &long]), Some(Refusal::Duplicate(0, 2)));
    }

    /// The absent key passes through no step of Register, and its ExpandA is whole.
    #[test]
    fn the_absent_key_expands() {
        let mut pk = [0u8; KEY_BYTES];
        Xof::shake256().with(ABSENT_KEY).finish().squeeze(&mut pk);
        assert!(expands(&pk))
    }
}
