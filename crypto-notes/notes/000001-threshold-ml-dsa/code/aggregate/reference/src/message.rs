//! Messages (scheme, sections 4 and 7) and the message table's extension MM and Msg (shared tools, section 8).
use crate::constants::DOM_MESSAGES;
use crate::field::{E4, Field, eq_at, eq_table};
use crate::inner_hash::{SaltWords, hash_counted};

/// The longest message M' in bytes.
pub const LONGEST: usize = 207;

/// Whether bytes are a message M' of section 4: at most 207 bytes, in the pure or the pre-hashed form.
pub fn is_message(m: &[u8]) -> bool {
    if m.len() < 2 || m.len() > LONGEST || m.len() < 2 + m[1] as usize {
        return false;
    }
    let body = &m[2 + m[1] as usize..];
    // The identifiers of SHA-512, SHA3-512 and SHAKE256 differ in their last byte.
    let oid = [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02];
    m[0] == 0
        || (m[0] == 1 && body.len() == 75 && body[..10] == oid && [0x03, 0x0a, 0x0c].contains(&body[10]))
}

/// A pair list: pairs (index, message).
pub type PairList<'a> = &'a [(usize, &'a [u8])];

/// Whether a pair list is well formed (section 1): not empty, with strictly rising indices and messages of section 4.
pub fn is_pair_list(list: PairList) -> bool {
    let mut formed = !list.is_empty();
    for a in 0..list.len() {
        formed &= (a == 0 || list[a - 1].0 < list[a].0) && is_message(list[a].1);
    }
    formed
}

/// words(M'): 27 words, with SHAKE256's padding at byte 71 or 207 and a last word that says which. It takes at most
/// 207 bytes, as is_message requires.
pub fn words(m: &[u8]) -> [u64; 27] {
    let mut b = [0u8; 208];
    b[..m.len()].copy_from_slice(m);
    b[m.len()] ^= 0x1f;
    let mut w = [0u64; 27];
    if m.len() <= 71 {
        b[71] ^= 0x80;
    } else {
        b[207] ^= 0x80;
        w[26] = u64::MAX;
    }
    for i in 0..26 {
        let c = &b[8 * i..8 * i + 8];
        w[i] = u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]);
    }
    w
}

/// The code: for each longest run of rl equal messages of L bytes, the word rl + 2^16 L and the message in words.
pub fn code(messages: &[&[u8]]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < messages.len() {
        let mut j = i;
        while j < messages.len() && messages[j] == messages[i] {
            j += 1;
        }
        let m = messages[i];
        out.push((j - i) as u64 + ((m.len() as u64) << 16));
        for c in m.chunks(8) {
            let mut b = [0u8; 8];
            b[..c.len()].copy_from_slice(c);
            out.push(u64::from_le_bytes(b));
        }
        i = j;
    }
    out
}

/// The message digest md = HashCounted(code, 0x29, 1).
pub fn digest(salt: &SaltWords, messages: &[&[u8]]) -> [u64; 7] {
    hash_counted(salt, &code(messages), DOM_MESSAGES, 1)
}

/// The message table: rows 0 to 63 hold words(M'_1), row 63 + a holds words(M'_a), and later rows are zero. It takes 1
/// to 2^nu - 64 messages that pass is_message.
pub fn table(nu: u32, messages: &[&[u8]]) -> Vec<[u64; 27]> {
    let mut t = vec![[0u64; 27]; 1 << nu];
    for r in 0..64 {
        t[r] = words(messages[0]);
    }
    for a in 0..messages.len() {
        t[64 + a] = words(messages[a]);
    }
    t
}

/// (cr_i, idx_i): where word i of a message sits in the slot circuit's table.
fn place(i: usize) -> (u64, u64) {
    if i < 9 {
        (1, 8 + i as u64)
    } else if i < 26 {
        (1, 23 + i as u64)
    } else {
        (0, 2)
    }
}

/// MM(zo, (b: 6, cr, idx: 13)): the extension of one message table; zo has at least nu coordinates.
pub fn mm(zo: &[E4], b: &[E4], cr: E4, idx: &[E4], table: &[[u64; 27]]) -> E4 {
    // by_byte[256 p + v] sums eq(b, 8 p + l) over the set bits l of the byte v.
    let eb = eq_table(b);
    let mut by_byte = vec![E4::ZERO; 8 * 256];
    for p in 0..8 {
        for v in 1..256 {
            let l = (v as u32).trailing_zeros() as usize;
            by_byte[256 * p + v] = by_byte[256 * p + (v & (v - 1))] + eb[8 * p + l];
        }
    }
    let mut at = [E4::ZERO; 27];
    for i in 0..27 {
        let (c, x) = place(i);
        at[i] = (if c == 1 { cr } else { E4::ONE + cr }) * eq_at(idx, x);
    }
    // eq(zo, j) for the rows of the table; coordinates above them must be zero.
    let n = table.len().trailing_zeros() as usize;
    let ez = eq_table(&zo[..n]);
    let mut high = E4::ONE;
    for i in n..zo.len() {
        high *= E4::ONE + zo[i];
    }
    let mut total = E4::ZERO;
    for j in 0..table.len() {
        let mut row = E4::ZERO;
        for i in 0..27 {
            let mut bits = E4::ZERO;
            for p in 0..8 {
                bits += by_byte[256 * p + ((table[j][i] >> (8 * p)) & 0xff) as usize];
            }
            row += at[i] * bits;
        }
        total += ez[j] * row;
    }
    high * total
}

/// Msg(A) for A = (col: MU, row: MR, sel: 2, tab: 4): the message tables of all k proofs, at table 14.
pub fn msg(a: &[E4], big_mu: usize, big_mr: usize, nu: usize, tables: &[Vec<[u64; 27]>]) -> E4 {
    let (col, row) = (&a[..big_mu], &a[big_mu..big_mu + big_mr]);
    let (sel, tab) = (&a[big_mu + big_mr..big_mu + big_mr + 2], &a[big_mu + big_mr + 2..]);
    let mut f = eq_at(tab, 14);
    for i in nu + 2..big_mu {
        f *= E4::ONE + col[i];
    }
    for i in 18..big_mr {
        f *= E4::ONE + row[i];
    }
    let b = [row[0], row[1], row[2], row[3], sel[0], sel[1]];
    let mut s = E4::ZERO;
    for c in 0..tables.len() {
        s += eq_at(&col[..2], c as u64) * mm(&col[2..nu + 2], &b, row[4], &row[5..18], &tables[c]);
    }
    f * s
}
