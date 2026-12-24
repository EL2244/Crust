//! The ledger's hash H_t: unkeyed BLAKE3 of a constant 64-byte block and the data.
use prover::circuit::{Cx, Dv, In, Kv};
use prover::hash::{compress, Dg, IV};

pub const KX: u64 = 1090;
pub const KY: u64 = 1091;
pub const KZ: u64 = 1092;
pub const OUT: u64 = 1033;
const NETWORK: u64 = 1;
const CHAINID: Dg = [0; 4];
const START: u64 = 1;
const END: u64 = 2;
const PARENT: u64 = 4;
const ROOT: u64 = 8;

pub fn bytes(w: &[u64]) -> Vec<u8> {
    w.iter().flat_map(|x| x.to_le_bytes()).collect()
}

pub fn words(b: &[u8]) -> Vec<u64> {
    b.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

fn prefix(tag: u64) -> [u64; 8] {
    let [a, b, c, d] = CHAINID;
    [u64::from_le_bytes(*b"pq-hash\0"), 0, tag, NETWORK, a, b, c, d]
}

fn iv() -> Dg {
    std::array::from_fn(|i| IV[2 * i] as u64 | (IV[2 * i + 1] as u64) << 32)
}

/// H_tag outside the circuit, by the blake3 crate.
pub fn h(tag: u64, data: &[u64]) -> Dg {
    let d = blake3::hash(&bytes(&[&prefix(tag)[..], data].concat()));
    words(d.as_bytes()).try_into().unwrap()
}

fn call(c: &mut Cx, cv: &Dv, block: &[Kv], counter: u64, flags: u64) -> Dv {
    let (t, lf) = (c.ck(counter), c.ck(8 * block.len() as u64 | flags << 32));
    let input =
        std::array::from_fn(|i| if i < 4 { In::Wire(&cv[i]) } else { block.get(i - 4).map_or(In::Zero, In::Wire) });
    c.compress(&t, &lf, &input, None).1
}

/// The chaining value of chunks lo..hi. The first block of chunk 0 is the constant prefix, which costs no call.
fn subtree(c: &mut Cx, tag: u64, data: &[Kv], lo: usize, hi: usize, root: bool) -> Dv {
    let root = ROOT * root as u64;
    if hi - lo > 1 {
        let mid = lo + (hi - lo).next_power_of_two() / 2;
        let (l, r) = (subtree(c, tag, data, lo, mid, false), subtree(c, tag, data, mid, hi, false));
        let key = c.cd(&iv());
        return call(c, &key, &[l, r].concat(), 0, PARENT | root);
    }
    let first = (128 * lo).saturating_sub(8);
    let blocks: Vec<&[Kv]> = data[first..data.len().min(128 * lo + 120)].chunks(8).collect();
    let mut cv = c.cd(&if lo == 0 { compress(&iv(), &prefix(tag), 0, 64 | START << 32) } else { iv() });
    for (i, b) in blocks.iter().enumerate() {
        let start = if i == 0 && lo > 0 { START } else { 0 };
        let end = if i + 1 == blocks.len() { END | root } else { 0 };
        cv = call(c, &cv, b, lo as u64, start | end);
    }
    cv
}

/// H_tag in the circuit.
pub fn h_in(c: &mut Cx, tag: u64, data: &[Kv]) -> Dv {
    subtree(c, tag, data, 0, (data.len() + 8).div_ceil(128), true)
}

/// The header: keyed BLAKE3 of id, rank, registry key and output, under the constant key agg.
pub fn header_in(c: &mut Cx, data: &[Kv]) -> Dv {
    const KEYED: u64 = 16;
    let agg: Dg = words(&blake3::derive_key("pq shielded testagg", b"")).try_into().unwrap();
    let key = c.cd(&agg);
    let cv = call(c, &key, &data[..8], 0, KEYED | START);
    call(c, &cv, &data[8..], 0, KEYED | END | ROOT)
}
