//! Reads off a circuit's matrices the key, counter, length and flags of every hash call.
use base::{kdom, Dg};
use prover::block::{CTL, J_K, J_LF, J_OUT, J_T};
use prover::circuit::*;
use prover::hash::{kx, T_TR};
use prover::verify::Tr;
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Debug)]
enum Wire {
    Constant(u64),
    /// equal to one other column
    Column(u32),
    /// a constant plus a combination of columns
    Affine(u64),
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Key {
    Constant(Dg),
    /// the output of the call before it, in the same hash
    Chained,
    Witness,
}
#[derive(Clone, Copy, Debug)]
pub struct Call {
    pub block: usize,
    pub key: Key,
    pub counter: Option<u64>,
    /// length and flags, if no column moves them
    pub length: Option<u64>,
    pub flags: Option<u64>,
}

/// Every linear constraint, split into its three word equations, with the copies written out.
fn equations(ci: &Circuit) -> Vec<Vec<(u32, u64)>> {
    let mut out = vec![];
    for s in (0..ci.sh.lanes).map(|l| 4 * l + 3) {
        let rows = |m: &Csr, shift: u32| -> Vec<Vec<(u32, prover::field::F)>> {
            let at = |c: u32| if c as usize >> 8 >= ci.tb { c + 256 * shift } else { c };
            (0..m.ptr.len()).map(|n| m.row(n).iter().map(|e| (at(e.0), e.1)).collect()).collect()
        };
        let all = (0..1u32 << ci.kb).flat_map(|k| rows(&ci.rep[s], k)).chain(rows(&ci.top[s], 0));
        for row in all {
            out.extend((0..3).map(|q| row.iter().filter(|e| e.1 .0[q] != 0).map(|e| (e.0, e.1 .0[q])).collect()));
        }
    }
    out
}

/// The calls in block order. A block is a call if its length word is wired.
pub fn calls(ci: &Circuit) -> Vec<Call> {
    let one = ci.sh.one();
    let mut wire: HashMap<u32, Wire> = HashMap::new();
    let mut moved: HashMap<u32, u64> = HashMap::new();
    for e in equations(ci) {
        let constant = e.iter().find(|x| x.0 == one).map_or(0, |x| x.1);
        let rest: Vec<_> = e.iter().filter(|x| x.0 != one).collect();
        let input = |c: u32| [J_T, J_LF, J_K, J_K + 1, J_K + 2, J_K + 3].contains(&(c as usize & 255));
        for x in rest.iter().filter(|x| x.1 == 1 && input(x.0)) {
            let others: Vec<_> = rest.iter().filter(|y| y.0 != x.0).collect();
            let w = match others[..] {
                [] => Wire::Constant(constant),
                [y] if y.1 == 1 && constant == 0 => Wire::Column(y.0),
                _ => Wire::Affine(constant),
            };
            if !matches!(wire.get(&x.0), Some(Wire::Constant(_))) {
                wire.insert(x.0, w);
                moved.insert(x.0, others.iter().fold(0, |a, y| a | y.1));
            }
        }
    }
    let step = |b: usize| if b >= ci.tb { 1 << ci.kb } else { 1 };
    let region = ci.reg.as_ref().map_or(0..0, |q| q.base..q.base + q.nblk);
    (ci.sh.zb() + 1..ci.sh.cap()).filter(|b| !region.contains(b)).filter_map(|b| {
        let col = |j: usize| (256 * b + j) as u32;
        // bits select children through the control byte alone
        let lf = match *wire.get(&col(J_LF))? {
            Wire::Constant(x) => Some(x),
            Wire::Affine(x) if moved[&col(J_LF)] << (64 - CTL) == 0 => Some(x),
            _ => None,
        };
        let k: Vec<_> = (0..4).map(|i| wire.get(&col(J_K + i)).copied()).collect();
        let before = |i: usize| Some(Wire::Column((256 * (b - step(b)) + J_OUT + i) as u32));
        let key = if k.iter().all(|x| matches!(x, Some(Wire::Constant(_)))) {
            Key::Constant(std::array::from_fn(|i| if let Some(Wire::Constant(x)) = k[i] { x } else { 0 }))
        } else if (0..4).all(|i| k[i] == before(i)) && lf.is_some_and(|x| x >> 32 & 1 == 0) {
            Key::Chained
        } else {
            Key::Witness
        };
        let counter = if let Some(Wire::Constant(x)) = wire.get(&col(J_T)) { Some(*x) } else { None };
        Some(Call { block: b, key, counter, length: lf.map(|x| x & 255), flags: lf.map(|x| x >> 32 & 255) })
    }).collect()
}

pub const NAMED: [&str; 15] = ["msg", "pl", "pn0", "pn1", "pn2", "pn3", "pol", "rk", "R", "sc", "st", "agg", "td", "rs", "sp"];
/// The keys of the proof inside the signature, K_1.
pub fn signature_keys() -> HashSet<Dg> {
    (0..256).map(|i| kdom(format!("ap.24.{}.{}", i / 64, i % 64).leak())).collect()
}
/// The keys that the proof system has for one circuit at rank 0: its tree and transcript keys, under each class constant.
pub fn proof_keys(ci: &Circuit) -> Vec<Dg> {
    let mut c = Cx::native();
    let reg = c.cd(&ci.vk);
    let tr = Tr::derive(&mut c, ci.kdf, reg, T_TR, ci.sh.sid() >> 32, &Kv::default());
    tr.keys().iter().flat_map(|k| (0..1024).map(|i| kx(k, i))).collect()
}
/// Calls by the name of the key under which their hash starts. A chained call counts with the call before it.
pub fn census(ci: &Circuit, names: &[&'static str]) -> BTreeMap<String, usize> {
    let sig = signature_keys();
    let (mut out, mut name) = (BTreeMap::new(), HashMap::<usize, String>::new());
    for x in calls(ci) {
        let n = match x.key {
            Key::Constant(k) if sig.contains(&k) => "signature".into(),
            Key::Constant(k) => names.iter().find(|g| kdom(g) == k).map_or("unnamed", |g| g).into(),
            Key::Witness => format!("witness, {} bytes", x.length.map_or("free".into(), |l| l.to_string())),
            Key::Chained => name[&(x.block - if x.block >= ci.tb { 1 << ci.kb } else { 1 })].clone(),
        };
        *out.entry(n.clone()).or_default() += 1;
        name.insert(x.block, n);
    }
    out
}
