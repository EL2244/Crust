//! The outputs of the two leaves for twice-shifted keys, with two rows a payment.
use crate::leaves::*;
use crate::regions::*;
use prover::cx::*;
use shifted_keys::signer::Params;

pub const JOIN: u64 = 1031;
pub const ROW_FACT: u64 = 1091;
pub const KEYS: u64 = 1092;
pub const LINKS: u64 = 1093;
/// H(lk_0, kd_0, lk_1, kd_1), or H(lk, kd) for one key
pub fn link(c: &mut Cx, p: &Params, r: &LinkRegion, d: &Data) -> Dv {
    let k = links(c, p, r, &d.words, &d.salts);
    hash(c, &p.chain, LINKS, &k.iter().flatten().collect::<Vec<_>>())
}
/// The join of the row facts H(H(kd_0, kd_1), phi). The rows of a payment are numbered 0 and 1, and share phi and the builds' hash.
pub fn row_facts(c: &mut Cx, p: &Params, r: &RowRegion, d: &Data) -> Dv {
    let mut facts = vec![];
    for s in rows(c, p, r, &d.words).chunks(2) {
        for (n, x) in s.iter().enumerate() {
            c.eqk(&x.number, &c.ck(r.number_word(n as u8)));
        }
        c.eqd(&s[0].phi, &s[1].phi);
        c.eqd(s[0].bw.as_ref().unwrap(), s[1].bw.as_ref().unwrap());
        let kw = hash(c, &p.chain, KEYS, &[&s[0].kd, &s[1].kd]);
        facts.push(hash(c, &p.chain, ROW_FACT, &[&kw, &s[0].phi]));
    }
    while facts.len() > 1 {
        facts = facts.chunks(2).map(|x| hash(c, &p.chain, JOIN, &[&x[0], &x[1]])).collect();
    }
    facts.pop().unwrap()
}
