//! The inner verifier of unregistered keys (unregistered-keys.md, section 5), whose wide slots hold their own
//! keys. It is forms::inner's verifier with these changes: the statement names the count s and the list's
//! digest md, no bitmap names indices, four links tie the slots' words, and seven claims leave: two on the
//! slot's small circuits, four on the wirings, and one on the record table.
//!
//! No equation ties s to the count of records, and a slot from s on needs no signature. So whoever states s
//! must set it to 16 plus the count of records that md and the record table hold. The verifier of aggregates
//! writes s so into the outer statement, and the native verifier here computes it.

use super::inner::Lattice;
use super::inner::arithmetic::Wire;
use super::inner::key_links;
use super::inner::key_links::PublicClaim;
use super::inner::lattice;
use super::inner::slot_table;
use super::inner::wire_at;
use super::inner::wirings;
use crate::boolean::opening::GroupClaims;
use crate::boolean::wide::WORD_BITS;
use crate::forms::boolean_half::Session;
use crate::forms::boolean_half::TableClaim;
use crate::forms::boolean_half::b;
use crate::forms::boolean_half::e;
use crate::lattice::inner::digest::SPARE;
use crate::lattice::inner::system::InnerSystem;
use crate::outer::context::Ctx;
use crate::outer::context::Native;
use crate::outer::field::E;
use crate::outer::hash::Salt;
use crate::outer::keccak::HW;
use crate::outer::layout::Stack;
use rayon::prelude::*;

/// The claims that leave on tables, and the count of proof words read.
#[must_use = "each claim must be held against its table"]
pub struct Leaving<V> {
    /// On the signature circuit's slot table, then on the block circuit's.
    pub tables: [TableClaim<V>; 2],
    /// The claims on the wirings gamma, beta, alpha and omega, with their names.
    pub wires: Vec<(&'static str, Wire<V>)>,
    /// The count of proof words read.
    pub used: usize,
}
impl<V: Clone> Leaving<V> {
    /// The six claims as points of the stack with their values, for the tables from the type code ty0 on.
    pub fn claims<C: Ctx<V = V>>(&self, c: &C, s: &InnerSystem, st: &Stack, ty0: usize) -> Vec<(Vec<V>, V)> {
        let (z, u) = (c.zero(), c.one());
        let tables = self
            .tables
            .iter()
            .map(|t| (slot_table::stack_point(t, WORD_BITS, st, ty0, &z, &u), t.value.clone()));
        assert!(self.wires.iter().map(|x| x.0).eq(wirings::NAMES));
        let wiring = |(k, (_, w)): (usize, &(_, Wire<V>))| {
            (wirings::stack_point(&s.shape, k, w, st, ty0 + 2 + k, &z, &u), w.value.clone())
        };
        tables.chain(self.wires.iter().enumerate().map(wiring)).collect()
    }
}
/// Verifies an inner proof on the digest md of its list, com and the count s as a word. The closing rounds
/// refuse an s above 2^n. That s is 16 plus the count of records, and above 16, is the duty of the party that
/// states it. pv gives the record table at a point (slot, address) as a hint, and the claim on it leaves too.
pub fn verify<C: Ctx>(
    s: &InnerSystem,
    c: &mut C,
    digest: &[C::V],
    com: &[C::V],
    count: &C::V,
    proof: &[u64],
    pv: impl FnOnce(&[E], &[E]) -> E,
) -> (Leaving<C::V>, PublicClaim<C::V>) {
    let n = s.p.log_keys;
    assert!(s.p.keyless && digest.len() == HW && com.len() == 1 + (HW << s.p.cap_log));
    // The n + 1 bits of s are Boolean and recompose the word s.
    let s_bits: Vec<C::V> = c.scope("inner count", |c| {
        let value = c.valk(count);
        let bits: Vec<_> = (0..=n).map(|k| c.hint_k_as(value >> k & 1, "signer count bit")).collect();
        c.assert_bits(&bits);
        let sum = c.comb_k(&bits, &(0..=n).map(|k| 1u64 << k).collect::<Vec<_>>());
        c.assert_eq_k(&sum, count, "the bits of s");
        bits
    });
    let prefix = s.stmt_prefix().into_iter().map(|x| c.ck(x));
    let mut st: Vec<C::V> = prefix.chain([com, std::slice::from_ref(count), digest].concat()).collect();
    st.resize(st.len() + s.pad(0, st.len()), c.zero());
    let (mut ses, digest_words) = Session::start(c, &s.setup, proof, &[], &st, s.digest_words());
    let Lattice { lo, wires, coms, claims } = lattice(s, c, &mut ses, com, &s_bits, &[]);
    let lane = lo.a.as_ref().expect("the link reads the slots' keys");
    let (links, words) = key_links::push_links(c, &mut ses, [&lo.l, lane], &digest_words, n, pv);
    let group = GroupClaims { coms, claims: &claims, aligned: false, shared: 0 };
    let (used, tables) =
        ses.finish_wide(c, count.clone(), &mut |c, q, ps, pj| links.eval(c, q, ps, pj), vec![group]);
    (Leaving { tables, wires, used }, words)
}
/// The native verifier, which also holds each claim against its table. records is the length of the list that
/// the caller hashed, and pv must evaluate the record table of that list: a value that came with the proof
/// would untie the slots from the records. The result is pv's value, for the next prover.
pub fn verify_native(
    s: &InnerSystem,
    salt: &Salt,
    digest: &[u64],
    com: &[u64],
    records: usize,
    proof: &[u64],
    pv: impl FnOnce(&[E], &[E]) -> E,
) -> Result<E, &'static str> {
    if records == 0 || records > (1 << s.p.log_keys) - SPARE {
        return Err("signer count");
    }
    let count = (SPARE + records) as u64;
    if digest.len() != HW || com.len() != 1 + (HW << s.p.cap_log) {
        return Err("statement length");
    }
    let mut c = Native::new();
    let k = |c: &Native, x: &[u64]| x.iter().map(|w| c.ck(*w)).collect::<Vec<_>>();
    let (digest, com, count) = (k(&c, digest), k(&c, com), c.ck(count));
    let salt = salt.map(|w| c.ck(w));
    c.set_salt(salt);
    let (o, words) = verify(s, &mut c, &digest, &com, &count, proof, pv);
    c.result()?;
    if o.used != proof.len() {
        return Err("proof length");
    }
    let wide = s.setup.prep.wide.as_ref().expect("a wide slot");
    let v = |x: &[E]| x.iter().map(|y| b(*y)).collect::<Vec<_>>();
    let names: Vec<_> =
        ["signature table", "block table"].into_iter().chain(o.wires.iter().map(|x| x.0)).collect();
    // The slot tables' and the wirings' claims are tested side by side.
    let holds = |i: usize| match o.tables.get(i) {
        Some(t) => e(wide.table_at(i, &v(&t.row), &v(&t.col), b(t.lambda))) == t.value,
        None => wire_at(&s.shape, names[i], &o.wires[i - 2].1) == o.wires[i - 2].1.value,
    };
    let held: Vec<bool> = (0..names.len()).into_par_iter().map(holds).collect();
    match names.iter().zip(held).find(|(_, held)| !held) {
        Some((name, _)) => Err(name),
        None => Ok(words.value),
    }
}
