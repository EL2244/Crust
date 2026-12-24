//! Inner values and functions for tests.
#![allow(missing_docs)]
use crate::Digest;
use crate::Party;
use crate::frame::h;
use crate::group::Group;
use crate::params::Row;
pub use crate::pieces::check::probe as check;
use crate::pieces::describe::CONTEXT;
use crate::pieces::describe::Description;
use crate::pieces::family;
pub use crate::pieces::keygen::probe::secrets;
pub use crate::pieces::keygen::probe::slip;
pub use crate::pieces::keygen::probe::slip_search;
use crate::pieces::labels;
use crate::pieces::ramp;
use crate::pieces::sets;
use crate::pieces::shares::Shares;
pub use crate::pieces::shares::probe as shares;
use crate::pieces::transcript::Transcript;
use crate::wipe::Wiped;

/// A group under the name of 64 bytes of value 3, with a key of zeros.
pub(crate) fn group(row: &Row) -> Box<Group> {
    let (pk, low) = (vec![0; row.set.pk_len()], vec![[0; 256]; row.k2()]);
    Group::new(row, &[2; 64], &[3; 64], &pk, low, Vec::new()).unwrap()
}
/// The fault number 12 of hooks::strike, in a weight of the row of a group that a load has just formed.
pub(crate) fn struck(mut g: Box<Group>) -> Box<Group> {
    g.row.sizes[0].w[0] ^= i64::from(crate::hooks::strikes() == 12);
    g
}
/// The values of party i, where the seed at place m is H("test", [le(m, 8)], 32), the salt has the value 4 and the
/// party's seed the value 5.
pub(crate) fn shares(row: &Row, i: Party) -> (Shares, Wiped<Digest>) {
    let seed = |m: usize| h(b"test").part(&(m as u64).to_le_bytes()).public::<32>();
    let seeds: Vec<u8> =
        sets::holding(&family::holders(row), sets::one(i)).into_iter().flat_map(seed).collect();
    Shares::new(&group(row), &[4; 64], i, &[5; 64], &seeds).unwrap()
}
/// Values for the vectors.
pub fn lines() -> Vec<(String, Vec<u8>)> {
    let mut out = Vec::new();
    for (number, i, set) in [(5, 4, 0b1101111010), (203, 2, 0b11010), (204, 5, 0b10011), (12, 7, 0x6_f5ea)] {
        let row = Row::find(number).unwrap();
        out.extend(shares::lines(&row, i, set));
        if row.nc > 0 {
            out.push((format!("row {number} hits"), check::hits(&row, &[3; 64], i, &shares(&row, i).0, 70)));
        }
    }
    out
}
/// The entry of a corrupt party, which signs any body under the view before round r.
pub fn entry(seed: &[u8; 64], description: &[u8], replies: &[Vec<u8>], body: &[u8]) -> Vec<u8> {
    let d = Description::read(description).unwrap();
    let (i, r, mut view) = (d.party_of(seed).unwrap(), replies.len() as u8 + 1, d.did);
    (1..).zip(replies).for_each(|(r, all)| view = labels::view(&view, r, all));
    let signed = labels::entry(&d.did, &view, r, i, body);
    let sig = crate::ext::sign(&ramp::sub_seed(seed, b"identity").0, CONTEXT, &signed, &[0; 32]).unwrap();
    [body, &sig].concat()
}
/// The commitment of round 5 to an opening, under the replies of the rounds 1 to 4.
pub fn commitment(seed: &[u8; 64], description: &[u8], replies: &[Vec<u8>], opening: &[u8]) -> Digest {
    let d = Description::read(description).unwrap();
    let mut view = d.did;
    (1..).zip(&replies[..4]).for_each(|(r, all)| view = labels::view(&view, r, all));
    ramp::contribution(&d.did, &view, d.party_of(seed).unwrap(), opening)
}
/// The store with its seeds under another value in place of the mac, so that the mac alone is false.
pub fn under_other_mac(seed: &[u8; 64], store: &[u8], record: usize, flip: u8) -> Vec<u8> {
    let (mut out, from, to) = (store.to_vec(), record + 64, store.len() - 128);
    crate::wipe::xor(&mut out[from..to], &h(b"box").part(seed).part(&store[to..to + 64]).stream(to - from).0);
    out[to + 63] ^= flip;
    let pad = h(b"box").part(seed).part(&out[to..to + 64]).stream(to - from);
    crate::wipe::xor(&mut out[from..to], &pad.0);
    out
}
/// The number of seeds that each party sends in round 2, by the count that lengths read and by the lists.
pub fn sent(description: &[u8]) -> Vec<[usize; 2]> {
    let run = Transcript::new(Description::read(description).unwrap());
    (1..=run.d.n()).map(|j| [run.sent(j), run.sent_below(j, run.d.n() + 1)]).collect()
}
/// t0 as the group holds it.
pub fn low(g: &Group) -> Vec<i32> {
    g.low.concat()
}
