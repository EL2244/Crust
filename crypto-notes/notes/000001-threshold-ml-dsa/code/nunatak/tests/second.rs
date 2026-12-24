//! An import needs pk alone, and an approval that the Party of such a false import makes is refused at the Party that
//! holds the true share.
mod common;
#[path = "common/handing.rs"]
mod handing;

use common::World;
use common::links::{self, Caller, Links};
use harness::Meter;
use harness::seed::Seeds;
use nunatak::keygen::{COEFFS, Job, Listed, S1_LEN, S2_LEN, Share};
use nunatak::party::{Approval, Party, Signed};
use nunatak::{Abort, Roles};

const Q: u32 = 8380417;

/// pack(v, 23) of the specification.
fn pack(v: &[u32]) -> Vec<u8> {
    let mut out = vec![0u8; (v.len() * 23).div_ceil(8)];
    for bit in 0..v.len() * 23 {
        out[bit / 8] |= (((v[bit / 23] >> (bit % 23)) & 1) as u8) << (bit % 8);
    }
    out
}

/// Value i of t1, from the fields of ten bits after rho.
fn t1(pk: &[u8], i: usize) -> u32 {
    (0..10).map(|b| (((pk[32 + (10 * i + b) / 8] >> ((10 * i + b) % 8)) & 1) as u32) << b).sum()
}

/// A party's bytes from pk alone: t0 = 0, pieces 0 and 1 zero, piece 2 = (0, 2^13 t1 + shift), and their digest.
fn false_bytes(pk: &[u8], party: usize, shift: u32) -> Vec<u8> {
    let mut bytes = pk.to_vec();
    bytes.extend(pack(&[0; S2_LEN]));
    for j in (0..3).filter(|&j| j != party) {
        let mut piece = vec![0u32; COEFFS];
        if j == 2 {
            for i in 0..S2_LEN {
                piece[S1_LEN + i] = ((t1(pk, i) << 13) + shift) % Q;
            }
        }
        bytes.extend(pack(&piece));
    }
    handing::closed(party, &bytes)
}

/// An import of these bytes, on signed links.
fn false_import(pk: &[u8], seeds: Seeds, shift: u32) -> Result<Vec<Share>, Abort> {
    let (links, mut states) = (Links::signed(seeds), Vec::new());
    for i in 0..3 {
        let (fresh, identity) = (seeds.get("import", i, 0), seeds.get("identity", i, 0));
        states.push(Listed::import(i, &false_bytes(pk, i, shift), &links.keys, &fresh, &identity, 1)?);
    }
    let mut callers = Caller::all(&links, Job::Import, states);
    let mut inputs = vec![Vec::new(); 3];
    for step in 0..4 {
        let (mut next, mut replies) = (Vec::new(), Vec::new());
        for (caller, input) in callers.into_iter().zip(&inputs) {
            let (caller, reply) = caller.round(input)?;
            next.push(caller);
            replies.push(reply);
        }
        inputs = links::relay(Job::Import, step, &replies)?;
        callers = next;
    }
    callers.into_iter().zip(&inputs).map(|(caller, input)| caller.finish(input)).collect()
}

/// E1 signs the message, and E2 answers under the given approval. The stock verifiers check the signature.
fn sign_under(w: &mut World, roles: Roles, message: &[u8], approval: &mut Approval) -> Result<(), Abort> {
    let mut meter = Meter::new(3);
    loop {
        w.batch(&mut meter, roles, 8)?;
        let mut out = w.parties[roles.first].sign(roles, b"", message, 1);
        while out != Err(Abort::Used) {
            let reply = w.parties[roles.second].cosign(approval, &out?)?;
            match w.parties[roles.first].signing(&reply) {
                Ok(Signed::Send(next)) => out = Ok(next),
                Ok(Signed::Signature(sig)) => {
                    meter.signed_stock(&w.pk, b"", message, &sig);
                    return Ok(());
                }
                Err(why) => out = Err(why),
            }
        }
    }
}

#[test]
fn an_approval_of_a_false_import_is_refused_at_the_true_party() {
    let roles = Roles::new(2, 0, 1).unwrap();
    let mut w = World::generate_signed(&mut Meter::new(3), Seeds::Fixed("second/true")).unwrap();
    let shares = false_import(&w.pk, Seeds::Fixed("second/false"), 0).expect("pk alone passes every check");
    let twin = Party::from_share(&shares[roles.second]).unwrap();
    let mut approval = twin.approve(roles, b"", b"message").unwrap();
    assert_eq!(sign_under(&mut w, roles, b"message", &mut approval), Err(Abort::Order));
    assert!(!approval.released());
    let mut own = w.parties[roles.second].approve(roles, b"", b"message").unwrap();
    assert_eq!(sign_under(&mut w, roles, b"message", &mut own), Ok(()), "the twin");
    for other in [roles.first, roles.dealer] {
        assert_eq!(w.parties[other].approve(roles, b"", b"message").err(), Some(Abort::Malformed));
    }
    // Controls: pieces that miss t stop the import, and an approval under another key is refused.
    assert_eq!(false_import(&w.pk, Seeds::Fixed("second/false"), 1).err(), Some(Abort::Key));
    let other = World::generate_signed(&mut Meter::new(3), Seeds::Fixed("second/other")).unwrap();
    let mut foreign = other.parties[roles.second].approve(roles, b"", b"message").unwrap();
    assert_eq!(sign_under(&mut w, roles, b"message", &mut foreign), Err(Abort::Order));
}
