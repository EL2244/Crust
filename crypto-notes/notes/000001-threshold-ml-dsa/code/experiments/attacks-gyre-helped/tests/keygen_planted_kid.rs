//! The name of a key (specification, section 8, step 6). The first key is 2 of 3 in setting B, with five helpers of
//! which two may be corrupt. Helpers 0 and 1, holder 1 and the coordinator are corrupt. Honest holder 0 then joins a
//! second key generation under its lasting key, at 2 of 3 on two helpers of the adversary, which send the first
//! key's rho, t and kid. Under the second shape helpers 0 and 1 alone make up a hand-off to holders 0 and 1, so the
//! adversary knows the honest share of the nonce. The host of holder 0 keeps public data beside its key, as it must,
//! or looks them up by kid, where the later record stands. It files stored strings by kid, role and number, and its
//! signer stays in memory. All steps of honest parties are real.
#[path = "support/keygen.rs"]
mod support;
use attacks_gyre_helped::algebra::from_two;
use attacks_gyre_helped::judge::{key, report};
use attacks_gyre_helped::lock::APPROVED;
use attacks_gyre_helped::world::Keys;
use gyre_helped::field::{add, inverse, mul, sub};
use gyre_helped::hand_off::{Request, SHOWN_LANE, label_of, width};
use gyre_helped::hash::{short, values};
use gyre_helped::key::{E_VALUES, HolderKey, N1, N2, Public};
use gyre_helped::keygen::Committee;
use gyre_helped::pack::{lane, point};
use gyre_helped::public_test::w1_of;
use gyre_helped::sign::{
    Signer, challenge, first_link, formatted, next_link, request_one, request_two, weight_of,
};
use gyre_helped::wire::{Abort, Reader};
use std::collections::HashMap;
use support::*;

/// One attempt of holders 0 and 1 on the approved message. The host gives its signer the public data filed, and the
/// adversary forms its label on the public data named. It gives the share that the reply of round 2 shows.
fn attempt(signer: &mut Signer, filed: &Public, named: &Public, corrupt: &Keys) -> Result<Vec<u32>, Abort> {
    let (rid, shown, nonces) = ([5; 64], vec![0; SHOWN_LANE], vec![signer.nonce(&[1; 32])?, [9; 64]]);
    let request = Request { groups: vec![0], signers: vec![0, 1], nonces, level: 1, senders: vec![0, 1] };
    let (label, zero) = (label_of(named, &rid, &request, &shown), [0; 4]);
    let (mut mac, mut masks) = ([0; 32], Vec::new());
    for a in 0..2 {
        let (pair, from) = (corrupt.helpers[a].holders()[0], (a as u32).to_le_bytes());
        let own = short(b"gyre-helped/mac", &[&pair, &from, &zero, &label]);
        (0..32).for_each(|b| mac[b] ^= own[b]);
        masks.push(values(b"gyre-helped/hand-off", &[&pair, &from, &zero, &label, &zero], width(2)));
    }
    signer.take(filed, &[request.encode(), rid.to_vec(), shown, mac.to_vec()].concat())?;
    let m = formatted(b"", APPROVED).unwrap();
    signer.round1_among(filed, &[0, 1], &m, &request_one(&label, 0, 0, &m))?;
    let reply = signer.round2(filed, &request_two(&label, 0, 0, &[0; E_VALUES]))?;
    let chain = next_link(&first_link(&label, 0, 0, &m), &[0; E_VALUES]);
    let pair = corrupt.holders[0].holders()[0];
    let pad = values(b"gyre-helped/pad", &[&pair, &zero, &1u32.to_le_bytes(), &chain], N1 + N2);
    let psi: Vec<u32> =
        Reader::new(&reply).values(N1 + N2)?.iter().zip(pad).map(|(&x, y)| sub(x, y)).collect();
    let xi = columns_at(lane(0), &[point(0), point(1)], &[&masks[0], &masks[1]]);
    let c_hat = challenge(&named.mu(b"", APPROVED).unwrap(), &w1_of(&[0; N2], &[0; N2])).1;
    let weighted = from_two(&psi[..N1], &c_hat, &xi[..N1], &[0; 256]).unwrap();
    Ok(weighted.iter().map(|&v| mul(v, inverse(weight_of(&[0, 1], 0)))).collect())
}

/// The second run puts its MACs on the first kid, or on the kid that the holder forms.
fn play(planted: bool, look_up: bool) -> [String; 3] {
    let c = Committee::setting_b(3, 2, 5, 2, 1, 1).unwrap();
    let mut parties = start(&c, &first(8)).unwrap();
    drive(&c, &mut parties, &mut same, &mut same).unwrap();
    let own = parties[5].take_public().unwrap();
    let mut keys = keys_of(&mut parties);
    let (p, kid) = (&keys.public, keys.public.kid());
    // The party is holder 0 in both runs, so a store by kid, role and number files its strings by kid here.
    let mut strings = HashMap::from([(kid, keys.holders[0].store(&own, &[1; 32]).unwrap())]);
    let mut filed = HashMap::from([(kid, own)]);
    let second = Committee::setting_b(3, 2, 2, 0, 1, 1).unwrap();
    let run =
        match unfit_run(&second, &[100, 101, 5, 102, 103], (p.rho(), p.t()), &kid, planted.then_some(kid)) {
            Err(e) => format!("refused ({e:?})"),
            Ok(mut holder) => {
                let (held, public) = (holder[0].holder_key().unwrap(), holder[0].take_public().unwrap());
                strings.insert(public.kid(), held.store(&public, &[1; 32]).unwrap());
                let name = if public.kid() == kid { "ends at the first kid" } else { "ends at another kid" };
                if look_up {
                    filed.insert(public.kid(), public);
                }
                name.into()
            }
        };
    let named = Public::new(p.rho(), p.t(), &kid, second.shape()).unwrap();
    let honest = keys.holders.remove(0);
    // The adversary keeps holder 1, and helpers 0 and 1.
    keys.holders.truncate(1);
    keys.helpers.truncate(2);
    let truth = honest.s1().to_vec();
    let loaded = HolderKey::load(&[1; 32], &kid, 0, &strings[&kid]).unwrap().1;
    let kept = if loaded.s1() == truth { "holds the first share" } else { "has lost the first share" };
    let shown = match attempt(&mut Signer::new(honest), &filed[&kid], &named, &keys) {
        Err(e) => format!("refused ({e:?})"),
        Ok(share) => {
            let (l0, l1, corrupt) = (weight_of(&[0, 1], 0), weight_of(&[0, 1], 1), keys.holders[0].s1());
            let s1: Vec<u32> = (0..N1).map(|c| add(mul(l0, share[c]), mul(l1, corrupt[c]))).collect();
            let found = share.iter().zip(&truth).filter(|x| x.0 == x.1).count();
            format!("{found} values of the share, and with holder 1 {}", key(keys.public.pk(), &s1))
        }
    };
    [run, shown, kept.into()]
}

#[test]
fn a_second_run_plants_the_first_kid() {
    let [run, shown, kept] = play(true, true);
    report("second run, MACs on the first kid", &run, "refused (Echo)");
    report("one attempt, public data looked up by kid", &shown, "refused (Rule)");
    report("one attempt, public data kept beside the key", &play(true, false)[1], "refused (Rule)");
    report("the store by kid, role and number", &kept, "holds the first share");
}

#[test]
fn a_second_run_on_the_kid_that_the_holder_forms_plants_nothing() {
    assert_eq!(play(false, true), ["ends at another kid", "refused (Rule)", "holds the first share"]);
}
