//! A second key generation whose helpers are all corrupt, joined by an honest holder of a first key under its lasting
//! KEM key. The helpers show the first key's rho and t. They cannot give the holder the first key's kid, so the first
//! key refuses the public data of the second run. The twin shows that this run ends, under a kid of its own.
#[path = "support/run.rs"]
mod run;
use gyre_helped::ext::kem_key;
use gyre_helped::hand_off::{Request, SHOWN_LANE, label_of};
use gyre_helped::hash::{Digest, bytes_of, digest, short};
use gyre_helped::image::image;
use gyre_helped::key::{HelperKey, HolderKey, Public};
use gyre_helped::keygen::{Committee, Party};
use gyre_helped::links::{Linking, route_first, route_second};
use gyre_helped::sign::Signer;
use gyre_helped::wire::{Abort, Writer};
use harness::Meter;
use harness::seed::Seeds;

/// The second run: two helpers of the adversary, and the honest party as the one holder. The helpers send the given
/// 64 bytes after rho and t, under MACs that name the first key's kid, or else the kid that the holder forms.
fn second(own: &[u8; 64], first: &Public, sent: &Digest, planted: bool) -> Result<Public, Abort> {
    let c = Committee::setting_b(1, 1, 2, 0, 1, 1).unwrap();
    let (corrupt, task) = ([[1u8; 64], [2u8; 64]], [77u8; 32]);
    let keys = vec![kem_key(&corrupt[0]), kem_key(&corrupt[1]), kem_key(own)];
    let mut shape: Vec<u8> = c.shape().iter().flat_map(|x| (*x as u32).to_le_bytes()).collect();
    shape.push(0);
    let listed = digest(b"gyre-helped/parties", &[&keys.concat()]);
    let name = digest(b"gyre-helped/keygen", &[&task, &shape, &listed]);
    let mut holder = Party::new(&c, 2, &task, keys.clone(), own, &[9; 32]).unwrap();
    let linking = |a: usize| Linking::new(a, &name, keys.clone(), &corrupt[a], &[3; 32], &[4; 32]).unwrap();
    let mut l = [linking(0), linking(1)];
    let one = vec![l[0].first()?, l[1].first()?, holder.round(&task)?[1..].to_vec()];
    let to = route_first(&one, 0)?;
    let two = vec![l[0].second(&to[0])?, l[1].second(&to[1])?, holder.round(&to[2])?[1..].to_vec()];
    let to = route_second(&two, 0)?;
    let links = [l[0].third(&to[0])?, l[1].third(&to[1])?];
    holder.round(&to[2])?;
    let kid =
        if planted { first.kid() } else { digest(b"gyre-helped/kid", &[&name, sent, &shape, first.pk()]) };
    let points = vec![0u32; c.handed()];
    let body = [image(first), first.rho().to_vec(), bytes_of(first.t()), bytes_of(&points)].concat();
    let mut w = Writer::new();
    w.bytes(first.rho());
    w.values(first.t());
    w.bytes(sent);
    for a in 0..2 {
        let numbers = [a as u32, 2, 3].map(u32::to_le_bytes);
        let parts: [&[u8]; 7] =
            [&links[a].lasting[2], &name, &numbers[0], &numbers[1], &numbers[2], &kid, &body];
        w.values(&points);
        w.values(&[]);
        w.bytes(&short(b"gyre-helped/seal", &parts));
    }
    holder.round(&w.finish())?;
    Ok(holder.take_public().unwrap())
}

/// A hand-off to holder 0 alone that two helpers of the first key make up, under the given public data.
fn take(signer: &mut Signer, public: &Public, senders: &[HelperKey; 2]) -> Result<usize, Abort> {
    let (rid, shown, nonces) = ([5u8; 64], vec![0u8; SHOWN_LANE], vec![signer.nonce(&[1; 32]).unwrap()]);
    let request = Request { groups: vec![0], signers: vec![0], nonces, level: 1, senders: vec![0, 1] };
    let label = label_of(public, &rid, &request, &shown);
    let mut macs = [0u8; 32];
    for a in 0..2 {
        let parts: [&[u8]; 4] = [&senders[a].holders()[0], &(a as u32).to_le_bytes(), &[0; 4], &label];
        let mac = short(b"gyre-helped/mac", &parts);
        (0..32).for_each(|b| macs[b] ^= mac[b]);
    }
    signer.take(public, &[request.encode(), rid.to_vec(), shown, macs.to_vec()].concat())
}

#[test]
fn a_second_committee_cannot_plant_the_kid_of_the_first() {
    // 2 of 3 holders and 5 helpers, of which 0 and 1 are corrupt. Holder 0 is party 5.
    let seeds = Seeds::Fixed("second committee");
    let c = Committee::setting_b(3, 2, 5, 2, 1, 1).unwrap();
    let mut parties = run::keygen(&mut Meter::new(8), &c, seeds).unwrap();
    let first = parties[5].take_public().unwrap();
    let senders = [parties[0].helper_key().unwrap(), parties[1].helper_key().unwrap()];
    let held = parties[5].holder_key().unwrap();
    let (s1, sigma, k) = (held.s1().to_vec(), held.sigma().to_vec(), held.k().to_vec());
    let key = (s1, sigma, k, held.holders().to_vec(), held.helpers().to_vec());
    let mut signer = Signer::new(held);
    let own: [u8; 64] = seeds.get("kem", 5, 0);
    assert_eq!(second(&own, &first, &first.kid(), true).err(), Some(Abort::Echo));
    let other = second(&own, &first, &first.kid(), false).unwrap();
    assert!(other.pk() == first.pk() && other.kid() != first.kid());
    assert!(take(&mut signer, &other, &senders).is_err());
    // Public data of that shape under the first kid, which no run gives, is refused too. The control is a key that is
    // built again under it, which takes the hand-off.
    let shape = Committee::setting_b(1, 1, 2, 0, 1, 1).unwrap().shape();
    let forged = Public::new(first.rho(), first.t(), &first.kid(), shape).unwrap();
    assert_eq!(take(&mut signer, &forged, &senders), Err(Abort::Rule));
    let (s1, sigma, k) = (key.0, key.1[..1].to_vec(), key.2);
    let again = HolderKey::from_parts(&forged, 0, s1, sigma, k, key.3[..1].to_vec(), key.4[..2].to_vec());
    assert_eq!(take(&mut Signer::new(again.unwrap()), &forged, &senders), Ok(1));
}
