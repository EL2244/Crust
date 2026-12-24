//! Recovery data, acknowledgements and repair serve the description that a caller trusts, and the key that it names.
#[allow(dead_code)]
mod common;

use harness::Meter;
use harness::seed::Seeds;
use rime::{Abort, Row, Signer, Suite};

/// A key, with its description, recovery data and parties.
struct Key {
    description: Vec<u8>,
    data: Vec<u8>,
    parties: Vec<common::Party>,
}

impl Key {
    fn new(suite: Suite, t: usize, n: usize, label: &'static str) -> Key {
        let (data, parties) =
            common::keygen(&mut Meter::new(n), suite, false, t, n, Seeds::Fixed(label)).unwrap();
        Key { description: parties[0].description.clone(), data, parties }
    }
    fn signer(&self, j: usize) -> &Signer {
        self.parties[j - 1].signer.as_ref().unwrap()
    }
    fn acks(&self) -> Vec<Vec<u8>> {
        (1..=self.parties.len()).map(|j| self.signer(j).acknowledge(&[j as u8; 32]).unwrap()).collect()
    }
    fn confirmed(&self) -> Vec<u8> {
        rime::confirm(&self.description, &self.data, &self.acks()).unwrap()
    }
    fn parcels(&self, helpers: &[usize], ek: &[u8]) -> Vec<Vec<u8>> {
        helpers
            .iter()
            .map(|&j| self.signer(j).repair_parcel(self.signer(j).group().gid(), 2, ek).unwrap())
            .collect()
    }
}

#[test]
fn data_of_another_description_are_refused() {
    let (ours, theirs) = (Key::new(Suite::Masked65, 2, 2, "ours"), Key::new(Suite::Masked65, 2, 2, "theirs"));
    let seed = ours.parties[0].seed;
    assert!(rime::group(&ours.description, &ours.data).is_ok());
    assert!(rime::group(&theirs.description, &theirs.data).is_ok());
    assert!(Signer::recover(&seed, &ours.description, &ours.data).is_ok());
    assert_eq!(rime::group(&ours.description, &theirs.data).err(), Some(Abort::Refused));
    // The same keys under another name are another group.
    let mut renamed = ours.description.clone();
    renamed[5] ^= 1;
    assert_eq!(rime::group(&renamed, &ours.data).err(), Some(Abort::Refused));
    assert_eq!(Signer::recover(&seed, &renamed, &ours.data).err(), Some(Abort::Refused));
    let short = &ours.description[..ours.description.len() - 1];
    assert_eq!(rime::group(short, &ours.data).err(), Some(Abort::Refused));
    assert_eq!(rime::group(&ours.description, &ours.data[..100]).err(), Some(Abort::Refused));
}

#[test]
fn confirmed_data_need_each_acknowledgement() {
    let (k, other) = (Key::new(Suite::Masked65, 2, 3, "acks"), Key::new(Suite::Masked65, 2, 3, "other"));
    let (d, acks, confirmed) = (&k.description, k.acks(), k.confirmed());
    assert_eq!(rime::check_confirmed(d, &confirmed).unwrap().gid(), k.signer(1).group().gid());
    let confirm = |change: &dyn Fn(&mut Vec<Vec<u8>>)| {
        let mut acks = acks.clone();
        change(&mut acks);
        rime::confirm(d, &k.data, &acks).err()
    };
    assert_eq!(confirm(&|_| ()), None);
    assert_eq!(confirm(&|a| a[1][100] ^= 1), Some(Abort::Nobody));
    assert_eq!(confirm(&|a| a.swap(1, 2)), Some(Abort::Nobody));
    assert_eq!(confirm(&|a| a[2] = other.acks().remove(2)), Some(Abort::Nobody));
    assert_eq!(confirm(&|a| drop(a.pop())), Some(Abort::Refused));
    // A byte moved from one acknowledgement to the next leaves the joined list as it was.
    assert_eq!(
        confirm(&|a| (a[0], a[1]) = ([&a[0][..], &a[1][..1]].concat(), a[1][1..].to_vec())),
        Some(Abort::Nobody)
    );
    // A certification, which the same key signed, is no acknowledgement.
    assert_eq!(confirm(&|a| a[2] = k.data[k.data.len() - 4627..].to_vec()), Some(Abort::Nobody));
    assert_eq!(rime::confirm(&other.description, &k.data, &acks).err(), Some(Abort::Refused));

    let check = |change: &dyn Fn(&mut Vec<u8>)| {
        let mut confirmed = confirmed.clone();
        change(&mut confirmed);
        rime::check_confirmed(d, &confirmed).err()
    };
    assert_eq!(check(&|c| c[0] ^= 1), Some(Abort::Malformed));
    assert_eq!(check(&|c| c.push(0)), Some(Abort::Malformed));
    assert_eq!(check(&|c| c.truncate(c.len() - 4627)), Some(Abort::Malformed));
    assert_eq!(check(&|c| *c.iter_mut().nth_back(5000).unwrap() ^= 1), Some(Abort::Nobody));
    assert_eq!(rime::check_confirmed(&other.description, &confirmed).err(), Some(Abort::Refused));
    assert_eq!(rime::check_confirmed(d, &k.data).err(), Some(Abort::Malformed));
}

#[test]
fn a_new_device_of_a_party_signs_after_repair() {
    for suite in [Suite::Seeded65, Suite::Estimates65] {
        let mut k = Key::new(suite, 3, 5, "repair");
        // Party 2 lost its device. Its new device draws a seed of its own.
        let (fresh, d) = ([7; 32], k.description.clone());
        let (gid, ek) = rime::repair_key(&fresh, &d, &k.confirmed(), 2).unwrap();
        let parcels = k.parcels(&[1, 3, 5], &ek);
        // Two helpers do not hold every piece that party 2 holds; three do.
        assert_eq!(
            Signer::take_parcels(&fresh, &d, &k.data, &gid, 2, &parcels[..2]).err(),
            Some(Abort::Refused)
        );
        let boxed = Signer::take_parcels(&fresh, &d, &k.data, &gid, 2, &parcels).unwrap();
        k.parties[1].signer = Some(Signer::recover_repaired(&fresh, &d, &k.data, 2, &boxed).unwrap());
        common::sign(&mut Meter::new(5), &k.data, &mut k.parties, &[1, 3, 4], 1, Seeds::Fixed("repair"))
            .unwrap();
        // The new device holds no identity key of the description.
        assert_eq!(rime::confirm(&d, &k.data, &k.acks()).err(), Some(Abort::Nobody));
    }
}

#[test]
fn a_repair_serves_the_trusted_group_and_its_key() {
    let (k, other) = (Key::new(Suite::Seeded65, 2, 3, "device"), Key::new(Suite::Seeded65, 2, 3, "stranger"));
    let (fresh, d) = ([7; 32], &k.description);
    assert_eq!(rime::repair_key(&fresh, d, &other.confirmed(), 2).err(), Some(Abort::Refused));
    assert_eq!(rime::repair_key(&fresh, d, &k.data, 2).err(), Some(Abort::Malformed));
    assert_eq!(rime::repair_key(&fresh, d, &k.confirmed(), 4).err(), Some(Abort::Refused));
    let (gid, ek) = rime::repair_key(&fresh, d, &k.confirmed(), 2).unwrap();
    assert!(k.signer(1).repair_parcel(&gid, 2, &ek).is_ok());
    assert_eq!(other.signer(1).repair_parcel(&gid, 2, &ek).err(), Some(Abort::Refused));
    assert_eq!(k.signer(2).repair_parcel(&gid, 2, &ek).err(), Some(Abort::Refused));
    // At p = 0 or p above N a helper would send its whole share.
    for p in [0, 4] {
        assert_eq!(k.signer(1).repair_parcel(&gid, p, &ek).err(), Some(Abort::Refused));
    }
    for bad in [&ek[1..], &[0xff; 1568]] {
        assert_eq!(k.signer(1).repair_parcel(&gid, 2, bad).err(), Some(Abort::Refused));
    }
    let take = |data: &[u8], gid: &[u8; 64], helpers: &[usize]| {
        Signer::take_parcels(&fresh, d, data, gid, 2, &k.parcels(helpers, &ek))
    };
    let boxed = take(&k.data, &gid, &[1, 3, 3]).unwrap();
    assert_eq!(take(&k.data, &gid, &[1, 3, 3, 3]).err(), Some(Abort::Refused));
    assert_eq!(take(&k.data, &[0; 64], &[1, 3]).err(), Some(Abort::Refused));
    assert_eq!(take(&other.data, &gid, &[1, 3]).err(), Some(Abort::Refused));
    assert!(Signer::recover_repaired(&fresh, d, &k.data, 2, &boxed).is_ok());
    for p in [0, k.parties.len() as u16 + 1] {
        assert_eq!(Signer::take_parcels(&fresh, d, &k.data, &gid, p, &[]).err(), Some(Abort::Refused));
        assert_eq!(Signer::recover_repaired(&fresh, d, &k.data, p, &boxed).err(), Some(Abort::Refused));
    }
    assert_eq!(Signer::recover_repaired(&fresh, d, &other.data, 2, &boxed).err(), Some(Abort::Refused));
    assert_eq!(Signer::recover_repaired(&fresh, d, &k.data, 2, &boxed[1..]).err(), Some(Abort::Malformed));
    // A parcel that is cut short, or that names no helper, is passed over.
    for (from, len) in [(1, 100), (1, 1570), (0, 1634), (2, 1634), (4, 1634)] {
        let mut parcels = k.parcels(&[1, 1, 3], &ek);
        parcels[0].resize(len, 0);
        parcels[0][0] = from;
        assert!(Signer::take_parcels(&fresh, d, &k.data, &gid, 2, &parcels).is_ok());
        assert_eq!(
            Signer::take_parcels(&fresh, d, &k.data, &gid, 2, &[&parcels[..1], &parcels[2..]].concat()).err(),
            Some(Abort::Refused)
        );
    }
}

#[test]
fn a_parcel_with_a_wrong_seed_does_not_count() {
    let k = Key::new(Suite::Estimates65, 3, 5, "repair-wrong");
    let (fresh, d) = ([7; 32], &k.description);
    let (gid, ek) = rime::repair_key(&fresh, d, &k.confirmed(), 2).unwrap();
    let mut parcels = k.parcels(&[1, 3, 5], &ek);
    assert!(Signer::take_parcels(&fresh, d, &k.data, &gid, 2, &parcels).is_ok());
    // Every seed in party 3's parcel is changed, and parties 1 and 5 alone do not hold the piece of {1, 5}.
    for at in (2 + 1568..parcels[1].len()).step_by(32) {
        parcels[1][at] ^= 1;
    }
    assert_eq!(Signer::take_parcels(&fresh, d, &k.data, &gid, 2, &parcels).err(), Some(Abort::Refused));
}

#[test]
fn a_key_from_the_masked_form_is_not_repaired() {
    let k = Key::new(Suite::Gaussian65, 2, 3, "no-repair");
    assert_eq!(rime::repair_key(&[7; 32], &k.description, &k.confirmed(), 2).err(), Some(Abort::Refused));
}

#[test]
fn stock_rows_above_five_parties_serve_accept_bits_first_alone() {
    for (suite, t, n) in [(Suite::Flags65, 2, 6), (Suite::Flags87, 3, 7), (Suite::Seeded87, 2, 8)] {
        common::run(&mut Meter::new(n), suite, t, n, 1, Seeds::Fixed("above five")).unwrap();
    }
    assert!(Row::find(Suite::Masked65, 2, 5).is_some() && Row::find(Suite::Masked65, 2, 6).is_none());
    assert!(Row::find(Suite::Masked87, 2, 5).is_some() && Row::find(Suite::Masked87, 2, 6).is_none());
    assert!(Row::find(Suite::Flags65, 6, 6).is_some() && Row::find(Suite::Seeded65, 6, 6).is_none());
}
