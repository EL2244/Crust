//! A dealer that signs whatever it likes.
use super::{Committee, terms};
use mldsa::Set;
use range_keys::coordinator::Opened;
use range_keys::deal::{self, DEAL, Lots};
use range_keys::keygen::{Joined, card_of_join_len, hello};
use range_keys::shape::{CT_LEN, DEGREE_TESTS, EK_LEN, SEED};
use range_keys::{Digest, Identity, Shape, label};

/// The lives of the first session, when all parties are listed.
pub fn lives(c: &Committee) -> Vec<u8> {
    let life = |i: usize| {
        hello(&c.group, i + 1, &c.seeds.get("hello", i, 0), &c.seeds.get("lasting", i, 0)).unwrap().1
    };
    (0..c.group.n()).flat_map(life).collect()
}

/// The name of a session on these lives.
pub fn sid(c: &Committee, shape: Shape, lives: &[u8]) -> Digest {
    label::session(&c.group.name(), &c.group.rule(), &shape.encode(), lives, &terms().encode())
}

/// The one-time key of party i in the first session.
pub fn once(c: &Committee, i: usize) -> Identity {
    let (seed, lasting) = (c.seeds.get("hello", i - 1, 0), c.seeds.get("lasting", i - 1, 0));
    Identity::from_seed(
        Set::MlDsa87,
        &label::once_seed(&seed, &lasting, &c.group.list().hash, i as u8).try_into().unwrap(),
    )
    .unwrap()
}

/// Rounds 1 and 2 of party i + 1 in the first session, run again on the same seeds.
pub fn join(c: &Committee, shape: Shape, i: usize) -> (Joined, Vec<u8>) {
    let (g, s, lasting) = (&c.group, c.seeds, c.seeds.get("lasting", i, 0));
    let greeted = hello(g, i + 1, &s.get("hello", i, 0), &lasting).unwrap().0;
    let (seed, rnd) = (s.get("join", i, 0), s.get("rnd", i, 0));
    greeted.join(g, &c.identities[i], shape, &terms(), &lives(c), &seed, &lasting, &rnd).unwrap()
}

/// The requests of round 3 in the first session, if the party at this place stays away.
pub fn invites(c: &Committee, shape: Shape, away: Option<usize>) -> Vec<Vec<u8>> {
    let reply = |i| if Some(i) == away { Vec::new() } else { join(c, shape, i).1 };
    let joins: Vec<_> = (0..c.group.n()).map(reply).collect();
    Opened::new(&c.group, shape, &terms(), &lives(c), &joins).unwrap().1
}

/// The reply of round 3 for dealer i in the first session.
pub fn deal(
    c: &Committee,
    shape: Shape,
    i: usize,
    request: &[u8],
    salt: u8,
    spoil: impl Fn(&mut Lots),
    victim: usize,
) -> Vec<u8> {
    deal_as(c, shape, sid(c, shape, &lives(c)), &once(c, i), i, request, salt, spoil, victim)
}

/// The reply of round 3 for dealer i, when all parties joined. spoil changes the lots before they are shared, and
/// the item of the victim is changed before the header is closed.
pub fn deal_as(
    c: &Committee,
    shape: Shape,
    sid: Digest,
    once: &Identity,
    i: usize,
    request: &[u8],
    salt: u8,
    spoil: impl Fn(&mut Lots),
    victim: usize,
) -> Vec<u8> {
    deal_with(c, shape, sid, once, i, request, salt, spoil, victim, |x| *x.last_mut().unwrap() ^= 1)
}

/// The same, with another change of the victim's parcel.
pub fn deal_with(
    c: &Committee,
    shape: Shape,
    sid: Digest,
    once: &Identity,
    i: usize,
    request: &[u8],
    salt: u8,
    spoil: impl Fn(&mut Lots),
    victim: usize,
    change: impl Fn(&mut [u8]),
) -> Vec<u8> {
    let g = &c.group;
    let head = g.n();
    let (_, fresh) =
        label::dealer(&[salt; 64], &[0; 32], &sid, 0, &[], g.n(), SEED * shape.lots(g) + DEGREE_TESTS);
    let mut lots = deal::form_lots(g, &shape, &sid, i as u8, &fresh);
    spoil(&mut lots);
    let others: Vec<usize> = (1..=g.n()).filter(|&l| l != i).collect();
    let key = |l: usize| {
        let at = head + card_of_join_len(g) * others.iter().position(|&o| o == l).unwrap() + 64 * g.n();
        &request[at..at + EK_LEN]
    };
    let seal = |l: usize| kem::encapsulate(kem::Set::MlKem1024, key(l), &[salt; 32]).unwrap();
    let count = lots.values.len();
    let mut base = vec![lots.values];
    base.extend(
        g.base(i)[1..].iter().map(|&l| label::stream(&sid, i as u8, l as u8, &seal(l as usize).1, count)),
    );
    let mut header = [label::digests(&lots.digests), label::bodies(&lots.bodies)].concat();
    let mut parcels = Vec::new();
    for l in 1..=g.n() {
        if l == i {
            header.extend([0; 64]);
            continue;
        }
        let (ciphertext, secret) = seal(l);
        let mut parcel = deal::parcel(g, &sid, i, &base, l, &ciphertext, &secret);
        if l == victim {
            change(&mut parcel);
        }
        header.extend(label::leaf(&label::key(key(l)), &parcel));
        parcels.extend(parcel);
    }
    deal::close_header(g, &shape, &sid, i as u8, &base, &mut header);
    let signature = once.sign(&DEAL, &label::header(&sid, i as u8, &header), &[0; 32]).unwrap();
    [&header, once.public_key(), &signature, &lots.digests, &lots.bodies, &parcels].concat()
}

/// Changes the first value of an item, and so all of its scores.
pub fn first_value(parcel: &mut [u8]) {
    parcel[CT_LEN] ^= 1;
}

/// Sets the last bit of an item, which is a fill bit if the number of lots is odd.
pub fn fill_bit(parcel: &mut [u8]) {
    *parcel.last_mut().unwrap() |= 0x80;
}
