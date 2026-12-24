//! One signature of each form, the orders for two signers, disputes and the calls for sibling crates, for the check
//! that no branch or address depends on a secret (ct.sh).
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use gauss::Shape;
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To, stock};
use rime::{Abort, ClearCoordinator, ClearGroup, ClearRecord, ClearSigner, Digest, Group, Judged, Key};
use rime::{OpenCoordinator, OpenSigner};
use rime::{Options, Signer, Suite, parts};

fn main() {
    let seeds = Seeds::Fixed("ct");
    let sizes = [
        (Suite::Masked65, 2, 3),
        (Suite::Flags87, 2, 3),
        (Suite::Gaussian65, 2, 2),
        (Suite::Estimates65, 3, 5),
        (Suite::Open65, 2, 3),
        (Suite::Stamped87, 2, 2),
        (Suite::Plain87, 2, 2),
    ];
    for (suite, t, n) in sizes {
        common::run(&mut Meter::new(n), suite, t, n, 1, seeds).unwrap();
    }
    // The clear form in both modes, and a dispute.
    let (data, parties) = common::keygen(&mut Meter::new(3), Suite::Clear65, false, 2, 3, seeds).unwrap();
    for (mode, complain) in [(0, false), (1, false), (1, true)] {
        let end = common::sign_clear(&mut Meter::new(3), &data, &parties, &[0, 1], mode, complain, 1, seeds);
        assert_eq!(end.is_err(), complain);
    }
    // A dispute that opens a pair key, and two signers in one round trip.
    accusal(&data, &parties, seeds);
    clear_pair(&data, &parties, 0, 0, seeds);
    let (data, parties) = common::keygen(&mut Meter::new(2), Suite::Clear87, false, 2, 2, seeds).unwrap();
    clear_pair(&data, &parties, 1, 1, seeds);
    // A bound session of two signers in one round trip.
    let (data, parties) = common::keygen(&mut Meter::new(2), Suite::Masked65, true, 2, 2, seeds).unwrap();
    common::sign_pair(&mut Meter::new(2), &data, &parties, [0, 1], 1, seeds).unwrap();
    // The same order with accept bits first, and in the open form.
    let (data, parties) = common::keygen(&mut Meter::new(2), Suite::Flags65, false, 2, 2, seeds).unwrap();
    common::sign_pair(&mut Meter::new(2), &data, &parties, [0, 1], 1, seeds).unwrap();
    let (data, parties) = common::keygen(&mut Meter::new(2), Suite::Open65, false, 2, 2, seeds).unwrap();
    open_pair(&data, &parties, seeds);
    // All three options at once: few attempts, the local signer first, and bound sessions.
    let options = Options { bound: true, wanted: true, attempts: 12 };
    let (data, parties) =
        common::keygen_with(&mut Meter::new(3), Suite::Masked65, options, 3, 3, seeds).unwrap();
    common::first::sign(&mut Meter::new(3), &data, &parties, &[0, 1, 2], 1, seeds).unwrap();
    // Shaped nonces, with accept bits first and with masked responses.
    common::run_made(&mut Meter::new(3), Suite::ShapedFlags65, true, 2, 3, 1, seeds).unwrap();
    common::run_made(&mut Meter::new(2), Suite::Shaped87, true, 2, 2, 1, seeds).unwrap();
    for (suite, pair) in [(Suite::Shaped65, [0, 1]), (Suite::ShapedFlags87, [1, 0])] {
        let (data, parties) = common::keygen(&mut Meter::new(2), suite, true, 2, 2, seeds).unwrap();
        common::shaped::sign_pair(&mut Meter::new(2), &data, &parties, pair, b"m", seeds).unwrap();
    }
    // The repair of party 2 on a new seed.
    let (data, parties) = common::keygen(&mut Meter::new(3), Suite::Seeded65, false, 2, 3, seeds).unwrap();
    let (d, seed) = (&parties[1].description, seeds.get("new device", 1, 0));
    let signer = |j: usize| parties[j].signer.as_ref().unwrap();
    let acks = [0, 1, 2].map(|j| signer(j).acknowledge(&seeds.get("ack", j, 0)).unwrap());
    let (gid, ek) = rime::repair_key(&seed, d, &rime::confirm(d, &data, &acks).unwrap(), 2).unwrap();
    let parcels = [0, 2].map(|j| signer(j).repair_parcel(&gid, 2, &ek).unwrap());
    parcels.iter().for_each(|x| ct::open_slice(x));
    let boxed = Signer::take_parcels(&seed, d, &data, &gid, 2, &parcels).unwrap();
    Signer::recover_repaired(&seed, d, &data, 2, &boxed).unwrap();
    alone(seeds);
}

/// A value that the signer beside the coordinator hands over. It passes no wire, and is public all the same.
fn handed(value: Vec<u8>) -> Vec<u8> {
    ct::open_slice(&value);
    value
}

/// The values of the signer beside the coordinator and of the other, in the order of the parties.
fn ordered<T>(own: usize, mine: T, theirs: T) -> [T; 2] {
    if own == 0 { [mine, theirs] } else { [theirs, mine] }
}

/// The hash of the crate on a head and a list of parts, for a party that lies.
fn framed<const N: usize>(head: &str, list: &[&[u8]]) -> [u8; N] {
    let (mut input, mut out) = (head.as_bytes().to_vec(), [0; N]);
    input.resize(64, 0);
    for x in list {
        input.extend((x.len() as u64).to_le_bytes());
        input.extend(*x);
    }
    parts::shake256(&input, &mut out);
    out
}

/// A false claim of party i on a cell of its pair key with l, under its signature.
fn false_claim(gid: &Digest, seed: &Key, i: u16, l: u16, cell: &[u8], seeds: Seeds) -> Vec<u8> {
    let (key, claim): (Key, Digest) = (framed("rime/keygen/identity", &[seed]), [7; 64]);
    let said: Digest = framed("rime/keygen/attest", &[gid, &i.to_le_bytes(), &l.to_le_bytes(), cell, &claim]);
    let signature = parts::sign(&key, b"rime/keygen/attest", &said, &seeds.get("lie", 0, 0)).unwrap();
    [&claim[..], &signature].concat()
}

/// The audited attempts of a Reveal request to one of two signers at ML-DSA-65, whose last tail bytes follow the sum.
fn audited(request: &[u8], tail: usize) -> Vec<u16> {
    let count = (request.len() - 224 - tail) / 1920 + 4;
    let (mut live, mut out): (Vec<u16>, _) = ((0..count as u16).collect(), Vec::new());
    for word in request[64..80].chunks(4) {
        out.push(live.remove(u32::from_le_bytes(word.try_into().unwrap()) as usize % live.len()));
    }
    out.sort();
    out
}

/// Party 2 complains about the tag of party 1 and signs a false claim on it. Party 1 opens the pair key.
fn accusal(data: &[u8], parties: &[common::Party], seeds: Seeds) {
    let g = rime::group(&parties[0].description, data).unwrap();
    let (gid, seed, mut meter) = (*g.gid(), parties[1].seed, Meter::new(3));
    let mu = parts::message_hash(&parts::key_hash(g.public_key()), b"", b"message 0").unwrap();
    let (mut handles, mut ssid) = (Vec::new(), [0; 64]);
    meter.tamper(move |hop, m| {
        match (hop.phase, hop.step, hop.from_party) {
            (Phase::Offline, 0, false) if m.len() > 33 => handles = m[98..226].to_vec(),
            (Phase::Online, 0, false) => {
                let packed: Vec<u8> = audited(&m, 10).iter().flat_map(|x| x.to_le_bytes()).collect();
                let (aud, cms, sum) = (&m[64..96], &m[96..224], &m[224..m.len() - 10]);
                ssid = framed(
                    "rime/clear-65/session",
                    &[&gid, &mu, &[3, 0], &handles, &[0], &packed, aud, cms, sum],
                );
            }
            (Phase::Online, 2, true) if hop.party == 1 => {
                let lie = false_claim(&gid, &seed, 2, 1, &[&[4, 1, 0, 0, 0], &ssid[..]].concat(), seeds);
                return Some([&m[..64], &lie].concat());
            }
            _ => (),
        }
        Some(m)
    });
    let end = common::sign_clear(&mut meter, data, parties, &[0, 1], 0, true, 1, seeds);
    assert_eq!(end.err().unwrap(), "Verdict { convicted: 2, suspects: 0 }");
    assert_eq!(meter.of(Phase::Online).rounds, 4);
}

/// One session of the clear form in one round trip, with the coordinator beside party own + 1 of the parties 1 and 2.
/// In mode 0 the other party then attests to a pair seed and opens the pair key on a false claim, and in mode 1 both
/// respond.
fn clear_pair(data: &[u8], parties: &[common::Party], own: usize, mode: u8, seeds: Seeds) {
    let (c, far, mut meter) =
        (ClearGroup::new(&parties[0].description, data).unwrap(), 1 - own, Meter::new(2));
    let x = [0, 1].map(|i| ClearSigner::recover(&parties[i].seed, &parties[i].description, data).unwrap());
    meter.begin(Phase::Offline);
    let mut s = ClearCoordinator::new(&c, &common::order(parties.len(), &[])).unwrap();
    let q = s.offer(&c, mode, &[[1; 32], [2; 32]]).unwrap();
    let offers = meter.round_by_value(&[0, 1], vec![(); 2], To::Each(&q), |i, (), b| {
        x[i].offer(b, &seeds.get("pair handle", i, 0))
    });
    let (offers, replies): (Vec<_>, Vec<_>) = all(offers).unwrap().into_iter().unzip();
    let handles = [&replies[0][64..], &replies[1][64..]];
    let salts = [0, 1].map(|i| ct::open(seeds.get("pair salt", i, 0)));
    let q = s.begin(&c, &replies, &salts, mode).unwrap();
    let moves = meter.round_by_value(&[0, 1], offers, To::Each(&q), |i, o, b| {
        x[i].commit(o, b, &seeds.get("pair handle", i, 1)).map(|v| (v.0, v.2))
    });
    let (mut states, values): (Vec<_>, Vec<_>) = all(moves).unwrap().into_iter().unzip();
    s.committed(&c, &values).unwrap();
    meter.begin(Phase::Online);
    let reveals = s.reveal(&c, b"", b"m", &ct::open(seeds.get("pair audits", 0, 0))).unwrap();
    let asked = x[own].read_reveal(states.remove(own), &reveals[own]).unwrap();
    let (local, early) = x[own].reveal(asked, x[own].group().gid(), 3, b"", b"m").unwrap();
    let early = handed(early);
    let request = s.request_pair(&c, x[own].party(), &early).unwrap();
    let moves = meter.round_by_value(&[far], states, To::All(&request), |i, state, b| {
        let (record, reply) =
            x[i].reveal_and_sign(x[i].read_pair(state, b)?, x[i].group().gid(), 3, b"", b"m")?;
        reply.map(|reply| (record, reply))
    });
    let (record, reply) = all(moves).unwrap().remove(0);
    let Ok(Judged::Passed(q)) = s.revealed(&c, &ordered(own, vec![], reply)) else { panic!("Reveal passes") };
    let (kept, mine) = x[own].sign(local, &q[own]);
    let values = ordered(own, handed(mine.unwrap()), vec![]);
    let Ok(Judged::Passed(mut signature)) = s.signed(&c, &values) else { panic!("Sign passes") };
    if mode == 0 {
        let rl: Digest =
            framed("rime/clear-65/residue-label", &[c.group().gid(), &[3, 0], &handles.concat()]);
        let cell = [&[11][..], &u32::from(audited(&reveals[far], 2)[0]).to_le_bytes(), &rl].concat();
        let lie =
            false_claim(c.group().gid(), &parties[own].seed, x[own].party(), x[far].party(), &cell, seeds);
        open_key(&mut meter, &x[far], record, handles[far], x[own].party(), &lie, seeds);
    } else {
        let records = ordered(own, kept, record).into();
        let moves = meter.round_by_value(&[0, 1], records, To::Each(&s.want().unwrap()), |i, record, b| {
            x[i].respond(record, b).1.map(|value| ((), value))
        });
        let values: Vec<_> = all(moves).unwrap().into_iter().map(|v| v.1).collect();
        signature = s.responded(&c, &values).unwrap();
    }
    stock::assert_verifies(c.group().public_key(), b"", b"m", &signature.unwrap());
}

/// Attest on the first audited pair seed with l, and Accuse on the false claim of l.
fn open_key(meter: &mut Meter, x: &ClearSigner, r: ClearRecord, hd: &[u8], l: u16, lie: &[u8], seeds: Seeds) {
    let (me, ask) = ([usize::from(x.party()) - 1], [hd, &l.to_le_bytes(), &[0]].concat());
    let said = meter
        .round_by_value(&me, vec![r], To::All(&ask), |i, r, b| x.attest(r, b, &seeds.get("attest", i, 1)));
    let (kept, ask) = (all(said).unwrap().remove(0).0, [hd, lie].concat());
    let key = meter.round_by_value(&me, vec![kept], To::All(&ask), |_, k, b| x.accuse(k, b).map(|v| ((), v)));
    assert_eq!(all(key).unwrap()[0].1.len(), 64 + 32);
}

/// One session of the open form in one round trip, with the coordinator beside party 1.
fn open_pair(data: &[u8], parties: &[common::Party], seeds: Seeds) {
    let (g, mut meter): (Group, _) = (rime::group(&parties[0].description, data).unwrap(), Meter::new(2));
    let x = [0, 1].map(|i| OpenSigner::recover(&parties[i].seed, &parties[i].description, data).unwrap());
    meter.begin(Phase::Offline);
    let mut s = OpenCoordinator::new(&g, &common::order(parties.len(), &[])).unwrap();
    let q = s.offer(&g, &[[1; 32], [2; 32]]).unwrap();
    let offers = meter.round_by_value(&[0, 1], vec![(); 2], To::Each(&q), |i, (), b| {
        x[i].offer(b, &seeds.get("pair handle", i, 0))
    });
    let (offers, replies): (Vec<_>, Vec<_>) = all(offers).unwrap().into_iter().unzip();
    let salts = [0, 1].map(|i| ct::open(seeds.get("pair salt", i, 0)));
    let q = s.begin(&g, &replies, &salts).unwrap();
    let moves = meter.round_by_value(&[0, 1], offers, To::Each(&q), |i, o, b| {
        x[i].commit(o, b, &seeds.get("pair handle", i, 1)).map(|v| (v.0, v.2))
    });
    let (mut states, values): (Vec<_>, Vec<_>) = all(moves).unwrap().into_iter().unzip();
    s.committed(&g, &values).unwrap();
    meter.begin(Phase::Online);
    let q = s.reveal(&g, b"", b"m", &ct::open(seeds.get("pair audits", 0, 0))).unwrap();
    let asked = x[0].read_reveal(states.remove(0), &q[0]).unwrap();
    let (local, early) = x[0].reveal(asked, g.gid(), 3, b"", b"m").unwrap();
    let request = s.request_pair(&g, 1, &handed(early)).unwrap();
    let moves = meter.round_by_value(&[1], states, To::All(&request), |_, state, b| {
        Ok::<_, Abort>(((), x[1].reveal_and_sign(x[1].read_pair(state, b)?, g.gid(), 3, b"", b"m")?))
    });
    let q = s.revealed(&g, &[vec![], all(moves).unwrap().remove(0).1]).unwrap();
    let mine = handed(x[0].sign(local, &q[0]).unwrap());
    let signature = s.signed(&g, &[mine, vec![]]).unwrap();
    stock::assert_verifies(g.public_key(), b"", b"m", &signature.unwrap());
}

/// The calls for sibling crates: one signer alone makes a key and signs, on the row of ML-DSA-65 at 2 of 2.
fn alone(seeds: Seeds) {
    use parts::*;
    let (set, v, key): (_, u64, Key) = (mldsa::Set::MlDsa65, 222_800_000, seeds.get("alone", 0, 0));
    let (rho, mut t, mut pk) = (ct::open(seeds.get("alone", 1, 0)), vec![[0; 256]; 6], vec![0; set.pk_len()]);
    let (a, (s, good)) = (expand_a(65, &rho), bounded(65, &key, &seeds.get("alone", 2, 0)));
    image(&a, &s, &mut t);
    ct::open_slice(&t);
    let mut low: Vec<_> = t.iter().map(|p| p.map(|x| x as u32)).collect();
    mldsa::sign::split_public(set, &rho, &mut low, &mut pk);
    let t0: Vec<_> = low.iter().map(mldsa::ring::centred).collect();
    let (table, share, tr) = (steering(&a, &t0), scaled(65, &s), key_hash(&pk));
    assert!(ct::open(good));
    ct::open(key_check(65, 5, 18_950_000, 32, -32_711_544_669, &share));
    let (shape, mu) = (Shape::new((32 * v, 1), (v, 1), 5, 6), message_hash(&tr, b"", b"m").unwrap());
    let (public, thresholds) = (public_key(set, &pk, &a, &tr).unwrap(), trials(64 * v));
    let made = (0..64).find_map(|n| {
        let label = seeds.get("alone", 3, n);
        let ((y, good), mut w, mut words) =
            (gaussian(65, &shape, &key, 2, &label), vec![[0; 256]; 6], [0; 64]);
        image(&a, &y, &mut w);
        ct::open_slice(&w);
        let p = steer(65, &table, 21_372, &mu, &w)?;
        let cs = times(65, &p.c, &share);
        coins(&key, &label, &mut words);
        let e = exponent(1, 6_652_000_000, &y, &cs, energy(&cs));
        if !ct::open(good & accept(&thresholds, e, &words)) {
            return None;
        }
        // The response is summed mod 2^24, packed and read back while it is secret.
        let (mut z, mut bytes) = (Vector::zero(65), Vec::with_capacity(5 * 768));
        add_first(&y, 24, z.parts().0);
        add_wrapped(cs.one(), 24, z.parts().0);
        put(&mut bytes, z.one(), 24);
        let (z, u) = (take(&bytes, 24, 5), offset(65, p.shift));
        ct::open_slice(&z);
        let sum = |l: usize| std::array::from_fn(|i| mldsa::ring::from_signed((z[l][i] << 8 >> 8) + u[l][i]));
        let w1: Vec<_> = p.w1.iter().map(|x| x.map(|v| v as u32)).collect();
        let mut sig = vec![0; set.sig_len()];
        public.assemble(&p.ctilde, &[0, 1, 2, 3, 4].map(sum), &w1, &mut sig).then_some(sig)
    });
    assert!(verify_stock(set, &pk, b"", b"m", &made.unwrap()) && share.two().len() == 6);
    f(&key, 4, 0, &mu, &mut [[0; 136]; 2]);
    let sig = sign(&key, b"", b"m", &seeds.get("alone", 4, 0)).unwrap();
    assert!(verify(&identity(&key), b"", b"m", &sig));
    let (dz, mut sent, mut got) = (seeds.get("alone", 5, 0), [0; 32], [0; 32]);
    let ek = kem_public(&dz);
    assert!(kem_valid(&ek));
    decaps(&dz, &encaps(&ek, &seeds.get("alone", 6, 0), &mut sent), &mut got);
    assert_eq!(ct::open(sent), ct::open(got));
}
