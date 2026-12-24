//! A batch of preprocessing through the meter, with E1 as the coordinator: the signers' roundings equal the exact
//! rounding of the three pieces, and a changed message stops the batch.
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use mldsa::{Matrix, Set};
use nunatak::adder::{Side, index};
use nunatak::engine::{self, Keys, Lie, OldNonce, Plan, Prepared, Signer, SignerLie};
use nunatak::hash::{self, Key, Sid};
use nunatak::pieces::{self, AttemptPiece, NoncePiece};
use nunatak::{Abort, Roles};

/// A party's key material for the engine, with random pair keys and zero pieces.
struct Party {
    number: usize,
    pair: [Key; 3],
    s1: [Vec<u32>; 3],
    s2: [Vec<u32>; 3],
    a: Matrix,
    tr: [u8; 64],
    signer: Option<Box<Signer>>,
    pending: Option<(Plan, [u8; 32], [u8; 32])>,
}

impl Party {
    fn keys(&self) -> Keys<'_> {
        Keys { party: self.number, pair: &self.pair, s1: &self.s1, s2: &self.s2, a: &self.a, tr: &self.tr }
    }
}

fn parties(seeds: Seeds) -> Vec<Party> {
    let keys: [Key; 3] = [seeds.get("pair", 0, 0), seeds.get("pair", 1, 0), seeds.get("pair", 2, 0)];
    let rho: [u8; 32] = seeds.get("rho", 0, 0);
    let tr: [u8; 64] = seeds.get("tr", 0, 0);
    let mut out = Vec::new();
    for i in 0..3 {
        let mut pair = keys;
        pair[i] = [0; 32];
        out.push(Party {
            number: i,
            pair,
            s1: [vec![0; 1280], vec![0; 1280], vec![0; 1280]],
            s2: [vec![0; 1536], vec![0; 1536], vec![0; 1536]],
            a: mldsa::sample::expand_a(Set::MlDsa65, &rho),
            tr,
            signer: None,
            pending: None,
        });
    }
    out
}

/// A request with both signers' tags, as E1 sends it to the dealer.
fn tagged(all: &[Party], plan: &Plan, rq: &[u8]) -> Vec<u8> {
    let (roles, sid) = (plan.roles, hash::sid(rq));
    let one = engine::request_tag(&all[roles.first].pair[roles.a()], &sid, true);
    let two = engine::request_tag(&all[roles.second].pair[roles.b()], &sid, false);
    [rq, &one[..], &two[..]].concat()
}

/// What the test expects: the exact roundings from all three pieces.
fn ideal(
    keys: &[Key; 3],
    a: &Matrix,
    roles: Roles,
    sid: &Sid,
    plan: &Plan,
    old_g: &[Vec<u8>],
) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let order = [roles.a(), roles.b(), roles.c()];
    let nonce = |j: usize, k: &Key| -> NoncePiece {
        if j < plan.fresh {
            NoncePiece::expand(k, sid, j as u32)
        } else {
            NoncePiece::expand(k, &plan.old[j - plan.fresh].sid, plan.old[j - plan.fresh].number)
        }
    };
    let mut g = Vec::new();
    for j in 0..plan.fresh {
        let mut sum = vec![1u32; 1280];
        for k in order {
            let idx = nonce(j, &keys[k]).indices();
            for i in 0..1280 {
                sum[i] += idx[i];
            }
        }
        g.push(sum.iter().map(|s| ((s & ((1 << 19) - 1)) >> 16) as u8).collect::<Vec<u8>>());
    }
    let mut all_g = g.clone();
    all_g.extend_from_slice(old_g);
    let mut masked = Vec::new();
    for (t, &n) in plan.attempts.iter().enumerate() {
        let mut sum = vec![1u32; 1536];
        for (place, k) in order.iter().enumerate() {
            let common = place == 2;
            let att = AttemptPiece::expand(&keys[*k], sid, t as u32);
            let w = pieces::commitment(
                a,
                &nonce(n, &keys[*k]),
                &att,
                if common { Some(&all_g[n][..]) } else { None },
            );
            let x = pieces::commit_x(&w, &att.dither2, common);
            let eta = pieces::eta(&keys[*k], sid, t as u32);
            for i in 0..1536 {
                sum[i] += index(Side::Commit, x[i]) + if common { 0 } else { (eta[i] as u32) << 14 };
            }
        }
        masked.push(sum.iter().map(|s| ((s & ((1 << 18) - 1)) >> 14) as u8).collect::<Vec<u8>>());
    }
    (g, masked)
}

/// One batch through the meter, whose hook may change a message. It gives both signers' results.
fn batch(
    parties: &mut [Party],
    meter: &mut Meter,
    plan: &Plan,
    old_g: &[Vec<u8>],
    seeds: Seeds,
    number: u64,
) -> Result<(Prepared, Prepared), Abort> {
    batch_lying(parties, meter, plan, old_g, seeds, number, Lie::default())
}

/// A batch whose dealer cheats as the lie says.
fn batch_lying(
    parties: &mut [Party],
    meter: &mut Meter,
    plan: &Plan,
    old_g: &[Vec<u8>],
    seeds: Seeds,
    number: u64,
    lie: Lie,
) -> Result<(Prepared, Prepared), Abort> {
    batch_with(parties, meter, plan, old_g, seeds, number, lie, None)
}

/// A batch whose signer 1 (E1) or 2 (E2) cheats as the lie says, from its second message on.
fn batch_cheating(
    parties: &mut [Party],
    plan: &Plan,
    seeds: Seeds,
    who: u8,
    lie: SignerLie,
) -> Result<(Prepared, Prepared), Abort> {
    batch_with(parties, &mut Meter::new(3), plan, &[], seeds, 0, Lie::default(), Some((who, lie)))
}

/// A batch whose dealer may cheat, and whose signer 1 or 2 may cheat.
#[allow(clippy::too_many_arguments)]
fn batch_with(
    parties: &mut [Party],
    meter: &mut Meter,
    plan: &Plan,
    old_g: &[Vec<u8>],
    seeds: Seeds,
    number: u64,
    lie: Lie,
    cheat: Option<(u8, SignerLie)>,
) -> Result<(Prepared, Prepared), Abort> {
    let roles = plan.roles;
    let (e1, e2, d) = (roles.first, roles.second, roles.dealer);
    let n1: [u8; 32] = seeds.get("n1", e1, number);
    meter.begin(Phase::Offline);
    let m0 = meter.coordinator(|| engine::begin(plan, &n1));
    let old = old_g.to_vec();
    let step0 = |_: usize, p: &mut Party, m: &[u8]| -> Result<Vec<u8>, Abort> {
        let (plan, n1) = engine::read_begin(m)?;
        let n2: [u8; 32] = seeds.get("n2", p.number, number);
        let sid = hash::sid(&engine::request(&p.tr, &plan, &n1, &n2));
        let tag = engine::request_tag(&p.pair[plan.roles.b()], &sid, false);
        p.pending = Some((plan, n1, n2));
        Ok([n2, tag].concat())
    };
    let n2 = harness::meter::all(meter.round(&[e2], parties, To::All(&m0), step0))
        .map_err(|e| silence(e.1))?
        .remove(0);
    let rq = meter.coordinator(|| engine::request(&parties[e1].tr, plan, &n1, &n2[..32].try_into().unwrap()));
    let tag = engine::request_tag(&parties[e1].pair[roles.a()], &hash::sid(&rq), true);
    let asked = [&rq[..], &tag[..], &n2[32..]].concat();
    let deal = |_: usize, p: &mut Party, m: &[u8]| -> Result<Vec<u8>, Abort> {
        let (one, two) = engine::dealer_lying(&p.keys(), m, &lie)?;
        let mut out = (one.len() as u32).to_le_bytes().to_vec();
        out.extend_from_slice(&one);
        out.extend_from_slice(&two);
        Ok(out)
    };
    let reply = harness::meter::all(meter.round(&[d], parties, To::All(&asked), deal))
        .map_err(|e| silence(e.1))?
        .remove(0);
    let length = u32::from_le_bytes(reply[..4].try_into().unwrap()) as usize;
    let (one, two) = (&reply[4..4 + length], &reply[4 + length..]);
    let (first, mut message) = {
        let keys = parties[e1].keys();
        meter.coordinator(|| engine::open_first(&keys, &rq, old.clone(), one, two))?
    };
    let mut first = first;
    if let Some((1, l)) = cheat {
        first.cheat(l);
    }
    parties[e1].signer = Some(first);
    loop {
        let answer = |_: usize, p: &mut Party, m: &[u8]| -> Result<Vec<u8>, Abort> {
            match p.signer.as_mut() {
                Some(s) => s.exchange(m)?.ok_or(Abort::Order),
                None => {
                    let (plan, n1, n2) = p.pending.take().ok_or(Abort::Order)?;
                    let (mut s, r) = engine::open_second(&p.keys(), plan, &n1, &n2, old.clone(), m)?;
                    if let Some((2, l)) = cheat {
                        s.cheat(l);
                    }
                    p.signer = Some(s);
                    Ok(r)
                }
            }
        };
        let awaits = parties[e1].signer.as_ref().unwrap().awaits_reply();
        if !awaits {
            let deliver = |_: usize, p: &mut Party, m: &[u8]| -> Result<(), Abort> {
                p.signer.as_mut().ok_or(Abort::Order)?.exchange(m).map(|_| ())
            };
            harness::meter::all(meter.deliver(&[e2], parties, To::All(&message), deliver))
                .map_err(|e| silence(e.1))?;
            break;
        }
        let r = harness::meter::all(meter.round(&[e2], parties, To::All(&message), answer))
            .map_err(|e| silence(e.1))?
            .remove(0);
        let signer = parties[e1].signer.as_mut().unwrap();
        match meter.coordinator(|| signer.exchange(&r))? {
            Some(m) => message = m,
            None => break,
        }
    }
    let one = parties[e1].signer.take().unwrap().prepared()?;
    let two = parties[e2].signer.take().ok_or(Abort::Order)?.prepared()?;
    Ok((one, two))
}

fn silence(s: harness::Silence<Abort>) -> Abort {
    match s {
        harness::Silence::Aborted(e) => e,
        harness::Silence::Dropped => Abort::Order,
    }
}

#[test]
fn a_batch_gives_both_signers_the_exact_roundings() {
    let seeds = Seeds::Fixed("engine");
    let mut all = parties(seeds);
    let keys = [all[1].pair[0], all[0].pair[1], all[0].pair[2]];
    let roles = Roles::new(2, 0, 1).unwrap();
    let plan = Plan { roles, fresh: 2, old: Vec::new(), attempts: vec![0, 0, 1, 1, 0] };
    let mut meter = Meter::new(3);
    let (one, two) = batch(&mut all, &mut meter, &plan, &[], seeds, 0).unwrap();
    let (g, masked) = ideal(&keys, &all[0].a, roles, &one.sid, &plan, &[]);
    assert_eq!(one.sid, two.sid);
    assert_eq!((&one.rounding, &one.masked), (&g, &masked));
    assert_eq!((&two.rounding, &two.masked), (&g, &masked));
    let tally = meter.of(Phase::Offline);
    eprintln!("rounds {} sent {:?} received {:?}", tally.rounds, tally.sent, tally.received);

    // A later batch names the two nonces again, beside a fresh one.
    let old = vec![OldNonce { sid: one.sid, number: 0 }, OldNonce { sid: one.sid, number: 1 }];
    let plan2 = Plan { roles, fresh: 1, old, attempts: vec![1, 2, 0] };
    let (one2, two2) = batch(&mut all, &mut meter, &plan2, &g, seeds, 1).unwrap();
    let (g2, masked2) = ideal(&keys, &all[0].a, roles, &one2.sid, &plan2, &g);
    assert_eq!((&one2.rounding, &one2.masked, &two2.masked), (&g2, &masked2, &masked2));
}

#[test]
fn a_batch_of_the_largest_plan_gives_the_exact_roundings() {
    let seeds = Seeds::Fixed("engine-most");
    let mut all = parties(seeds);
    let keys = [all[1].pair[0], all[0].pair[1], all[0].pair[2]];
    let roles = Roles::new(2, 0, 1).unwrap();
    let plan = Plan { roles, fresh: engine::MOST, old: Vec::new(), attempts: (0..engine::MOST).collect() };
    let (one, two) = batch(&mut all, &mut Meter::new(3), &plan, &[], seeds, 0).unwrap();
    let (g, masked) = ideal(&keys, &all[0].a, roles, &one.sid, &plan, &[]);
    assert!((&one.rounding, &one.masked) == (&g, &masked) && (&two.rounding, &two.masked) == (&g, &masked));
}

fn plan() -> Plan {
    Plan { roles: Roles::new(1, 2, 0).unwrap(), fresh: 1, old: Vec::new(), attempts: vec![0, 0] }
}

#[test]
fn a_plan_names_each_old_nonce_once_wherever_it_stands() {
    let valid = |old: [(u8, u32); 4]| {
        let old = old.map(|(sid, number)| OldNonce { sid: [sid; 64], number }).to_vec();
        Plan { roles: Roles::new(2, 0, 1).unwrap(), fresh: 0, old, attempts: vec![0, 1, 2, 3] }.valid()
    };
    assert!(valid([(1, 0), (1, 1), (2, 0), (2, 1)]), "the twin");
    assert!(!valid([(1, 0), (1, 1), (1, 0), (2, 1)]) && !valid([(1, 0), (1, 1), (2, 0), (1, 1)]));
    assert!(!valid([(1, 0), (1, 1), (2, 0), (1, 0)]) && !valid([(1, 0), (1, 1), (2, 0), (2, 0)]));
}

#[test]
fn a_dealer_that_deals_a_false_bit_is_refused_beside_an_honest_twin() {
    let seeds = Seeds::Fixed("engine-lie");
    // Bits in the nonce side's carries, its products, the commitment side's carries and its masked products.
    for bit in [3, 64 * 20 * 18 + 5, 64 * 20 * 35 + 777, 64 * 20 * 35 + 64 * 24 * 28 * 2 + 9] {
        let mut all = parties(seeds);
        let lie = Lie { dealt: Some(bit), ..Lie::default() };
        let got = batch_lying(&mut all, &mut Meter::new(3), &plan(), &[], seeds, 0, lie);
        assert_eq!(got.err(), Some(Abort::Proof), "bit {bit}");
    }
    let mut all = parties(seeds);
    assert!(batch(&mut all, &mut Meter::new(3), &plan(), &[], seeds, 0).is_ok());
}

#[test]
fn a_dealer_that_gives_false_values_of_a_proof_or_false_digests_is_refused() {
    let seeds = Seeds::Fixed("engine-lie-2");
    // False digests give the signers different transcripts, so the MAC of E1's first body fails at E2.
    for (lie, abort) in [
        (Lie { first_final: true, ..Lie::default() }, Abort::Proof),
        (Lie { digest: Some(70), ..Lie::default() }, Abort::Mac),
        (Lie { digest: Some(64 * 8 * 5 + 3), ..Lie::default() }, Abort::Mac),
    ] {
        let mut all = parties(seeds);
        let got = batch_lying(&mut all, &mut Meter::new(3), &plan(), &[], seeds, 0, lie);
        assert_eq!(got.err(), Some(abort), "{lie:?}");
    }
    let mut all = parties(seeds);
    assert!(
        batch_lying(&mut all, &mut Meter::new(3), &plan(), &[], seeds, 0, Lie::default()).is_ok(),
        "the twin passes"
    );
}

/// The number of messages that one honest batch carries.
fn messages(seeds: Seeds) -> usize {
    let mut all = parties(seeds);
    let mut meter = Meter::new(3);
    let count = std::rc::Rc::new(std::cell::Cell::new(0usize));
    let seen = count.clone();
    meter.tamper(move |_, m| {
        seen.set(seen.get() + 1);
        Some(m)
    });
    batch(&mut all, &mut meter, &plan(), &[], seeds, 0).unwrap();
    count.get()
}

#[test]
fn a_changed_bit_in_any_message_stops_the_batch() {
    let seeds = Seeds::Fixed("engine-flip");
    let total = messages(seeds);
    for i in 0..total {
        for place in [1usize, 300, 40000] {
            let mut all = parties(seeds);
            let mut meter = Meter::new(3);
            let mut n = 0;
            meter.tamper(move |_, mut m| {
                if n == i && !m.is_empty() {
                    let at = place % (8 * m.len());
                    m[at / 8] ^= 1 << (at % 8);
                }
                n += 1;
                Some(m)
            });
            let got = batch(&mut all, &mut meter, &plan(), &[], seeds, 0);
            assert!(got.is_err(), "message {i} of {total}, bit {place}");
        }
    }
}

#[test]
fn the_dealers_reply_to_another_request_is_refused() {
    let seeds = Seeds::Fixed("engine-replay");
    let mut all = parties(seeds);
    let mut meter = Meter::new(3);
    let old = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let keep = old.clone();
    meter.tamper(move |hop, m| {
        if hop.party == 1 && hop.from_party {
            keep.borrow_mut().push(m.clone());
        }
        Some(m)
    });
    batch(&mut all, &mut meter, &plan(), &[], seeds, 0).unwrap();
    // In the next batch the network hands E1 the dealer's first reply again.
    let first = old.borrow()[0].clone();
    let mut meter = Meter::new(3);
    meter.tamper(move |hop, m| if hop.party == 1 && hop.from_party { Some(first.clone()) } else { Some(m) });
    assert_eq!(batch(&mut all, &mut meter, &plan(), &[], seeds, 1).err(), Some(Abort::Mac));
    let mut meter = Meter::new(3);
    assert!(batch(&mut all, &mut meter, &plan(), &[], seeds, 2).is_ok());
}

#[test]
fn a_signer_that_shows_a_false_coin_is_refused_by_the_tag() {
    let seeds = Seeds::Fixed("engine-coin");
    for coin in [0, 2, 4] {
        for who in [1u8, 2] {
            let mut all = parties(seeds);
            let lie = SignerLie { coin: Some(coin), ..SignerLie::default() };
            let got = batch_cheating(&mut all, &plan(), seeds, who, lie);
            assert_eq!(got.err(), Some(Abort::Tag), "coin {coin}, signer {who}");
        }
    }
    for who in [1u8, 2] {
        let mut all = parties(seeds);
        assert!(
            batch_cheating(&mut all, &plan(), seeds, who, SignerLie::default()).is_ok(),
            "the twin of signer {who} passes"
        );
    }
}

/// A message that the meter carried: the party at its end, whether it is that party's reply, and its bytes.
type Carried = (usize, bool, Vec<u8>);

/// A batch under plan() whose dealer cheats as the lie says, with a change in transit: the bit at a place of the
/// message with this number (from 0) is flipped. It gives the result and the messages as they were delivered.
fn logged(seeds: Seeds, lie: Lie, flip: Option<(usize, usize)>) -> (Result<(), Abort>, Vec<Carried>) {
    logged_with(seeds, lie, None, flip)
}

/// As logged, with signer 1 (E1) or 2 (E2) cheating as its lie says, from its second message on.
fn logged_with(
    seeds: Seeds,
    lie: Lie,
    cheat: Option<(u8, SignerLie)>,
    flip: Option<(usize, usize)>,
) -> (Result<(), Abort>, Vec<Carried>) {
    let mut all = parties(seeds);
    let mut meter = Meter::new(3);
    let log = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let keep = log.clone();
    meter.tamper(move |hop, mut m| {
        let number = keep.borrow().len();
        if let Some((at, bit)) = flip
            && at == number
        {
            m[bit / 8] ^= 1 << (bit % 8);
        }
        keep.borrow_mut().push((hop.party, hop.from_party, m.clone()));
        Some(m)
    });
    let got = batch_with(&mut all, &mut meter, &plan(), &[], seeds, 0, lie, cheat).map(|_| ());
    (got, log.take())
}

/// Whether E2 stopped the batch: the last message went to E2, and no reply came. Otherwise E1 stopped it.
fn stopped_at_e2(log: &[Carried]) -> bool {
    let last = log.last().unwrap();
    last.0 == plan().roles.second && !last.1
}

#[test]
fn the_cheating_dealer_with_no_change_sends_the_honest_dealers_message() {
    let seeds = Seeds::Fixed("engine-same");
    let all = parties(seeds);
    let dealer = &all[plan().roles.dealer];
    let rq = tagged(&all, &plan(), &engine::request(&dealer.tr, &plan(), &[1; 32], &[2; 32]));
    let honest = engine::dealer(&dealer.keys(), &rq).unwrap();
    assert_eq!(engine::dealer_lying(&dealer.keys(), &rq, &Lie::default()).unwrap(), honest);
    let lie = Lie { level: Some((2, 9)), ..Lie::default() };
    assert_ne!(engine::dealer_lying(&dealer.keys(), &rq, &lie).unwrap(), honest);
}

#[test]
fn the_dealer_refuses_a_request_under_another_label_key_or_role_beside_a_twin() {
    let all = parties(Seeds::Fixed("engine-request"));
    let roles = plan().roles;
    let dealer = &all[roles.dealer];
    let rq = tagged(&all, &plan(), &engine::request(&dealer.tr, &plan(), &[1; 32], &[2; 32]));
    // The first and last bytes of the label, and of the key's hash.
    for at in [0, 14, 15, 78] {
        let mut other = rq.clone();
        other[at] ^= 1;
        assert_eq!(engine::dealer(&dealer.keys(), &other).err(), Some(Abort::Malformed), "byte {at}");
    }
    assert_eq!(engine::dealer(&all[roles.first].keys(), &rq).err(), Some(Abort::Order));
    assert!(engine::dealer(&dealer.keys(), &rq).is_ok(), "the twin passes");
}

#[test]
fn the_dealer_refuses_a_request_without_both_signers_tags_beside_a_twin() {
    let all = parties(Seeds::Fixed("engine-tags"));
    let dealer = &all[plan().roles.dealer];
    let rq = engine::request(&dealer.tr, &plan(), &[1; 32], &[2; 32]);
    let (good, at) = (tagged(&all, &plan(), &rq), rq.len());
    let deal = |message: &[u8]| engine::dealer(&dealer.keys(), message).err();
    assert_eq!(deal(&rq), Some(Abort::Malformed));
    assert_eq!(deal(&good[..63]), Some(Abort::Malformed));
    // The first and last bytes of each tag.
    for place in [at, at + 31, at + 32, at + 63] {
        let mut changed = good.clone();
        changed[place] ^= 1;
        assert_eq!(deal(&changed), Some(Abort::Mac), "byte {place}");
    }
    assert_eq!(deal(&[&rq, &good[at + 32..], &good[at..at + 32]].concat()), Some(Abort::Mac), "tags swapped");
    // An outsider, who knows the request and no pair key.
    let (key, sid) = ([7; 32], hash::sid(&rq));
    let forged = [engine::request_tag(&key, &sid, true), engine::request_tag(&key, &sid, false)];
    assert!(forged[0] != forged[1] && deal(&[&rq, &forged.concat()[..]].concat()) == Some(Abort::Mac));
    // Each signer alone asks for another batch, with the other's tag taken from the first request.
    let other = tagged(&all, &plan(), &engine::request(&dealer.tr, &plan(), &[1; 32], &[3; 32]));
    assert_eq!(deal(&[&other[..at + 32], &good[at + 32..]].concat()), Some(Abort::Mac), "E1 alone");
    assert_eq!(
        deal(&[&other[..at], &good[at..at + 32], &other[at + 32..]].concat()),
        Some(Abort::Mac),
        "E2 alone"
    );
    assert!(deal(&good).is_none() && deal(&other).is_none(), "the twins pass");
}

#[test]
fn a_false_level_that_the_dealer_hashes_into_its_chain_is_refused_at_e2_beside_a_twin() {
    let seeds = Seeds::Fixed("engine-level");
    for level in 1..=5 {
        for bit in [0, 300] {
            let (got, log) = logged(seeds, Lie { level: Some((level, bit)), ..Lie::default() }, None);
            assert_eq!(got.err(), Some(Abort::Proof), "level {level}, bit {bit}");
            assert!(stopped_at_e2(&log), "level {level}, bit {bit}");
        }
    }
    assert!(logged(seeds, Lie::default(), None).0.is_ok(), "the twin passes");
}

#[test]
fn a_false_first_digest_is_refused_at_e2_beside_a_twin() {
    let seeds = Seeds::Fixed("engine-first");
    // The first and last bits of g_0, from which E1 draws the weights of the dealer's proof.
    for bit in [0, 511] {
        let (got, log) = logged(seeds, Lie { digest: Some(bit), ..Lie::default() }, None);
        assert!(
            got.is_err() && stopped_at_e2(&log) && log.len() == 5,
            "E2 refuses E1's first body, bit {bit}"
        );
    }
    assert!(logged(seeds, Lie::default(), None).0.is_ok(), "the twin passes");
}

#[test]
fn a_false_pair_of_a_signers_proof_is_refused_by_the_other_signer_beside_a_twin() {
    let seeds = Seeds::Fixed("engine-pair");
    // A bit of u' and a bit of z1' of E2's proof, which the dealer gives E1.
    for bit in [3, 256 + 77] {
        let (got, log) = logged(seeds, Lie { second_final: Some(bit), ..Lie::default() }, None);
        assert_eq!(got.err(), Some(Abort::Proof), "bit {bit}");
        assert!(!stopped_at_e2(&log), "E1 refuses, bit {bit}");
    }
    let (got, log) = logged(seeds, Lie { first_final: true, ..Lie::default() }, None);
    assert!(got.err() == Some(Abort::Proof) && stopped_at_e2(&log), "E2 refuses the pair of E1's proof");
    assert!(logged(seeds, Lie::default(), None).0.is_ok(), "the twin passes");
}

#[test]
fn a_changed_bit_in_any_body_stops_the_batch_with_mac_at_that_body_beside_a_twin() {
    let seeds = Seeds::Fixed("engine-last");
    let (got, log) = logged(seeds, Lie::default(), None);
    assert!(got.is_ok(), "the twin passes");
    // From message 4 on, the signers alternate bodies, each with its MAC at the end. E1's first body follows the
    // dealer's part for E2 and its length. The places are a body's first byte and its last (in the MAC), and in the
    // first bodies the last coin and the pair of the dealer's proof.
    let part = 4 + u32::from_le_bytes(log[4].2[..4].try_into().unwrap()) as usize;
    for message in 4..log.len() {
        let start = if message == 4 { part } else { 0 };
        let mut places = vec![start, log[message].2.len() - 1];
        if message < 6 {
            places.extend_from_slice(&[start + 1, start + 33, start + 65]);
        }
        for place in places {
            let (got, cut) = logged(seeds, Lie::default(), Some((message, 8 * place + 2)));
            assert_eq!(got.err(), Some(Abort::Mac), "message {message}, byte {place}");
            assert_eq!(cut.len(), message + 1, "the receiver of message {message} refuses it");
        }
    }
}

#[test]
fn a_signer_that_sends_a_flag_above_1_under_a_good_mac_is_refused_beside_a_twin() {
    let seeds = Seeds::Fixed("engine-flag");
    for who in [1u8, 2] {
        for flag in [2, 255] {
            for lie in [
                SignerLie { coin_flag: Some(flag), ..SignerLie::default() },
                SignerLie { level_flag: Some(flag), ..SignerLie::default() },
            ] {
                let got = batch_cheating(&mut parties(seeds), &plan(), seeds, who, lie);
                assert_eq!(got.err(), Some(Abort::Malformed), "signer {who}, {lie:?}");
            }
        }
        let twin = SignerLie { coin_flag: Some(0), level_flag: Some(0), ..SignerLie::default() };
        assert!(batch_cheating(&mut parties(seeds), &plan(), seeds, who, twin).is_ok(), "the twin passes");
    }
}

#[test]
fn a_signer_that_has_seen_another_body_pads_its_next_body_with_another_stream() {
    let seeds = Seeds::Fixed("engine-pad");
    let (got, honest) = logged(seeds, Lie::default(), None);
    assert!(got.is_ok(), "the twin finishes");
    assert_eq!(logged(seeds, Lie::default(), None).1, honest, "the twin repeats byte for byte");
    // A signer that sends a false half under a good MAC changes a few bits of the receiver's transcript, and of its
    // next plain body; the receiver's next message must still differ in most bytes. Signer 1 is E1, 2 is E2.
    for who in [1u8, 2] {
        let lie = SignerLie { half: Some((5, 3, 41)), ..SignerLie::default() };
        let (got, copy) = logged_with(seeds, Lie::default(), Some((who, lie)), None);
        assert!(got.is_err());
        let changed = (0..copy.len()).find(|&i| copy[i] != honest[i]).unwrap();
        assert_eq!(copy[changed].1, who == 2, "signer {who} sent the changed body");
        let (one, two) = (&honest[changed + 1].2, &copy[changed + 1].2);
        assert_eq!(one.len(), two.len());
        let equal = (0..one.len()).filter(|&i| one[i] == two[i]).count();
        assert!(8 * equal < one.len(), "signer {who}: {equal} of {} bytes are equal", one.len());
    }
}
