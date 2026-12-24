//! Plays by copies and repeated draws fail on the sealed form, most beside a twin on the plain form. Some
//! tests run the sealed form alone, and copies of all signers give the key in both forms. A copy is a new process on
//! the same store and the same bytes.
#[allow(dead_code)]
mod common;

use common::hand::{add, entry, on, solve, xor};
use common::record::Record as Known;
use common::sealed::{BUILD, attach};
use harness::seed::Seeds;
use mldsa::Set::MlDsa65;
use mldsa::{Poly, Q, ring};
use nunatak_cores::batch::Watch;
use nunatak_cores::items::{Order, Seen};
use nunatak_cores::key::{GROUP_BYTES, Group, Share};
use nunatak_cores::keygen::sealed::Maker;
use nunatak_cores::keygen::{Host, Keygen};
use nunatak_cores::layout::Layout;
use nunatak_cores::party::START;
use nunatak_cores::profile::{CORE, Form, Profile};
use nunatak_cores::view::{Limits, View};
use nunatak_cores::{Abort, Approval, Party, rule};
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::name::Request;
use seed_engine::program::{Place, Plan, Ring};
use seed_engine::relay::Relay;
use seed_engine::{fq, hash, sealed, wire};

const SEEDS: Seeds = Seeds::Fixed("copies");
type Rounds = Vec<Vec<Vec<u8>>>;
/// rho and t.
type Opened = Option<(Vec<u8>, Vec<u32>)>;

fn form(p: Option<Profile>, sealed: bool) -> Profile {
    Profile { sealed, ..p.unwrap() }
}

fn stores(p: &Profile) -> Vec<Vec<u8>> {
    let keys = Known::dealt(p.n).deal(&common::terms(p, Long::Aes), &[1; 64]);
    let keys = if p.sealed { attach(keys, SEEDS) } else { keys };
    keys.iter().map(|k| k.encode().to_vec()).collect()
}

fn read(p: &Profile, store: &[u8], build: &[u8; 64]) -> Keys {
    if p.sealed {
        sealed::load(store, &mut seed_engine::sealed::Process::new(build))
    } else {
        Keys::decode(store)
    }
    .unwrap()
}

/// The stores of all holders, and the record of one batch. The last f + 1 holders sign.
struct Record {
    p: Profile,
    terms: Terms,
    keys: Vec<Vec<u8>>,
    shares: Vec<Vec<u8>>,
    group: Group,
    request: Request,
    layout: Layout,
    plan: Plan,
    /// Join, the rounds and Verdict.
    sent: Rounds,
    replies: Rounds,
    parties: Vec<Party>,
    seen: Seen,
}

impl Record {
    fn new(p: Profile) -> Record {
        Record::on(p, 9)
    }

    /// With two attempts, on these bytes for salts.
    fn on(p: Profile, bytes: u8) -> Record {
        let keys = stores(&p);
        let read: Vec<_> = keys.iter().map(|k| read(&p, k, &BUILD)).collect();
        let shares = common::deal::deal(&p, (&read, &Known::dealt(p.n)), &[2; 32], &[3; 64]).unwrap();
        let (group, terms, setup) = (shares[0].group().clone(), read[0].terms, read[0].name);
        let stored = shares.iter().map(|s| s.encode().to_vec()).collect();
        let mut parties: Vec<_> =
            shares.into_iter().zip(read).map(|(s, k)| Party::new(s, k).unwrap()).collect();
        let (signers, all) = (((1 << p.t()) - 1) << (p.n - p.t()), (1 << p.n) - 1);
        parties.iter_mut().for_each(|x| x.admit_sets(&[signers]));
        let order = Order { signers, approvers: 0, attempts: vec![vec![None; 1 + p.stages]; 2] };
        let salts =
            parties.iter_mut().map(|x| x.salt(&[bytes; 64], &[]).unwrap().try_into().unwrap()).collect();
        let request =
            Request { kid: group.kid, setup, preparers: all, outsiders: 0, body: order.encode(), salts };
        let mut watch = Watch::new(&group, &terms, &request, &order, &[], &[]).unwrap();
        let (layout, plan) = Layout::new(&p, &terms, all, &order).unwrap();
        let mut sent =
            vec![parties.iter_mut().map(|x| x.join(&[0; 48], &request.encode()).unwrap()).collect()];
        let mut replies: Rounds = Vec::new();
        while replies.len() <= plan.rounds() {
            replies.push(watch.round(sent.last().map(|x: &Vec<_>| &x[..]).unwrap()).unwrap());
            let last = replies.last().unwrap();
            sent.push(parties.iter_mut().zip(last).map(|(x, r)| x.step(r).unwrap()).collect());
        }
        replies.push(watch.round(sent.last().unwrap()).unwrap());
        parties.iter_mut().zip(replies.last().unwrap()).for_each(|(x, r)| x.verdict(r).unwrap());
        let seen = watch.seen(&group).unwrap();
        Record { p, terms, keys, shares: stored, group, request, layout, plan, sent, replies, parties, seen }
    }

    fn party(&self, j: usize, build: &[u8; 64]) -> Party {
        Party::new(Share::decode(&self.shares[j]).unwrap(), read(&self.p, &self.keys[j], build)).unwrap()
    }

    /// A copy of j that has taken the recorded replies before round r, and its message of this round.
    fn copy(&self, j: usize, masks: u8, r: usize) -> (Party, Vec<u8>) {
        let mut x = self.party(j, &BUILD);
        x.admit_sets(&[self.layout.roles.signers]);
        x.salt(&[9; 64], &[]).unwrap();
        let mut out = x.join(&[masks; 48], &self.request.encode()).unwrap();
        (0..r).for_each(|i| out = x.step(&self.replies[i][j]).unwrap());
        (x, out)
    }

    /// Copies of all answer the round after a place whose reply is false, since the sender from has changed its term.
    /// It gives the plain messages of this round, and what opens of them if the good party has no copy.
    fn fork(&self, at: Place, from: usize, good: usize) -> [Vec<Vec<u8>>; 2] {
        let (r, held) = (self.plan.round(at), nunatak_cores::items::held(&[], &[]));
        let mut relay = Relay::new(self.plan.clone(), &self.request.name(&held));
        (0..r).for_each(|i| assert!(relay.round(&self.sent[i]).unwrap() == self.replies[i]));
        let mut bent = self.sent[r].clone();
        bent[from][self.plan.sent_at(at, from).start] ^= 1;
        let replies = relay.round(&bent).unwrap();
        let mut now: Vec<_> =
            (0..self.p.n).map(|j| self.copy(j, 0, r).0.step(&replies[j]).unwrap()).collect();
        let whole = relay.opened(&now);
        now[good] = self.sent[r + 1][good].clone();
        [whole, relay.opened(&now)]
    }

    /// Whether the part of j at a place of the next round shows.
    fn shows(&self, at: Place, from: usize, good: usize, place: Place, j: usize) -> bool {
        assert!(self.plan.round(place) == self.plan.round(at) + 1 && j != good);
        let ([whole, open], part) = (self.fork(at, from, good), self.plan.sent_at(place, j));
        !part.is_empty() && whole[j][part.clone()] == open[j][part]
    }
}

/// What the signers send up to the core of an attempt on one message: the challenge, the top and the terms.
struct Signed {
    c: Poly,
    top: Vec<u8>,
    terms: Vec<Vec<u8>>,
}

impl Record {
    /// A party that has sent its salt joins the recorded request and takes all recorded replies.
    fn replay(&self, j: usize, x: &mut Party) -> Result<(), Abort> {
        let (last, rounds) = self.replies.split_last().unwrap();
        x.join(&[0; 48], &self.request.encode())?;
        rounds.iter().try_for_each(|r| x.step(&r[j]).map(|_| ()))?;
        x.verdict(&last[j])
    }

    /// A copy of j after the batch.
    fn twin(&self, j: usize) -> Party {
        let mut x = self.party(j, &BUILD);
        x.admit_sets(&[self.layout.roles.signers]);
        x.salt(&[9; 64], &[]).unwrap();
        self.replay(j, &mut x).unwrap();
        x
    }

    /// These parties open the core of the first attempt that is not void, on the given top or on their sum.
    fn open(&self, who: &mut [Party], message: &[u8], top: Option<&[u8]>) -> Result<Signed, Abort> {
        let k = self.seen.attempts.iter().position(|a| !a.0).unwrap();
        let (a, limits) = (Approval::new(&self.group, b"", message).unwrap(), Limits::new(&self.group));
        let mut ask = |entries: Vec<u8>| -> Result<Vec<_>, _> {
            who.iter_mut().map(|x| x.sign(&a, &entries)).collect()
        };
        let tops = ask(entry(START, &self.seen, k, &[]))?;
        let top = top.map_or_else(|| xor(&tops), <[u8]>::to_vec);
        let mu = mldsa::hash::mu(self.group.tr(), b"", message).unwrap();
        let mut view = View::new(&limits, &self.seen.attempts[k].1, &mu);
        assert!(view.take(&limits, 0, &top)?);
        let terms = ask(on(&self.seen, k, &top))?;
        Ok(Signed { c: view.c, top, terms })
    }

    /// A guess of s_2 from the terms of these signers under two challenges, whose sum is free of the pads among them,
    /// and from the points of the two helpers.
    fn beside_helpers(&self, who: [usize; 2], one: &Signed, two: &Signed) -> Vec<Poly> {
        let (mut sum, mut weight) = (weighed(one, two), 0);
        for j in who {
            // The point of j is a form in s_2 and the points of the helpers.
            let set = 0b11 | 1 << j;
            let ratio =
                ring::mul(fq::lagrange(self.layout.roles.signers, j), fq::inverse(fq::lagrange(set, j)));
            weight = ring::add(weight, ratio);
            for h in 0..2 {
                for (to, point) in sum.iter_mut().zip(self.parties[h].secrets().0.opened().1) {
                    let mut point = *point;
                    ring::intt(&mut point);
                    ring::scale(&mut point, ring::mul(ratio, fq::lagrange(set, h)));
                    ring::add_assign(to, &point);
                }
            }
        }
        sum.iter_mut().for_each(|x| ring::scale(x, fq::inverse(weight)));
        sum
    }

    /// Whether a guess is s_2 and gives s_1, with t.
    fn is_the_key(&self, s2: &[Poly]) -> bool {
        // The first five rows of A s_1 = t - s_2, one linear system for each place of the transform.
        let mut rows = [[[0; 256]; 6]; 5];
        for k in 0..5 {
            let (mut unit, mut column) = ([[0; 256]; 5], [[0; 256]; 6]);
            unit[k][0] = 1;
            self.group.matrix().times(&unit, &mut column);
            (0..5).for_each(|i| rows[i][k] = column[i]);
            rows[k][5] = self.group.t()[k];
            ring::sub_assign(&mut rows[k][5], &s2[k]);
        }
        rows.as_flattened_mut().iter_mut().for_each(ring::ntt);
        for k in 0..5 {
            let inverse = rows[k][k].map(fq::inverse);
            rows[k] = rows[k].map(|x| ring::product(&x, &inverse));
            let pivot = rows[k];
            for i in (0..5).filter(|&i| i != k) {
                let factor = rows[i][k];
                rows[i].iter_mut().zip(&pivot).for_each(|(x, y)| ring::sub_product(x, &factor, y));
            }
        }
        rows.iter_mut().for_each(|r| ring::intt(&mut r[5]));
        let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
        assert!(mldsa::keygen(MlDsa65, &[2; 32], &mut pk, &mut sk) && pk == self.group.pk());
        let key = mldsa::encode::sk_decode(MlDsa65, &sk);
        let (first, second) = ((0..5).all(|k| rows[k][5] == key.s1[k]), s2[..] == key.s2[..6]);
        assert_eq!(first, second);
        first
    }
}

/// The weighed sum of the senders' points of s_2, from one core under two challenges, if the pads cancel.
fn weighed(one: &Signed, two: &Signed) -> Vec<Poly> {
    solve(&add(&one.terms, CORE), &add(&two.terms, CORE), Q - 16, &one.c, &two.c)
}

fn five(sealed: bool) -> Record {
    Record::new(form(Profile::row(Form::Coarse, 2, 5, 3), sealed))
}

#[test]
fn a_copy_of_a_dealer_shows_no_note_on_a_false_coin() {
    for sealed in [false, true] {
        let w = five(sealed);
        let notes = w.plan.dealers().into_iter().find(|d| d.owner == 0).unwrap().gaps;
        assert_eq!([2, 3, 4].map(|good| w.shows(w.plan.coins()[0], 4, good, notes, 0)), [!sealed; 3]);
    }
}

/// The senders of a place.
fn senders(w: &Record, place: Place) -> Vec<usize> {
    (0..w.p.n).filter(|&j| !w.plan.sent_at(place, j).is_empty()).collect()
}

#[test]
fn coins_and_open_need_each_signer() {
    for (sealed, panel) in [(false, [0, 1, 4]), (true, [2, 3, 4])] {
        let w = five(sealed);
        let mut short = w.plan.coins().to_vec();
        short.extend([Ring::K, Ring::F].iter().flat_map(|&ring| w.plan.levels(ring).2.map(|x| x.1)));
        assert!(short.len() > 2 && short.iter().all(|&x| senders(&w, x) == panel));
    }
}

#[test]
fn signers_guard_batches_and_all_holders_key_generation() {
    for (p, signers) in
        [(Profile::row(Form::Exact, 2, 5, 3), 0b11100), (Profile::packed(Form::Exact, 2, 3), 0b1110000)]
    {
        let (w, all) = (Record::new(form(p, true)), (1 << p.unwrap().n) - 1);
        let mut host = Host::new(&w.p, &w.terms, &w.request.setup).unwrap();
        host.round(&vec![vec![0; 64]; w.p.n]).unwrap();
        let (plan, l) = host.layout();
        assert_eq!([w.plan.guards(), w.plan.parties().narrow], [signers; 2]);
        assert_eq!([plan.guards(), plan.parties().narrow], [all; 2]);
        let [rho, t] = [l.rho, l.t.1].map(|x| plan.sealers(plan.round(plan.place_of_public(x))).0);
        assert_eq!([rho, t], if w.p.slots == 1 { [0, 7] } else { [all, 7] });
    }
}

#[test]
fn masks_follow_from_own_key_name_and_attempt() {
    let mask = |w: &Record, k| w.parties[3].attempt(&w.seen.digest, k).unwrap().mask.clone();
    let w = five(true);
    let (rid, at) = (w.request.name(&nunatak_cores::items::held(&[], &[])), GROUP_BYTES + 1);
    for k in 0..2 {
        let (mut seed, mut first, mut second) = ([0; 64], [[0; 256]; 5], [[0; 256]; 6]);
        let own = w.shares[3][at..at + 32].try_into().unwrap();
        hash::prf(&own, "nunatak-cores/seed", &[&w.group.kid, &rid, &[3, k as u8]]).squeeze(&mut seed);
        assert!(mldsa::sample::expand_s(mldsa::Set::MlDsa65, &seed, &mut first, &mut second));
        assert!(first.as_flattened().iter().map(|&x| ring::centre(x)).eq(mask(&w, k)));
    }
    // In the exact form the width is 9 times 32, and a mask is v plus a constant modulo 9.
    let w = Record::on(form(Profile::row(Form::Exact, 2, 5, 3), true), 1);
    let rid = w.request.name(&nunatak_cores::items::held(&[], &[]));
    for k in 0..2 {
        let (own, mut bytes) = (w.shares[3][at..at + 32].try_into().unwrap(), [0; 4000]);
        let place = [3, k as u8, 0];
        hash::prf(&own, "nunatak-cores/sealed-piece", &[&w.group.kid, &rid, &place]).squeeze(&mut bytes);
        let v = bytes.iter().map(|x| (x & 15) as i32).filter(|&v| v < 9);
        let gaps: Vec<_> = mask(&w, k).iter().zip(v).map(|(m, v)| (m - v).rem_euclid(9)).collect();
        assert!(gaps.len() == 1280 && gaps.iter().all(|&x| x == gaps[0]));
    }
}

#[test]
fn a_digit_of_the_rounding_opens_on_one_view() {
    for sealed in [false, true] {
        let w = five(sealed);
        let new = w.layout.slots[0].nonces.as_ref().unwrap();
        let last = w.plan.place_of_public(new.g[2]);
        let before = w.plan.place_of_public(new.g[1]);
        assert_eq!(senders(&w, last), [0, 1, 4]);
        let all = [0, 1, 4].map(|j| w.shows(before, 0, 2, last, j));
        assert_eq!(all, [!sealed; 3]);
    }
}

#[test]
fn on_slots_a_copy_shows_no_bundle_on_a_false_view() {
    for sealed in [false, true] {
        let w = Record::new(form(Profile::packed(Form::Coarse, 2, 3), sealed));
        let coin = w.plan.coins()[1];
        let [whole, open] = w.fork(coin, senders(&w, coin)[2], 4);
        let (r, all) = (w.plan.round(coin) + 1, (1 << w.terms.n) - 1);
        assert_eq!(w.plan.sealers(r).0, if sealed { all } else { 0 });
        assert!([0, 3, 5].iter().all(|&j| !whole[j].is_empty() && (whole[j] == open[j]) != sealed));
    }
}

#[test]
fn new_bytes_for_masks_change_nothing() {
    for sealed in [false, true] {
        let w = five(sealed);
        let r = w.plan.round(w.layout.difference.0);
        assert!(w.copy(2, 0, r).1 == w.sent[r][2]);
        assert_eq!(w.copy(2, 1, r).1 == w.sent[r][2], sealed);
    }
}

/// The plain form refuses the bytes of its last salt, and takes them after another salt.
#[test]
fn repeated_bytes_do_not_bring_a_batch_back() {
    for sealed in [false, true] {
        let mut w = five(sealed);
        w.parties[2].discard();
        assert_eq!(w.parties[2].salt(&[9; 64], &[]).err(), (!sealed).then_some(Abort::Used));
        w.parties[2].salt(&[8; 64], &[]).unwrap();
        w.parties[2].salt(&[9; 64], &[]).unwrap();
        let again = w.parties[2].join(&[0; 48], &w.request.encode());
        assert_eq!(again, if sealed { Err(Abort::Order) } else { Ok(w.sent[0][2].clone()) });
    }
}

/// Both forms of signer at 3 of 5, plain and sealed, with cores of one block.
fn whole_cores() -> Vec<Record> {
    let each = |f| [false, true].map(|sealed| Record::new(form(Profile::row(f, 2, 5, 1), sealed)));
    [Form::Exact, Form::Coarse].into_iter().flat_map(each).collect()
}

/// All signers draw the same bytes again in one process, after one other draw. On the plain form the batch comes back,
/// and its core opens twice.
#[test]
fn repeated_bytes_give_the_key_of_the_plain_form() {
    for mut w in whole_cores() {
        let mut signers = w.parties.split_off(2);
        let one = w.open(&mut signers, b"one", None).unwrap();
        for (x, j) in signers.iter_mut().zip(2..) {
            x.discard();
            x.salt(&[8; 64], &[]).unwrap();
            x.salt(&[9; 64], &[]).unwrap();
            assert_eq!(w.replay(j, x).err(), w.p.sealed.then_some(Abort::Order));
        }
        match w.open(&mut signers, b"two", None) {
            Ok(two) => assert!(!w.p.sealed && w.is_the_key(&weighed(&one, &two))),
            Err(why) => assert!(w.p.sealed && why == Abort::Order),
        }
    }
}

/// Each signer has a copy or cheats, and a cheater can send what a copy sends. The seal does not stop this.
#[test]
fn copies_of_all_signers_give_the_key() {
    for mut w in whole_cores() {
        let mut signers = w.parties.split_off(2);
        let one = w.open(&mut signers, b"one", None).unwrap();
        let two = w.open(&mut [2, 3, 4].map(|j| w.twin(j)), b"two", None).unwrap();
        assert!(one.top == two.top && w.is_the_key(&weighed(&one, &two)));
    }
}

/// Both helpers cheat, and two signers have copies that replay the batch. The pads toward the third signer read the
/// message, and nothing else keeps the key.
#[test]
fn one_signer_with_no_copy_keeps_the_key_in_signing() {
    for without in [rule::PAD_MESSAGE, 0] {
        for mut w in whole_cores() {
            let mut signers = w.parties.split_off(2);
            signers.iter_mut().for_each(|x| x.leave_out(without));
            let one = w.open(&mut signers, b"one", None).unwrap();
            for (good, others) in [(2, [3, 4]), (3, [2, 4]), (4, [2, 3])] {
                let again = w.open(&mut signers[good - 2..good - 1], b"two", Some(&one.top));
                assert_eq!(again.err(), Some(Abort::Order));
                let mut copies = others.map(|j| w.twin(j));
                copies.iter_mut().for_each(|x| x.leave_out(without));
                let two = w.open(&mut copies, b"two", Some(&one.top)).unwrap();
                let terms = others.map(|j| one.terms[j - 2].clone()).to_vec();
                let first = Signed { c: one.c, top: Vec::new(), terms };
                assert_eq!(w.is_the_key(&w.beside_helpers(others, &first, &two)), without != 0);
            }
        }
    }
}

#[test]
fn a_preparer_joins_for_admitted_signers_alone() {
    for sealed in [false, true] {
        let w = five(sealed);
        for (sets, joins) in [(vec![], !sealed), (vec![0b11001], !sealed), (vec![0b11001, 0b11100], true)] {
            let mut helper = w.party(0, &BUILD);
            helper.admit_sets(&sets);
            helper.salt(&[9; 64], &[]).unwrap();
            let end = helper.join(&[0; 48], &w.request.encode()).err();
            assert_eq!(end, if joins { None } else { Some(Abort::Order) });
        }
    }
}

#[test]
fn values_of_one_process_draw_new_salts() {
    let (w, known) = (five(true), Known::dealt(5));
    let salts = |process: &mut sealed::Process| {
        let mut load = || sealed::load(&w.keys[2], process).unwrap();
        let party = Party::new(Share::decode(&w.shares[2]).unwrap(), load());
        [
            party.unwrap().salt(&[9; 64], &[]).unwrap(),
            Maker::new(load()).start(&w.p, known.names(), &[9; 64]).unwrap(),
        ]
    };
    let mut one = sealed::Process::new(&BUILD);
    let (first, second, other) = (salts(&mut one), salts(&mut one), salts(&mut sealed::Process::new(&BUILD)));
    assert!(first[0] != second[0] && first[1] != second[1] && first == other);
}

#[test]
fn another_store_or_build_draws_another_salt() {
    for sealed in [false, true] {
        let w = five(sealed);
        let (mut bent, keys) = (w.shares[2].clone(), read(&w.p, &w.keys[2], &BUILD));
        bent[GROUP_BYTES + 33] ^= 1;
        let mut share = Share::decode(&bent).unwrap();
        share.forge(&keys);
        for mut other in [Party::new(share, keys).unwrap(), w.party(2, &[1; 64])] {
            assert_eq!(other.group().kid, w.request.kid);
            assert_eq!(other.salt(&[9; 64], &[]).unwrap() == w.request.salts[2], !sealed);
        }
    }
}

#[test]
fn a_false_sum_of_tags_stops_a_dealer() {
    let w = five(true);
    let r = w.plan.round(w.plan.coins()[0]) + 1;
    let mut reply = w.replies[r][0].clone();
    assert!(w.plan.sealers(r).1 & 1 == 1 && w.copy(0, 0, r).0.step(&reply).is_ok());
    *reply.last_mut().unwrap() ^= 1;
    assert_eq!(w.copy(0, 0, r).0.step(&reply), Err(Abort::Test));
}

/// A process in key generation, in either form.
enum Process {
    Plain(Keygen, Keys),
    Sealed(Maker),
}

impl Process {
    fn new(p: &Profile, store: &[u8]) -> (Process, Vec<u8>) {
        let (keys, known) = (read(p, store, &BUILD), Known::dealt(p.n));
        if p.sealed {
            let mut x = Maker::new(keys);
            let salt = x.start(p, known.names(), &[9; 64]).unwrap();
            return (Process::Sealed(x), salt);
        }
        let (x, salt) = Keygen::new(p, known.with(&keys), &[9; 96]).unwrap();
        (Process::Plain(x, keys), salt)
    }

    fn step(&mut self, b: &[u8]) -> Vec<u8> {
        match self {
            Process::Plain(x, keys) => x.step(keys, b).unwrap(),
            Process::Sealed(x) => x.step(b).unwrap(),
        }
    }
}

/// A run up to the reply with t. A cheater changes rho if the messages of a true run are given, and these stand in for
/// the holders that have no copy.
fn up_to_t(p: &Profile, good: &[usize], truth: Option<&Rounds>) -> (Rounds, Opened) {
    let keys = stores(p);
    let first = read(p, &keys[0], &BUILD);
    let mut host = Host::new(p, &first.terms, &first.name).unwrap();
    let (mut all, mut now): (Vec<_>, Vec<_>) = keys.iter().map(|k| Process::new(p, k)).unzip();
    let (mut sent, mut rho) = (Vec::new(), Vec::new());
    for step in 0..5 {
        sent.push(now.clone());
        let replies = host.round(&now).unwrap();
        let (plan, l) = host.layout();
        now = all.iter_mut().zip(&replies).map(|(x, r)| x.step(r)).collect();
        let place = plan.place_of_public(l.rho);
        if step == 3 && truth.is_some() {
            now[0][plan.sent_at(place, 0).start] ^= 1;
        }
        if step == 4 {
            rho = replies[0][plan.reply_at(place, 0)].to_vec();
        }
    }
    good.iter().for_each(|&j| now[j] = truth.unwrap()[5][j].clone());
    sent.push(now.clone());
    let at = host.layout().0.reply_at(host.layout().0.place_of_public(host.layout().1.t.1), 0);
    let t = host.round(&now).ok().map(|r| wire::take_residues(&r[0][at], 1536).unwrap());
    (sent, t.map(|t| (rho, t)))
}

#[test]
fn copies_do_not_open_t_on_a_false_rho() {
    for sealed in [false, true] {
        let p = form(Profile::row(Form::Exact, 2, 5, 3), sealed);
        let (truth, first) = up_to_t(&p, &[], None);
        let (whole, open) = (up_to_t(&p, &[], Some(&truth)).1, up_to_t(&p, &[3, 4], Some(&truth)).1);
        let (first, second) = (first.unwrap(), whole.clone().unwrap());
        // Two values of t on two matrices fix s_1.
        assert!(first.0 != second.0 && first.1.iter().zip(&second.1).any(|(a, b)| ring::sub(*a, *b) != 0));
        assert_eq!(open == whole, !sealed);
    }
}
