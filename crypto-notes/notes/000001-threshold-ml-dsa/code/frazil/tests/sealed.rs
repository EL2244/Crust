//! The sealed form: profiles, keys, guards, named signers and tags.
mod common;

use common::play::Play;
use common::{World, keys, listed, schedule, set_up};
use frazil::Abort::{self, Malformed, Order, Used};
use frazil::batch::Layout;
use frazil::coordinator::xor;
use frazil::items::Order as Body;
use frazil::key::{GROUP_BYTES, Share};
use frazil::keygen::{Host, Keygen};
use frazil::profile::{Form, Profile};
use frazil::sealed::Guards::{self, All, Signers};
use frazil::sources::{self, Want};
use frazil::{Coordinator, Party, lab, rule};
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::hash;
use seed_engine::k::K;
use seed_engine::keys::{Long, Terms, deal};
use seed_engine::large::Six;
use seed_engine::name::Request;
use seed_engine::program::{Plan, members};
use seed_engine::sealed::{Process, attach, load};

const FORMS: [Form; 2] = [Form::Three, Form::Two];

fn row(form: Form, (t, n, f): (usize, usize, usize), guards: Guards) -> Profile {
    Profile::row(form, t, n, f).unwrap().with_guards(guards)
}

#[test]
fn profiles_name_the_guards() {
    for (form, guards, first) in [(Form::Three, All, 35), (Form::Two, All, 34), (Form::Two, Signers(0), 98)] {
        let p = row(form, (5, 7, 2), guards);
        assert!(p.valid() && p.encode() == [first, 5, 7, 2, 1] && Profile::decode(&p.encode()) == Some(p));
        let late = p.with_late_approval(true);
        assert!(late.encode()[0] == first + 16 && Profile::decode(&late.encode()) == Some(late));
        assert!(!Profile { level: 0, ..p }.valid());
    }
    let taken: Vec<u8> = (32..=255).filter(|&b| Profile::decode(&[b, 3, 4, 1, 1]).is_some()).collect();
    assert_eq!(taken, [34, 35, 50, 51, 98, 99, 114, 115]);
    assert!(Profile::decode(&[35, 3, 4, 1]).is_none() && Profile::decode(&[35, 3, 4, 1, 2]).is_none());
    // Rows on coverings and rows that fold on slots, and named signers with no spare holder.
    for size in [(7, 9, 3), (5, 9, 3), (5, 6, 2), (17, 19, 8)] {
        assert!(row(Form::Three, size, Guards::None).valid() && !row(Form::Three, size, All).valid());
    }
    assert!(row(Form::Two, (3, 3, 1), All).valid() && !row(Form::Two, (3, 3, 1), Signers(0)).valid());
    let named = |s| row(Form::Two, (3, 4, 1), Signers(s));
    assert!(named(0b1101).valid() && named(0b1101).encode() == named(0).encode());
    assert!(!named(0b1100).valid() && !named(0b1111).valid() && !named(0b10011).valid());
}

#[test]
fn keys_and_profiles_are_both_sealed_or_both_plain() {
    let (plain, seeds) = (row(Form::Three, (3, 4, 1), Guards::None), Seeds::Run(1));
    let (p, named) = (plain.with_guards(All), plain.with_guards(Signers(7)));
    let ((mut open, kems), mut shut) = (listed(&plain, Long::Aes, seeds), set_up(&p, Long::Aes, seeds));
    assert!(Keygen::new(&plain, &open[0], &kems, &[0; 64]).is_ok());
    assert!(Keygen::sealed(&p, &mut shut[0], &kems, &[0; 64]).is_ok());
    let refused = [
        Keygen::new(&p, &open[0], &kems, &[0; 64]).err(),
        Keygen::new(&plain, &shut[0], &kems, &[0; 64]).err(),
        Keygen::sealed(&p, &mut open[0], &kems, &[0; 64]).err(),
        Keygen::sealed(&plain, &mut shut[0], &kems, &[0; 64]).err(),
        Keygen::sealed(&named, &mut shut[0], &kems, &[0; 64]).err(),
        Keygen::sealed(&row(Form::Three, (3, 3, 1), All), &mut shut[0], &kems, &[0; 64]).err(),
        Keygen::sealed(&p, &mut shut[0], &keys::kems(4, Seeds::Run(2)), &[0; 64]).err(),
    ];
    assert_eq!(refused, [Some(Order); 7]);
    #[cfg(feature = "inner")]
    assert!(Keygen::firm(&open[0], &[0; 64]).is_ok() && Keygen::firm(&shut[0], &[0; 64]).is_err());
    for (p, keys, fits) in [(p, &shut, true), (plain, &shut, false), (p, &open, false), (plain, &open, true)]
    {
        let share = lab::deal(&p, keys, &[1; 64]).0.remove(0);
        assert_eq!(share.report(&keys[0]).is_some(), fits);
        assert_eq!(Party::new(share, keys::again(&keys[0])).is_ok(), fits);
    }
    // A plain share in the shape of a sealed one.
    let (mut b, at) = (lab::deal(&plain, &shut, &[1; 64]).0[0].encode().to_vec(), GROUP_BYTES);
    b[at + 1..at + 33].fill(0);
    let bound = hash::digest("frazil/keys", &[&b[..at + 33], &b[at + 97..], &shut[0].digest()[..]]);
    b[at + 33..at + 97].copy_from_slice(&bound);
    assert!(!Share::decode(&b).unwrap().fits(&shut[0]));
    // Dealt keys make no key, and a share fits one lasting key alone.
    let dealt = |lasting: u8| {
        let all = deal(&shut[0].terms, &[5; 64], &[1; 64]).unwrap().into_iter();
        all.map(|k| attach(k, &[lasting; 32], &mut Process::new(&keys::BUILD)).unwrap()).collect::<Vec<_>>()
    };
    assert_eq!(Keygen::sealed(&p, &mut dealt(1)[0], &kems, &[0; 64]).err(), Some(Order));
    let share = lab::deal(&p, &dealt(1), &[1; 64]).0.remove(0);
    assert!(share.fits(&dealt(1)[0]) && !share.fits(&dealt(2)[0]));
}

/// Holder 0 is handed the same store under another build, or another store under the same name, at one call, which
/// refuses it. The last call tests the store alone.
#[test]
fn key_generation_keeps_its_print_and_reads_no_later_bytes() {
    let (p, seeds) = (row(Form::Two, (3, 3, 1), All), Seeds::Run(2));
    let (stored, kems) = listed(&p, Long::Aes, seeds);
    let run = |at: usize, last: u8, store: bool| {
        let mut keys: Vec<_> = stored.iter().map(keys::again).collect();
        let build = load(&keys[0].encode(), &mut Process::new(&[8; 64])).unwrap();
        let other = if store { keys::second_store(&keys[0]) } else { build };
        let mut host = Host::new(&p, &keys[0].terms, &keys[0].name).unwrap();
        let start = |k| Keygen::sealed(&p, k, &kems, &[3; 64]).unwrap();
        let (mut parties, mut sent): (Vec<_>, Vec<_>) = keys.iter_mut().map(start).unzip();
        for call in 0.. {
            let (replies, own) = (host.round(&sent).unwrap(), if call == at { &other } else { &keys[0] });
            if parties[0].waits_for_verdict() {
                return (call, parties.remove(0).finish(own, &replies[0], &[last; 32]).map(|s| s.encode()));
            }
            for j in 0..3 {
                match parties[j].step(if j == 0 { own } else { &keys[j] }, &replies[j]) {
                    Ok(out) => sent[j] = out,
                    Err(why) => return (call, Err(why)),
                }
            }
        }
        unreachable!()
    };
    let (end, share) = run(usize::MAX, 0, true);
    assert!(share.is_ok() && share == run(usize::MAX, 1, true).1);
    assert!([0, 1, 7].iter().all(|&at| run(at, 0, false) == (at, Err(Order))));
    assert!([0, 1, 7, end].iter().all(|&at| run(at, 0, true) == (at, Err(Order))));
}

fn sealed_rounds(plan: &Plan) -> Vec<usize> {
    (1..=plan.rounds()).filter(|&r| plan.sealers(r).0 != 0).collect()
}

#[test]
fn rounds_are_sealed_where_the_proof_counts_them() {
    for (form, size) in
        FORMS.into_iter().flat_map(|x| [(3, 3, 1), (5, 5, 2), (3, 4, 1), (5, 7, 2)].map(|s| (x, s)))
    {
        for guards in [All, Signers(0b111011)].map(|g| row(form, size, g)).into_iter().filter(Profile::valid)
        {
            let terms =
                Terms { n: size.1, f: size.2, holders: [7; 64], long: Long::Aes, slots: guards.slots };
            let want = if guards.guards == All { guards.all() } else { 0b111011 };
            for (short, count) in [(false, 59), (true, 12)] {
                let order =
                    Body { attempts: 6, kits: 6 * (form == Form::Three) as usize, coins: 1, short, turn: 0 };
                let plan = Layout::new(&guards, &terms, &order, 0).unwrap().1;
                assert!(plan.guards() == want && plan.parties().narrow == want);
                let rounds = if guards.slots > 1 { (2..count + 2).collect() } else { Vec::new() };
                assert_eq!(sealed_rounds(&plan), rounds);
            }
            let mut host = Host::new(&guards.with_guards(All), &terms, &[0; 64]).unwrap();
            host.round(&vec![vec![0; 64]; size.1]).unwrap();
            let rounds: &[usize] = if guards.slots > 1 { &[2, 3, 15] } else { &[3, 15] };
            assert!(host.layout().0.guards() == guards.all() && sealed_rounds(host.layout().0) == rounds);
        }
    }
}

#[test]
fn sealed_keys_sign() {
    for (form, size) in
        FORMS.into_iter().flat_map(|x| [(3, 3, 1), (5, 5, 2), (3, 4, 1), (7, 10, 3)].map(|s| (x, s)))
    {
        for p in [All, Signers(0)].map(|g| row(form, size, g)).into_iter().filter(Profile::valid) {
            let (p, mut m) = (p.with_late_approval(p.n == 4), Meter::new(p.n));
            let mut w = World::with_no_dealer(&mut m, &p, Long::Aes, Seeds::Run(3)).small(6);
            (0..4).for_each(|i| drop(w.sign(&mut m, w.signers(i), b"", b"m").unwrap()));
        }
    }
}

/// Two sets of signers, each with a stock and a coordinator of its own.
#[test]
fn items_serve_the_signers_that_their_batch_names() {
    for (form, rules) in FORMS.into_iter().flat_map(|x| [(x, 0), (x, rule::NAMED)]) {
        let (p, mut m, seeds) = (row(form, (3, 4, 1), Signers(0)), Meter::new(4), Seeds::Run(4));
        let keys = set_up(&p, Long::Aes, seeds);
        let mut w = World::of(lab::deal(&p, &keys, &[1; 64]).0, keys, seeds, (rules, 0)).small(24);
        (w.short, w.all_keep) = (true, rules != 0);
        w.fill(&mut m).unwrap();
        assert_eq!(w.parties[0].held() == [0; 4], rules == 0);
        let mut first = w.serve(0b0111, rules);
        w.fill(&mut m).unwrap();
        w.sign(&mut m, 0b0111, b"", b"m").unwrap();
        assert_eq!(w.coordinator.begin(0b1110, b"", b"m").err(), (rules == 0).then_some(Order));
        w.coordinator.abandon();
        let owed = w.coordinator.ask();
        (0..3).for_each(|j| drop(w.parties[j].sign(None, &owed[j]).unwrap()));
        assert!(Play::fresh(&mut w, 0b0111, b"m", 1).hand(&mut w, 1).is_ok());
        // A list of the second set takes its coin, an attempt or a kit from the stock of the first.
        for kind in 0..3 {
            let mut x = Play::fresh(&mut w, 0b0111, b"m", 1);
            let other = first.draw(if form == Form::Two && kind == 1 { 0 } else { kind });
            let (coin, (attempt, kit)) = (if kind == 2 { other } else { x.coin }, x.positions[0]);
            let pair = [(other, kit), (attempt, other), (attempt, kit)][kind];
            let pair = if form == Form::Two && kind < 2 { (other, other) } else { pair };
            x.out = frazil::coordinator::list_entry(&p, 0b0111, &coin, &[pair]);
            let before = w.parties[1].held();
            assert_eq!(x.hand(&mut w, 1).err(), (rules == 0).then_some(Used));
            assert_eq!(w.parties[1].held() == before, rules == 0);
        }
        (w.coordinator, w.named) = (first, 0b1110);
        assert!(rules != 0 || w.sign(&mut m, 0b1110, b"", b"m").is_ok());
    }
}

#[test]
fn requests_name_their_signers() {
    let (p, seeds) = (row(Form::Three, (3, 4, 1), Signers(0)), Seeds::Run(5));
    let mut w = World::dealt(&p, Long::Aes, seeds);
    let (group, order) = (w.parties[0].group().clone(), w.coordinator.order(2, true));
    let salts: Vec<_> = w.parties.iter_mut().map(|x| x.salt(&[1; 64], &[]).unwrap()).collect();
    let request = Request::decode(&w.coordinator.request(&order, &salts).unwrap()).unwrap();
    assert!(request.body == [&order.encode()[..], &[0b1110, 0, 0, 0]].concat());
    let tails: [(&[u8], Abort); 6] = [
        (&[], Malformed),
        (&[7, 0, 0], Malformed),
        (&[7, 0, 0, 0, 0], Malformed),
        (&[0, 0, 0, 0], Order),
        (&[15, 0, 0, 0], Order),
        (&[3, 0, 0, 1], Order),
    ];
    // A set of another size, or with a number that is no holder, is refused also if the caller admits it.
    w.parties[1].admit(&[0b1110, 15, 0x0100_0003]);
    for (tail, why) in tails {
        let other = Request { body: [&order.encode(), tail].concat(), ..request.clone() };
        assert_eq!(w.parties[1].join(&other.encode()), Err(why));
    }
    // A set of T holders that the caller has not admitted, with the rule and without it.
    let other = Request { body: [&order.encode()[..], &[7, 0, 0, 0]].concat(), ..request.clone() };
    assert_eq!(w.parties[1].join(&other.encode()), Err(Order));
    w.parties[2].leave_out((rule::ADMITTED, 0));
    w.parties[3].admit(&[0b1110, 7]);
    assert!(w.parties[2].join(&other.encode()).is_ok() && w.parties[3].join(&other.encode()).is_ok());
    w.parties[0].admit(&[]);
    assert_eq!(w.parties[0].join(&request.encode()), Err(Order));
    assert!(w.parties[1].join(&request.encode()).is_ok());
    // A coordinator with no set makes no request, and only such a key takes a set.
    let mut bare = Coordinator::new(&group, &w.terms, schedule(&p)).unwrap();
    assert_eq!(bare.request(&order, &salts), Err(Order));
    let named = |g, s| Coordinator::for_named(g, &w.terms, schedule(&p), s).err();
    assert_eq!(
        [0b1011, 0, 0b11, 0b11001].map(|s| named(&group, s)),
        [None, Some(Order), Some(Order), Some(Order)]
    );
    let mut free = World::dealt(&p.with_guards(All), Long::Aes, seeds);
    assert_eq!(named(free.parties[0].group(), 0b1011), Some(Order));
    let salts: Vec<_> = free.parties.iter_mut().map(|x| x.salt(&[1; 64], &[]).unwrap()).collect();
    let mut request = Request::decode(&free.coordinator.request(&order, &salts).unwrap()).unwrap();
    request.body.extend([7, 0, 0, 0]);
    assert_eq!(free.parties[1].join(&request.encode()), Err(Malformed));
}

/// One process never repeats a salt, a second one on its store does, and another share or build does not.
#[test]
fn salts_read_count_share_and_build() {
    let (p, seeds) = (row(Form::Three, (3, 3, 1), All), Seeds::Run(6));
    let keys = set_up(&p, Long::Aes, seeds);
    let salts = |key: u8, build: u8| {
        let own = load(&keys[0].encode(), &mut Process::new(&[build; 64])).unwrap();
        let mut party = Party::new(lab::deal(&p, &keys, &[key; 64]).0.remove(0), own).unwrap();
        [0, 1].map(|_| party.salt(&[1; 64], &[]).unwrap())
    };
    let [a, b] = salts(1, 1);
    assert!(a != b && salts(1, 1) == [a.clone(), b] && salts(2, 1)[0] != a && salts(1, 2)[0] != a);
    // The same group with one other point, bound to the keys by a forger of the store.
    let share = lab::deal(&p, &keys, &[1; 64]).0.remove(0);
    let (mut b, at) = (share.encode().to_vec(), GROUP_BYTES);
    b[at + 97] ^= 1;
    let bound = hash::digest("frazil/keys", &[&b[..at + 33], &b[at + 97..], &keys[0].digest()[..]]);
    b[at + 33..at + 97].copy_from_slice(&bound);
    let own = load(&keys[0].encode(), &mut Process::new(&[1; 64])).unwrap();
    assert!(Party::new(Share::decode(&b).unwrap(), own).unwrap().salt(&[1; 64], &[]).unwrap() != a);
    // A share with bytes in the place of the own key, bound in the same way.
    b[at + 1] = 1;
    let bound = hash::digest("frazil/keys", &[&b[..at + 33], &b[at + 97..], &keys[0].digest()[..]]);
    b[at + 33..at + 97].copy_from_slice(&bound);
    assert!(!Share::decode(&b).unwrap().fits(&keys[0]));
}

/// On constant bytes a process that reads its store again draws new salts, and a new process draws the old ones.
#[test]
fn a_process_counts_over_all_that_it_loads() {
    let (p, seeds) = (row(Form::Two, (3, 4, 1), All), Seeds::Run(8));
    let (keys, kems) = listed(&p, Long::Aes, seeds);
    let salts = |process: &mut Process| {
        let (share, stored) = (lab::deal(&p, &keys, &[1; 64]).0.remove(0), keys[0].encode());
        let mut party = Party::new(share, load(&stored, process).unwrap()).unwrap();
        let run = Keygen::sealed(&p, &mut load(&stored, process).unwrap(), &kems, &[1; 64]).unwrap().1;
        [party.salt(&[1; 64], &[]).unwrap(), run]
    };
    let mut process = Process::new(&keys::BUILD);
    let (first, second) = (salts(&mut process), salts(&mut process));
    assert!(
        first[0] != second[0] && first[1] != second[1] && first == salts(&mut Process::new(&keys::BUILD))
    );
}

/// Tags, chains and locks once more, from the text.
#[test]
fn keys_of_the_coin_follow_their_definition() {
    for form in FORMS {
        let mut w = World::ideal(&row(form, (3, 4, 1), All), Seeds::Run(7), 0).small(12);
        w.fill(&mut Meter::new(4)).unwrap();
        if form == Form::Three {
            w.coordinator.draw(1);
        }
        let (signers, rid) = (0b1101, w.seeds.get::<64>("rid", 0, 1));
        let mut x = loop {
            let mut x = Play::fresh(&mut w, signers, b"m", 1);
            x.round(&mut w).unwrap();
            x.go(&mut w, 1).unwrap();
            if form == Form::Three {
                x.go(&mut w, 0).unwrap();
            }
            if x.passed().is_some() {
                break x;
            }
        };
        let answers: Vec<_> = x.answers.iter_mut().map(|a| a.take().unwrap()).collect();
        for (rank, l) in members(signers).into_iter().enumerate() {
            let ((share, keys, layer), mut key) = (w.parties[l].secrets(), Vec::new());
            let want = Want { block: sources::coin_key(x.coin.index, l), slot: 0, owner: 1 << l };
            let tag = |j: usize| {
                hash::short(&layer[j], "frazil/seal", &[&share.group().kid, &x.d, &[j as u8, l as u8]])
            };
            let own = sources::expand(keys, &rid, &[want], &[]).own_k[0];
            members(signers & !(1 << l))
                .into_iter()
                .fold(own, |s, j| s.plus(&K::decode(&tag(j))))
                .encode(&mut key);
            assert!(xor(&answers, 32 * rank, 32) == key);
            // The play has opened this body, so its chain and its lock are those of the signer.
            let (kit, accept, mut lock, mut want) =
                (x.positions[0].1, &x.opened[0].0[1][rank], [0; 99], [0; 99]);
            let parts: [&[u8]; 5] = [&x.d, &[0, l as u8], &kit.batch, &[kit.index as u8, 0], accept];
            hash::oracle("frazil/lock", &parts).squeeze(&mut want);
            x.lock(&w, &x.d, (0, l), accept, &mut lock);
            let mut chain = hash::digest("frazil/chain", &[&x.d, &[l as u8], &key]);
            if form == Form::Three && rank <= w.p.late() {
                let (at, mut kept) = (32 * w.p.t + Six::BYTES * rank, Vec::new());
                let part = |a: &Vec<u8>| Six::decode(&a[at..at + Six::BYTES]).unwrap();
                answers.iter().fold(Six::default(), |s, a| s.plus(&part(a))).encode(&mut kept);
                chain = hash::digest("frazil/keeper", &[&chain, &kept]);
            }
            // Behind a pass the play moves its chain on by the accept key.
            assert!(lock == want && x.chains[rank] == hash::digest("frazil/reject", &[&chain, accept]));
        }
    }
}
