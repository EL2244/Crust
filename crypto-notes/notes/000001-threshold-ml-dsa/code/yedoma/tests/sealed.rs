//! The sealed form: signing, refusals, prices and changed messages.
mod common;

use common::keys::Record;
use common::replay::started;
use common::{Fail, OWNER, World, keys};
use harness::hostile::{Watch, campaign};
use harness::meter::Silence;
use harness::{Meter, seed::Seeds};
use seed_engine::Set;
use seed_engine::keys::Long;
use seed_engine::program::{Plan, members};
use seed_engine::sealed::{Process, load};
use yedoma::import::{keep, split, take};
use yedoma::items::{Named, New, Order};
use yedoma::key::Share;
use yedoma::keygen::{Host, Keygen};
use yedoma::layout::Layout;
use yedoma::profile::Profile;
use yedoma::rule::Limits;
use yedoma::sealed::Seals;
use yedoma::{Abort, Party};

#[global_allocator]
static WATCH: Watch = Watch;

fn named() -> Profile {
    Profile { n: 5, m: 4, t: 3, ..Profile::least(1) }
}

fn free() -> Profile {
    Profile { n: 5, m: 5, t: 4, flat: true, fixed: false, ..Profile::least(1) }
}

#[test]
fn all_forms_sign() {
    let flat = Profile { n: 4, m: 4, t: 4, flat: true, ..Profile::least(1) };
    let all = [Profile::least(1), Profile::least(4), named(), free(), flat, Profile::packed(1)];
    let lean = [1, 2].map(|f| Profile::packed(f).under(Seals::Lean));
    for (i, p) in all.map(|p| p.under(Seals::All)).into_iter().chain(lean).enumerate() {
        let (mut m, seeds) = (Meter::new(p.n), Seeds::Run(i as u64));
        let mut made = World::generated(&mut m, &p, Long::Aes, seeds).unwrap();
        made.sign(&mut m, b"", b"m", 6).unwrap();
        let mut dealt = World::dealt(&p, Long::Keccak, seeds);
        (dealt.coordinator.at_once, dealt.coordinator.ahead) = (3, true);
        dealt.sign(&mut m, b"", b"m", 6).unwrap();
    }
}

#[test]
fn profiles_name_the_form() {
    let (one, slots) = (Profile::least(1), Profile::packed(1));
    for (p, flags) in
        [(one.under(Seals::All), 9), (slots.under(Seals::All), 11), (slots.under(Seals::Lean), 27)]
    {
        assert!(p.encode()[6] == flags && Profile::decode(&p.encode()) == Ok(p));
        assert!(!Profile { approval: true, ..p }.valid());
    }
    assert!(!one.under(Seals::Lean).valid() && !slots.under(Seals::None).valid());
    assert!(!Profile { flat: false, ..slots.under(Seals::All) }.valid());
    assert!(!Profile { n: 5, ..slots.under(Seals::All) }.valid());
    for flags in [17, 33, 41] {
        let mut b = one.encode();
        b[6] = flags;
        assert_eq!(Profile::decode(&b), Err(Abort::Order));
    }
}

#[test]
fn profile_and_keys_have_one_form() {
    let (seeds, plain) = (Seeds::Run(0), Profile::least(1));
    let terms = common::terms(&plain, Long::Aes);
    let sets = [
        keys::set_up(&mut Meter::new(3), &terms, seeds),
        keys::set_up_sealed(&mut Meter::new(3), &terms, seeds),
    ];
    let (record, (pk, sk)) = (Record::run(3, seeds), common::stock_key(&[1; 32]));
    for (i, mut set) in sets.map(Result::unwrap).into_iter().enumerate() {
        for (k, p) in [plain, plain.under(Seals::All)].iter().enumerate() {
            let sealed = Keygen::sealed(p, (&mut set[0], None, &record.kems), &[1; 64]).is_ok();
            let own = Keygen::new(p, record.with(&set[0]), &[1; 64]).is_ok();
            assert_eq!([own, sealed], [i + k == 0, i + k == 2]);
            let names = (&record.kems[..], OWNER, &set[0].name);
            let dealt = split(p, &set[0].terms, names, &keep(&sk), &[2; 64]).unwrap();
            assert_eq!(take(p, (OWNER, &[]), record.with(&set[0]), &pk, &dealt[0]).is_ok(), i == k);
            // A share of this form, bound to these keys by a forger of the store.
            let mut b = World::dealt(&plain, Long::Aes, seeds).parties[0].secrets().0.encode();
            b[6] = p.encode()[6];
            let mut share = Share::decode(&b).unwrap();
            share.forge(&set[0]);
            assert_eq!(Party::new(share, started(&set[0])).is_ok(), i == k);
        }
    }
}

#[test]
fn sealed_keys_of_another_origin_are_refused() {
    let (seeds, p) = (Seeds::Run(0), Profile::least(1).under(Seals::All));
    let (terms, record) = (common::terms(&p, Long::Aes), Record::dealt(3, seeds));
    let sets = [
        keys::set_up_sealed(&mut Meter::new(3), &terms, seeds).unwrap(),
        keys::attached(record.deal(&terms, &[1; 64]), seeds),
    ];
    for (i, mut set) in sets.into_iter().enumerate() {
        for (k, dealer) in [None, record.dealer, Some(&[6; 32])].into_iter().enumerate() {
            assert_eq!(Keygen::sealed(&p, (&mut set[0], dealer, &record.kems), &[1; 64]).is_ok(), i == k);
        }
    }
}

/// On constant bytes, keys that one process reads again give new salts, and a new process gives the old ones.
#[test]
fn a_process_draws_each_salt_once() {
    let (p, seeds) = (Profile::least(1).under(Seals::All), Seeds::Run(0));
    let (w, record) = (World::dealt(&p, Long::Aes, seeds), Record::dealt(3, seeds));
    let (share, stored) = (w.parties[0].secrets().0.encode(), w.parties[0].secrets().1.encode());
    let salts = |process: &mut Process| {
        let (one, mut two) = (load(&stored, process).unwrap(), load(&stored, process).unwrap());
        let mut party = Party::new(Share::decode(&share).unwrap(), one).unwrap();
        [
            party.salt(&[0; 64], &[]).unwrap(),
            party.salt(&[0; 64], &[]).unwrap(),
            Keygen::sealed(&p, (&mut two, record.dealer, &record.kems), &[0; 64]).unwrap().1,
        ]
    };
    let mut process = Process::new(&keys::BUILD);
    let (first, again) = (salts(&mut process), salts(&mut process));
    assert!(first[0] != first[1] && (0..3).all(|i| first[i] != again[i]));
    assert_eq!(first, salts(&mut Process::new(&keys::BUILD)));
}

/// A batch of 30 attempts on new parts.
fn batch(p: &Profile, online: Set) -> Plan {
    let new: Vec<_> =
        (0..30).map(|i| New { turn: 0, slot: (p.f > 3) as usize * p.bit_slot(i, 30) }).collect();
    let attempts = (0..30).map(|i| [Named::New(i), Named::New(i)]).collect();
    let order = Order { online, kept: new.clone(), fresh: new, attempts, gates: 2 };
    Layout::new(p, &common::terms(p, Long::Aes), (1 << p.m) - 1, &order, &[], 0).unwrap().1
}

fn sealed_rounds(plan: &Plan) -> usize {
    (1..=plan.rounds()).filter(|&r| plan.sealers(r).0 != 0).count()
}

fn most_sent(plan: &Plan) -> usize {
    let sent = |j| (1..=plan.rounds()).map(|r| plan.sent(r, j)).sum();
    plan.targets().into_iter().map(sent).max().unwrap()
}

#[test]
fn guards_follow_the_online_set() {
    assert_eq!(batch(&named().under(Seals::All), 0b1101).guards(), 0b1101);
    assert_eq!(batch(&free().under(Seals::All), 0).guards(), 31);
    assert_eq!(batch(&Profile::least(2), 0).guards(), 0);
}

/// Join takes the guards that the caller admits, or all holders.
#[test]
fn the_caller_picks_the_guards() {
    let (spare, four) = (Profile { n: 6, ..free() }, Profile { n: 4, ..Profile::least(1) });
    let whole = Profile { m: 4, t: 3, ..four };
    for (p, guards) in [(named(), 0b111), (four, 0b111), (whole, 0b111), (spare, 31), (free(), 0)] {
        for (seals, sets) in
            [(Seals::All, [0b1011, 0b1101]), (Seals::All, [0b1011, guards]), (Seals::None, [0, 0])]
        {
            let mut w = World::dealt(&p.under(seals), Long::Aes, Seeds::Run(0));
            w.ideal = Some(Default::default());
            w.parties[1].admit_guards(&sets);
            let refused = seals == Seals::All && guards != 0 && sets[1] != guards;
            let want = refused.then_some(Fail::Party(1, Silence::Aborted(Abort::Order)));
            assert_eq!(w.batch(&mut Meter::new(p.n), 2).err(), want);
        }
    }
}

/// Rounds stay. The sealed rounds of a batch, and the bytes that the busiest party adds.
#[test]
fn prices_hold() {
    let all = [1, 2, 4, 8].map(|f| Profile::least(f).under(Seals::All));
    let slots = [1, 2, 4].map(|f| [Seals::All, Seals::Lean].map(|s| Profile::packed(f).under(s))).concat();
    let mut seen = Vec::new();
    for p in all.into_iter().chain(slots) {
        let plain = Profile { seals: Seals::None, approval: p.slots > 1, ..p };
        let (one, two) = (batch(&plain, 0), batch(&p, 0));
        assert_eq!(one.rounds(), two.rounds());
        seen.push((sealed_rounds(&two), most_sent(&two) - most_sent(&one)));
    }
    assert_eq!(seen[..4], [(17, 864), (13, 1700), (11, 3175), (7, 5008)]);
    assert_eq!(seen[4..], [(117, 11232), (3, 192), (120, 23040), (3, 416), (140, 53787), (3, 1179)]);
}

/// Under lean seals rho lies on a panel under a seal, and the coins of the link go whole from all.
#[test]
fn lean_programs_pack_no_coin() {
    let p = Profile::packed(2).under(Seals::Lean);
    let mut host = Host::new(&p, &common::terms(&p, Long::Aes), &[0; 64]).unwrap();
    host.round(&vec![vec![0; 64]; 7]).unwrap();
    let (plan, layout) = host.layout();
    assert_eq!(plan.guards(), 127);
    let find = |plan: &Plan, at| plan.places(plan.round(at)).into_iter().find(|x| x.0 == at).unwrap();
    let rho = find(plan, plan.place_of_public(layout.rho));
    assert!(rho.1 == 7 && !rho.2 && plan.sealers(plan.round(rho.0)).0 & 7 == 7);
    for plan in [plan, &batch(&p, 0)] {
        assert!(plan.coins().iter().all(|&coin| find(plan, coin) == (coin, 127, false)));
    }
}

/// All online parties seal Low and have spent the gate after its round. A free profile needs no seal there.
#[test]
fn the_gate_is_spent_with_the_tags_on_low() {
    let fixed = Profile { n: 7, m: 7, t: 7, flat: true, ..Profile::least(2) };
    for (p, sealers) in [(fixed, 127), (free(), 0)] {
        let mut w = World::ready(&p.under(Seals::All), 0, Limits::ALL);
        let ask = w.pick(0, 0, 55, |e| matches!(e, common::standard::End::Signed(_))).1;
        let (before, online) = (w.parties[0].held()[1], members(ask.online));
        let seen = w.run(&common::hand::Ask { rounds: 6, ..ask }, Limits::ALL, &mut |_, _, _| {});
        assert_eq!(seen.relay.unwrap().plan().sealers(6).0, sealers);
        w.parties.iter_mut().for_each(Party::withdraw);
        assert!(online.iter().all(|&j| w.parties[j].held()[1] == before - 1));
    }
}

#[test]
fn changed_messages_cause_no_fault() {
    let flat = Profile { n: 4, m: 4, t: 4, flat: true, ..Profile::least(1) };
    let all = [Profile::least(1), named(), free(), flat].map(|p| p.under(Seals::All));
    for (i, p) in all.into_iter().chain([Profile::packed(1).under(Seals::Lean)]).enumerate() {
        let run = |m: &mut Meter, seeds| {
            let mut w = World::dealt(&p, Long::Aes, seeds);
            w.ideal = (i > 0).then(Default::default);
            w.sign(m, b"", b"m", 4).map(|_| ())
        };
        campaign(|| Meter::new(p.n), run).assert_clean();
    }
}

#[test]
fn changed_messages_in_key_generation_cause_no_fault() {
    for p in [Profile::least(1).under(Seals::All), Profile::packed(1).under(Seals::Lean)] {
        let run = |m: &mut Meter, seeds| World::generated(m, &p, Long::Aes, seeds).map(|_| ());
        campaign(|| Meter::new(p.n), run).assert_clean();
    }
}
