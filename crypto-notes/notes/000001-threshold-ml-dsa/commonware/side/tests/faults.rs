//! Silent, lying and restarting members, and coordinators that a test plays by hand.
#![allow(clippy::type_complexity)]

mod common;

use chain_core::{Digest, committee::Committee};
use chain_side::card::{self, Terms, on_header};
use chain_side::nilas::{Lead, Nilas, Setup, vouch_in};
use chain_side::signer::{Ask, Job, Progress, Root, Said, Seed, Short, Step, Upkeep, Voter};
use chain_side::wire::{Form, Message};
use chain_side::{Config, Out, Rooting, least_signers, mocks::IdealRoot};
use common::{Fault, World, child};
use rand::{SeedableRng, rngs::StdRng};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::{cell::RefCell, collections::BTreeMap, rc::Rc};

/// The greatest wait for a covering signature over these heights.
fn worst(world: &World, from: u64, to: u64) -> u64 {
    world.covered(from, to).into_iter().map(|lag| lag.expect("each height is covered")).max().unwrap()
}

/// The share of these heights that honest coordinators signed, among those that are theirs.
fn own(world: &World, from: u64, to: u64) -> f64 {
    let first = world.first();
    let honest = |h: &u64| !world.faults.contains_key(&card::coordinator(world.n, *h));
    let theirs: Vec<u64> = (from..=to).filter(honest).collect();
    theirs.iter().filter(|h| first.contains_key(h)).count() as f64 / theirs.len() as f64
}

fn with(n: usize, config: Config, faulty: &[usize], fault: impl Fn() -> Fault) -> World {
    let mut world = <World>::plain(n, config, 5);
    world.faults = faulty.iter().map(|i| (*i, fault())).collect();
    world
}

#[test]
fn f_silent_members_delay_signatures_by_their_slots() {
    for faulty in [[0, 1, 2], [1, 4, 7]] {
        let mut world = with(10, Config::default(), &faulty, || Box::new(|_, _, _| None));
        world.run(60);
        world.wait(500);
        world.assert_true();
        assert_eq!(own(&world, 20, 60), 1.0);
        assert!(worst(&world, 20, 57) <= 3 * 130 + 150);
    }
}

#[test]
fn a_set_of_a_whole_quorum_also_serves_beside_f_silent_members() {
    let config = Config { signers: chain_side::Signers::Quorum, ..Config::default() };
    let mut world = with(10, config, &[1, 4, 7], || Box::new(|_, _, _| None));
    world.run(60);
    world.wait(500);
    assert_eq!(own(&world, 30, 60), 1.0);
}

/// Member 3 is silent, and one reply of member 1 to a Reveal or an Answer of member 0 is lost.
#[test]
fn one_lost_reply_does_not_stop_a_coordinator() {
    for reveal in [true, false] {
        let config = Config { signers: chain_side::Signers::Quorum, ..Config::default() };
        let mut world = with(4, config, &[3], || Box::new(|_, _, _| None));
        let mut lost = false;
        let lose = move |now, to, message: Message| match &message {
            Message::Reply { round: 1.., vouch: None, body, .. }
                if now > 2000
                    && to == 0
                    && (body.len() == 48) == reveal
                    && !std::mem::replace(&mut lost, true) =>
            {
                None
            }
            _ => Some(message),
        };
        world.faults.insert(1, Box::new(lose));
        world.run(100);
        world.wait(500);
        assert_eq!(own(&world, 40, 100), 1.0);
    }
}

/// Members that behave until a key stands and then fall silent one at a time.
#[test]
fn members_that_stop_one_by_one_cost_f_keys_at_most() {
    let mut world = <World>::plain(10, Config::default(), 6);
    for (k, i) in [1u64, 4, 7].into_iter().enumerate() {
        let stop = 2000 + 3000 * k as u64;
        world.faults.insert(i as usize, Box::new(move |now, _, message| (now < stop).then_some(message)));
    }
    world.run(120);
    world.wait(500);
    assert!(worst(&world, 10, 117) <= 1500, "{}", worst(&world, 10, 117));
    assert_eq!(own(&world, 90, 120), 1.0);
    assert!(world.keys() <= 10 + 7 * 3);
}

/// Changes up to 40 bytes, and reverses the vouch, of each reply that `which` picks by its length or vouch.
fn spoil(which: fn(usize, bool) -> bool) -> Fault {
    Box::new(move |_, _, message| match message {
        Message::Reply { serial, round, vouch, mut body } if which(body.len(), vouch.is_some()) => {
            let vouch = vouch.map(|v| v.into_iter().rev().collect());
            body.iter_mut().take(40).for_each(|byte| *byte ^= 0x55);
            Some(Message::Reply { serial, round, vouch, body })
        }
        message => Some(message),
    })
}

#[test]
fn false_replies_bar_their_senders() {
    let offer = |len: usize, _| len == 4480;
    let opening = |len: usize, _| len == 48;
    let vouch = |_, vouch| vouch;
    let response = |len: usize, _| len > 4480;
    let cut = |keep: usize| -> Fault {
        Box::new(move |_, _, message| match message {
            Message::Reply { serial, round, vouch, mut body } if round > 0 && body.len() > keep => {
                body.truncate(if body.len() > 4480 { 2880 } else { keep });
                Some(Message::Reply { serial, round, vouch, body })
            }
            message => Some(message),
        })
    };
    let spoilt = [offer as fn(usize, bool) -> bool, opening, vouch, response];
    for k in 0..6 {
        let fault = || if k < 4 { spoil(spoilt[k]) } else { cut([48, 4480][k - 4]) };
        let mut world = with(10, Config::default(), &[1, 4, 7], fault);
        world.run(60);
        world.wait(500);
        world.assert_true();
        assert_eq!(own(&world, 30, 60), 1.0);
        assert!(world.keys() <= 10 + 7 * 3);
        // A member whose offer was altered refuses to open it, which draws a strike and no bar. All other faults bar.
        assert_eq!(world.nodes.iter().flatten().any(|node| !node.barred().is_empty()), k > 0);
    }
}

#[test]
fn false_direct_openings_cost_a_delay_and_no_key() {
    let lie = || -> Fault {
        Box::new(|_, _, message| match message {
            Message::Opening { coordinator, round, .. } => {
                Some(Message::Opening { coordinator, round, body: vec![1; 48] })
            }
            message => Some(message),
        })
    };
    let mut world = with(10, Config::default(), &[1, 4, 7], lie);
    world.wait(500);
    world.run(40);
    world.wait(800);
    assert_eq!(world.first().len(), 40);
    assert_eq!(world.keys(), 10);
}

#[test]
fn restarts_cost_the_keys_of_the_member() {
    let mut world = <World>::plain(7, Config::default(), 7);
    world.run(20);
    world.restart(3);
    world.run(30);
    world.wait(500);
    assert!(worst(&world, 5, 50) <= 900, "{}", worst(&world, 5, 50));
    assert_eq!(own(&world, 35, 50), 1.0);
    assert!(world.keys() <= 7 + least_signers(7));
}

#[test]
fn members_that_see_finality_late_hold_the_request() {
    let mut world = <World>::plain(7, Config::default(), 8);
    world.lag = vec![0, 0, 200, 0, 0, 200, 0];
    world.wait(500);
    world.run(28);
    world.wait(800);
    assert_eq!(world.first().len(), 28);
    assert_eq!(world.keys(), 7);
}

#[test]
fn the_root_passes_silent_coordinators_and_members() {
    let config = Config { slots: 8, window: 10, root_wait: 300, ..Config::default() };
    let mut world = <World>::rooted(7, config, 9);
    world.faults = [0, 1].into_iter().map(|i| (i, Box::new(|_, _, _| None) as Fault)).collect();
    world.run(50);
    world.wait(500);
    for (height, signed) in world.first().range(40..50) {
        assert!(world.cards.contains_key(&(signed.card, Form::Rooted)), "height {height}");
    }
}

/// Member 0 as a corrupt coordinator with a key among members 0, 1 and 2 of 7.
struct Puppet {
    world: World,
    short: Nilas,
    run: <Nilas as Short>::Run,
    round: u64,
}

impl Puppet {
    fn new() -> Self {
        Self::with(false)
    }

    fn with(direct: bool) -> Self {
        let mut world = <World>::plain(7, Config { direct, ..Config::default() }, 10);
        world.nodes[0] = None;
        let committee = world.parties[0].voters().committee();
        let short = Nilas::new(&Setup::new([1; 32], &[1; 64]), committee, &world.domain(), 3).unwrap();
        let run = short.offer(0, &[2; 64]).0;
        Self { world, short, run, round: 0 }
    }

    /// Sends a message to members 1 and 2, and gives their replies if both reply.
    fn ask(&mut self, message: Message) -> Option<Vec<Vec<u8>>> {
        self.world.inbox.clear();
        (1..3).for_each(|to| self.world.inject(0, to, &message));
        self.world.wait(110);
        let reply = |from: usize| {
            self.world.inbox.iter().find_map(|(sender, message)| match message {
                Message::Reply { body, .. } if *sender == from => Some(body.clone()),
                _ => None,
            })
        };
        Some(vec![reply(1)?, reply(2)?])
    }

    /// One round, with the puppet's own reply first.
    fn round(&mut self, lead: &mut Lead, height: u64, body: Vec<u8>) -> Option<Step> {
        self.round += 1;
        let others =
            self.ask(Message::Request { serial: 9, round: self.round, height, body: body.clone() })?;
        let own = self.short.serve(&mut self.run, &body, &[self.round as u8; 64])?;
        Some(self.short.step(lead, &[vec![own], others].concat()))
    }

    fn key(&mut self, terms: Terms) -> Option<Lead> {
        let (run, own) = self.short.offer(0, &[3; 64]);
        self.run = run;
        let others = self.ask(Message::Invite { serial: 9, slot: self.slot(), keep: vec![] })?;
        let offers = [vec![own], others].concat();
        let (mut lead, open) = self.short.lead(&[0, 1, 2], &terms.encode(), &offers, &[4; 64]).ok()?;
        let Step::Send(finish) = self.round(&mut lead, 0, open)? else { return None };
        matches!(self.round(&mut lead, 0, finish)?, Step::Ready).then_some(lead)
    }

    fn sign(&mut self, lead: &mut Lead, height: u64, header: &Digest) -> Option<Vec<u8>> {
        let reveal = self.short.sign(lead, &on_header(header), &[self.round as u8; 64])?;
        let Step::Send(answer) = self.round(lead, height, reveal)? else { return None };
        match self.round(lead, height, answer)? {
            Step::Signed(signature) => Some(signature),
            _ => None,
        }
    }

    fn slot(&self) -> u64 {
        (self.world.chain.len() as u64 - 1) / 7 + 1
    }

    fn terms(&self) -> Terms {
        Terms { domain: self.world.domain(), coordinator: 0, generation: 0 }
    }

    fn header(&self, height: usize) -> Digest {
        self.world.chain[height].digest()
    }
}

#[test]
fn a_corrupt_coordinator_gets_signatures_on_its_final_headers_alone() {
    let cases: [(&str, bool, fn(&Puppet) -> (u64, Digest)); 6] = [
        ("its own final header", true, |p| (14, p.header(14))),
        ("the turn before", true, |p| (7, p.header(7))),
        ("a sibling of a final header", false, |p| (14, child(&p.world.chain[13], b"other").digest())),
        ("a header above the chain", false, |p| (21, child(&p.world.chain[16], b"").digest())),
        ("the turn of another member", false, |p| (15, p.header(15))),
        ("a final header under a false height", false, |p| (14, p.header(15))),
    ];
    for (what, passes, pick) in cases {
        let mut puppet = Puppet::new();
        puppet.world.run(16);
        let mut lead = puppet.key(puppet.terms()).unwrap();
        let (height, header) = pick(&puppet);
        assert_eq!(puppet.sign(&mut lead, height, &header).is_some(), passes, "{what}");
    }
}

#[test]
fn a_header_too_far_back_is_refused() {
    let mut puppet = Puppet::new();
    puppet.world.run(22);
    let mut lead = puppet.key(puppet.terms()).unwrap();
    let header = puppet.header(7);
    assert!(puppet.sign(&mut lead, 7, &header).is_none());
}

#[test]
fn terms_are_those_of_the_running_term() {
    let cases: [(bool, fn(Terms) -> Terms); 5] = [
        (true, |terms| terms),
        (true, |terms| Terms { generation: 1, ..terms }),
        (false, |terms| Terms { generation: 2, ..terms }),
        (false, |terms| Terms { coordinator: 1, ..terms }),
        (false, |terms| Terms { domain: [1; 48], ..terms }),
    ];
    for (passes, change) in cases {
        let mut puppet = Puppet::new();
        let terms = change(puppet.terms());
        assert_eq!(puppet.key(terms).is_some(), passes);
    }
}

#[test]
fn a_coordinator_draws_a_bounded_number_of_attempts_and_offers() {
    let mut puppet = Puppet::new();
    puppet.world.run(16);
    let mut lead = puppet.key(puppet.terms()).unwrap();
    let header = puppet.header(14);
    let signed = (0..6).filter(|_| puppet.sign(&mut lead, 14, &header).is_some()).count();
    assert_eq!(signed, 4);

    let mut serial = 100;
    let mut offers = |puppet: &mut Puppet, slot: u64| {
        let mut invite = || {
            serial += 1;
            puppet.ask(Message::Invite { serial, slot, keep: vec![] }).is_some()
        };
        (0..5).filter(|_| invite()).count()
    };
    let slot = puppet.slot();
    assert_eq!([slot - 3, slot, slot - 1, slot + 1].map(|slot| offers(&mut puppet, slot)), [0, 1, 2, 0]);
    puppet.world.run(7);
    assert_eq!(offers(&mut puppet, slot + 1), 1, "the invitation that waited took one of the two");
}

#[test]
fn a_round_with_the_greatest_number_is_not_served() {
    for (round, passes) in [(u64::MAX - 3, true), (u64::MAX - 1, false)] {
        let mut puppet = Puppet::new();
        puppet.world.run(16);
        let mut lead = puppet.key(puppet.terms()).unwrap();
        let header = puppet.header(14);
        let reveal = puppet.short.sign(&mut lead, &on_header(&header), &[1; 64]).unwrap();
        puppet.round = round;
        assert_eq!(puppet.round(&mut lead, 14, reveal).is_some(), passes);
    }
}

#[test]
fn a_flood_leaves_memory_and_replies_bounded() {
    let mut puppet = Puppet::new();
    puppet.world.wait(600);
    let card = puppet.world.cards.keys().next().unwrap().0;
    let before = puppet.world.sent[1];
    for k in 0..2000u64 {
        for message in [
            Message::Invite { serial: k, slot: 1 + k / 700, keep: (0..9).collect() },
            Message::Invite { serial: 0, slot: 1, keep: vec![0, 1] },
            Message::Want { card },
            Message::Opening { coordinator: k % 9, round: k, body: vec![0; 48] },
            Message::Batch { window: 0, cards: vec![[k as u8; 48]; 3] },
            Message::Card { form: Form::Vouched, card: vec![k as u8; 2013], certificate: vec![0; 9930] },
        ] {
            puppet.world.inject(0, 1, &message);
        }
        if k % 100 == 0 {
            puppet.world.run(1);
        }
    }
    puppet.world.wait(200);
    let (runs, cards) = puppet.world.nodes[1].as_ref().unwrap().load();
    assert!(runs <= 7 * 6 && cards <= 7 * 4);
    assert!(puppet.world.sent[1] - before < 400_000, "{}", puppet.world.sent[1] - before);
}

/// A member coordinates window 0 by hand. It shows a batch, and then a list of the endorsements that come.
#[test]
fn the_root_signs_few_batches_and_only_on_a_quorum_of_endorsements() {
    let config = Config { window: 1000, gather: u64::MAX / 8, ..Config::default() };
    let signs = |from: usize, known: bool, count: usize, tries: usize| -> usize {
        let mut world = <World>::rooted(7, config.clone(), 11);
        let mut part = world.nodes[from].take().unwrap().close().unwrap();
        world.faults.insert(0, Box::new(|_, _, _| None));
        world.wait(1500);
        let cards = vec![if known { world.cards.keys().next().unwrap().0 } else { [9; 48] }];
        let message = card::on_batch(0, &cards[0]);
        (0..7).for_each(|to| world.inject(from, to, &Message::Batch { window: 0, cards: cards.clone() }));
        world.wait(200);
        let mut got = BTreeMap::from([(
            from,
            Voter::sign(&world.parties[from], &card::endorsement(&message)).unwrap(),
        )]);
        for (sender, message) in std::mem::take(&mut world.inbox) {
            if let Message::Endorse { signature, .. } = message {
                got.insert(sender, signature);
            }
        }
        let (who, signatures): (Vec<_>, Vec<_>) = got.into_iter().take(count).unzip();
        let list = [chain_core::list::encode_head(7, &who).unwrap(), signatures.concat()].concat();
        let (ask, job) = (Message::Sealed { window: 0, cards, list }, Job::Sign(message));
        let signed = |_: &usize| matches!(world.session(from, &mut part, 0, &ask, &job), Progress::Signed(_));
        (0..tries).filter(signed).count()
    };
    assert_eq!(signs(0, true, 5, 10), 2 + 6);
    assert_eq!(signs(0, true, 4, 1), 0);
    assert_eq!(signs(0, false, 5, 1), 0);
    assert_eq!(signs(1, true, 5, 1), 0);
}

#[test]
fn false_endorsements_and_false_signatures_of_the_root_are_dropped() {
    let lie = || -> Fault {
        Box::new(|_, _, message| match message {
            Message::Endorse { window, .. } => Some(Message::Endorse { window, signature: vec![1; 3309] }),
            Message::RootSigned { cards, .. } => {
                Some(Message::RootSigned { cards, signature: vec![1; 3309] })
            }
            message => Some(message),
        })
    };
    let mut world = <World>::rooted(7, Config { endorse: true, window: 10, ..Config::default() }, 13);
    world.faults = [0, 1].into_iter().map(|i| (i, lie())).collect();
    world.run(40);
    let count = |form| world.cards.keys().filter(|(_, f)| *f == form).count();
    assert_eq!((count(Form::Endorsed), count(Form::Rooted)), (7, 7));
}

#[test]
fn keys_retire_before_their_runs_end() {
    let mut world = <World>::plain(4, Config { life: 3000, ..Config::default() }, 15);
    world.run(80);
    world.wait(500);
    assert_eq!(world.refusals, 0);
    assert!(world.keys() >= 12 && worst(&world, 5, 80) <= 300, "{}", worst(&world, 5, 80));
}

#[test]
fn a_member_that_sees_no_block_drops_its_runs_in_time() {
    let mut world = <World>::plain(4, Config { life: 2000, ..Config::default() }, 14);
    world.wait(1000);
    world.faults = (1..4).map(|i| (i, Box::new(|_, _, _| None) as Fault)).collect();
    assert!(world.nodes[0].as_ref().unwrap().load().0 > 1);
    world.wait(2000);
    assert!(world.nodes[0].as_ref().unwrap().load().0 <= 1, "a new offer to itself may stand");
}

/// Nilas, where an attempt with member 1, 4 or 7 among the signers fails with nobody to blame.
struct Spoiled(Nilas);

impl Short for Spoiled {
    type Setup = <Nilas as Short>::Setup;
    type Run = <Nilas as Short>::Run;
    type Lead = (Lead, bool);

    fn new(setup: &Self::Setup, committee: &Committee, domain: &Digest, signers: usize) -> Option<Self> {
        Nilas::new(setup, committee, domain, signers).map(Self)
    }
    fn vouch(&self, card: &card::Card) -> Vec<u8> {
        self.0.vouch(card)
    }
    fn offer(&self, me: usize, seed: &Seed) -> (Self::Run, Vec<u8>) {
        self.0.offer(me, seed)
    }
    fn ask(&self, request: &[u8]) -> Option<Ask> {
        self.0.ask(request)
    }
    fn serve(&self, run: &mut Self::Run, request: &[u8], seed: &Seed) -> Option<Vec<u8>> {
        self.0.serve(run, request, seed)
    }
    fn key(&self, run: &Self::Run) -> Option<Vec<u8>> {
        self.0.key(run)
    }
    fn accepts(&self, run: &Self::Run, place: usize, opening: &[u8]) -> bool {
        self.0.accepts(run, place, opening)
    }
    fn answer(&self, openings: &[Vec<u8>]) -> Vec<u8> {
        self.0.answer(openings)
    }
    fn lead(
        &self,
        signers: &[usize],
        terms: &[u8],
        offers: &[Vec<u8>],
        seed: &Seed,
    ) -> Result<(Self::Lead, Vec<u8>), Vec<usize>> {
        let spoiled = signers.iter().any(|i| i % 3 == 1);
        self.0.lead(signers, terms, offers, seed).map(|(lead, request)| ((lead, spoiled), request))
    }
    fn step(&self, lead: &mut Self::Lead, replies: &[Vec<u8>]) -> Step {
        match self.0.step(&mut lead.0, replies) {
            Step::Signed(_) if lead.1 => Step::Missed,
            step => step,
        }
    }
    fn public(&self, lead: &Self::Lead) -> Option<Vec<u8>> {
        self.0.public(&lead.0)
    }
    fn sign(&self, lead: &mut Self::Lead, message: &[u8], seed: &Seed) -> Option<Vec<u8>> {
        self.0.sign(&mut lead.0, message, seed)
    }
}

#[test]
fn sets_that_fail_with_nobody_to_blame_are_drawn_afresh() {
    let mut world = World::<_, Spoiled>::plain(10, Config::default(), 12);
    world.run(250);
    world.wait(500);
    let first = world.first();
    assert!((200..250).filter(|h| h % 10 % 3 != 1).all(|h| first.contains_key(&h)));
}

/// A corrupt coordinator shows one card to the root's coordinator and pushes it out at the others.
#[test]
fn a_burst_of_cards_does_not_spoil_a_batch() {
    let config = Config { window: 1000, offers: 20, gather: 400, ..Config::default() };
    let mut world = <World>::rooted(7, config, 16);
    world.nodes[6] = None;
    for k in 0..7u8 {
        let terms = Terms { domain: world.domain(), coordinator: 6, generation: 0 };
        let card = card::Card { terms, members: 7, signers: vec![4, 5, 6], key: vec![k; 1952] };
        let body = vouch_in(world.parties[0].voters().committee(), 3, &card).unwrap();
        let card = card.encode().unwrap();
        let vouches = [4, 5, 6].map(|i| Voter::sign(&world.parties[i], &body).unwrap()).concat();
        let certificate = [chain_core::list::encode_head(7, &[4, 5, 6]).unwrap(), vouches].concat();
        let message = Message::Card { form: Form::Vouched, card, certificate };
        (0..6).filter(|to| (*to == 0) == (k == 0)).for_each(|to| world.inject(6, to, &message));
    }
    world.run(20);
    let rooted = world.cards.keys().filter(|(_, form)| *form == Form::Rooted).count();
    assert!(rooted >= 5, "{rooted}");
}

#[test]
fn a_run_ends_by_age_though_messages_keep_coming() {
    let mut world = <World>::plain(4, Config { life: 2000, ..Config::default() }, 17);
    world.wait(1000);
    let (from, want) = (world.ids[1], Message::Want { card: [0; 48] }.encode(&world.domain()));
    let node = world.nodes.iter_mut().flatten().max_by_key(|node| node.load().0).unwrap();
    let mut rng = StdRng::seed_from_u64(1);
    node.message(&from, &want, 1500, &mut rng);
    assert!(node.load().0 > 1);
    node.message(&from, &want, 3500, &mut rng);
    assert!(node.load().0 <= 1);
}

/// The first offers for member 1 arrive after its slot has changed, and the first two members that it invited
/// refuse their keys in turn.
#[test]
fn a_slot_opens_no_more_keys_than_it_has_offers() {
    let config = Config { signers: chain_side::Signers::Quorum, ..Config::default() };
    let mut world = <World>::plain(7, config, 5);
    (world.delay, world.block) = (100, 190);
    let (invited, opened) = (Rc::new(RefCell::new(Vec::new())), Rc::new(RefCell::new(BTreeMap::new())));
    let (seen, rounds) = (invited.clone(), opened.clone());
    let watch = move |now, to, message: Message| {
        match &message {
            Message::Invite { .. } if to != 1 => seen.borrow_mut().push(to),
            Message::Request { round, body, .. } if body[0] == 0 => {
                rounds.borrow_mut().insert(*round, now);
            }
            _ => {}
        }
        Some(message)
    };
    world.faults.insert(1, Box::new(watch));
    for i in [0, 2, 3, 4, 5, 6] {
        let invited = invited.clone();
        let refuse = move |_, to, message| match message {
            Message::Reply { serial, round: round @ 1.., .. }
                if to == 1 && invited.borrow()[..2].contains(&i) =>
            {
                Some(Message::Refuse { serial, round })
            }
            message => Some(message),
        };
        world.faults.insert(i, Box::new(refuse));
    }
    world.run(30);
    let mut slots = BTreeMap::<usize, usize>::new();
    for at in opened.borrow().values() {
        *slots.entry((world.final_at.partition_point(|time| time <= at) + 5) / 7).or_default() += 1;
    }
    assert!(slots.values().sum::<usize>() == 3 && slots.values().all(|count| *count <= 2), "{slots:?}");
    assert!(world.first().contains_key(&22));
}

#[test]
fn a_coordinator_is_in_its_own_sets() {
    for (set, own, passes) in [([0, 1, 2], 0, true), ([1, 2, 3], 2, false)] {
        let mut puppet = Puppet::new();
        let mut offers =
            puppet.ask(Message::Invite { serial: 9, slot: puppet.slot(), keep: vec![] }).unwrap();
        offers.insert(own, puppet.short.offer(set[own], &[2; 64]).1);
        let (_, open) = puppet.short.lead(&set, &puppet.terms().encode(), &offers, &[3; 64]).unwrap();
        let request = Message::Request { serial: 9, round: 1, height: 0, body: open };
        assert_eq!(puppet.ask(request).is_some(), passes);
    }
}

#[test]
fn a_member_whose_vote_key_is_gone_refuses_and_is_not_barred() {
    let mut world =
        <World>::plain(4, Config { signers: chain_side::Signers::Fixed(3), ..Config::default() }, 18);
    world.secrets[1].erase();
    world.run(30);
    assert!(world.refusals > 0 && world.nodes.iter().flatten().all(|node| node.barred().is_empty()));
}

#[test]
fn runs_of_a_closed_generation_end() {
    for (blocks, kept) in [(10, true), (40, false)] {
        let mut world = <World>::plain(7, Config { slots: 2, ahead: 1, ..Config::default() }, 19);
        world.wait(1000);
        world.faults = (0..7).map(|i| (i, Box::new(|_, _, _| None) as Fault)).collect();
        let opened = |world: &World| world.nodes.iter().flatten().map(|node| node.load().0).sum::<usize>();
        let before = opened(&world);
        (0..7).for_each(|i| world.secrets[i].erase());
        world.run(blocks);
        let own = 7 * world.config.runs;
        assert_eq!(
            opened(&world) > own.min(before) || opened(&world) >= before,
            kept,
            "{before} {}",
            opened(&world)
        );
    }
}

/// Member 1 coordinates no window yet. It sends false signatures of the root, and then a true one.
#[test]
fn a_peer_has_a_budget_for_signatures_of_the_root() {
    for (junk, passes) in [(15, true), (16, false)] {
        let mut world = <World>::rooted(7, Config { window: 1000, ..Config::default() }, 20);
        let held = Rc::new(RefCell::new(None));
        let copy = held.clone();
        let keep = move |_, _, message| match message {
            Message::RootSigned { .. } => copy.borrow_mut().replace(message).and(None),
            message => Some(message),
        };
        world.faults.insert(0, Box::new(keep));
        while held.borrow().is_none() {
            world.wait(10);
        }
        (world.nodes[0], world.cards) = (None, BTreeMap::new());
        let Some(Message::RootSigned { cards, signature }) = held.take() else { unreachable!() };
        let false_one = Message::RootSigned { cards: cards.clone(), signature: vec![1; 3309] };
        (0..junk).for_each(|_| world.inject(1, 2, &false_one));
        world.inject(1, 2, &Message::RootSigned { cards, signature });
        world.wait(100);
        assert_eq!(world.cards.keys().any(|(_, form)| *form == Form::Rooted), passes);
    }
}

#[test]
fn numbers_of_rounds_do_not_come_back_after_a_restart() {
    let mut world = <World>::plain(4, Config::default(), 21);
    let rounds = Rc::new(RefCell::new(Vec::new()));
    let copy = rounds.clone();
    let note = move |_, _, message| {
        if let Message::Request { round, .. } = message {
            copy.borrow_mut().push(round);
        }
        Some(message)
    };
    world.faults.insert(0, Box::new(note));
    world.run(10);
    let before = rounds.take();
    world.restart(0);
    world.run(10);
    assert!(!before.is_empty() && rounds.borrow().iter().all(|round| !before.contains(round)));
}

/// In each run of the root one holder falls silent. The coordinator opens no more runs than a party
/// serves, and none once its window has passed.
#[test]
fn a_coordinator_opens_few_runs_and_leaves_a_late_session() {
    for window in [200, 14] {
        let mut world = <World>::rooted(10, Config { window, root_wait: 300, ..Config::default() }, 22);
        let opened = Rc::new(RefCell::new(Vec::new()));
        let copy = opened.clone();
        let note = move |now, to, message| {
            let fresh = copy.borrow().last().is_none_or(|(at, _)| *at < now);
            if fresh && matches!(&message, Message::RootRequest { body, .. } if body[0] == 0) {
                copy.borrow_mut().push((now, to));
            }
            Some(message)
        };
        world.faults.insert(0, Box::new(note));
        for i in 1..10 {
            let opened = opened.clone();
            let mute = move |_, to, message| {
                let victim = to == 0 && opened.borrow().last().is_some_and(|(_, first)| *first == i);
                (!victim || !matches!(message, Message::RootReply { .. })).then_some(message)
            };
            world.faults.insert(i, Box::new(mute));
        }
        world.run(2 * window);
        let runs = opened.borrow().len();
        assert!(runs > 1 && runs <= 3 + 6, "{runs}");
        assert!(opened.borrow().iter().all(|(at, _)| *at <= world.final_at[window as usize]));
    }
}

/// The coordinator is a signer too, and sends its opening directly, in one case after a false one.
#[test]
fn one_direct_opening_of_a_signer_is_tested() {
    for lies in [false, true] {
        let mut puppet = Puppet::with(true);
        puppet.world.run(7);
        let mut lead = puppet.key(puppet.terms()).unwrap();
        let (reveal, round) = (on_header(&puppet.header(7)), puppet.round + 1);
        let body = puppet.short.sign(&mut lead, &reveal, &[7; 64]).unwrap();
        puppet.ask(Message::Request { serial: 9, round, height: 7, body: body.clone() }).unwrap();
        let own = puppet.short.serve(&mut puppet.run, &body, &[8; 64]).unwrap();
        for body in [vec![1; own.len()], own].into_iter().skip(usize::from(!lies)) {
            puppet.world.inject(0, 1, &Message::Opening { coordinator: 0, round, body });
            puppet.world.wait(110);
        }
        let answers = |(_, m): &(usize, Message)| matches!(m, Message::Reply { round: r, .. } if *r > round);
        assert_eq!(puppet.world.inbox.iter().any(answers), !lies);
    }
}

/// A root that always has work, and can begin none.
struct Stuck(Arc<AtomicUsize>);

impl Root for Stuck {
    fn public(&self) -> Vec<u8> {
        Vec::new()
    }
    fn enter(&mut self, _: bool, _: &Digest, _: &[Digest], _: &Digest) {}
    fn others(&self) -> Vec<Digest> {
        Vec::new()
    }
    fn upkeep(&self) -> Option<Upkeep> {
        Some(Upkeep::Prove)
    }
    fn enrol(&mut self, _: u64, _: &Seed) -> Option<Vec<u8>> {
        None
    }
    fn greeting(&self) -> Vec<u8> {
        Vec::new()
    }
    fn notice(&mut self, _: &Digest, _: &[u8]) -> Option<Said> {
        None
    }
    fn holds(&self) -> bool {
        true
    }
    fn start(&mut self, _: &Job, _: &[usize], _: &Seed) -> Progress {
        self.0.fetch_add(1, SeqCst);
        Progress::Failed
    }
    fn take(&mut self, _: usize, _: &[u8], _: &Seed) -> Progress {
        Progress::Wait
    }
    fn late(&mut self, _: &Seed) -> Progress {
        Progress::Failed
    }
    fn rest(&mut self) {}
    fn opens(&self, _: &[u8]) -> bool {
        false
    }
    fn serve(&mut self, _: usize, _: &[u8], _: &Job, _: &Seed) -> Option<Vec<u8>> {
        None
    }
}

#[test]
fn a_session_that_cannot_begin_is_tried_again_after_a_wait() {
    let starts = Arc::new(AtomicUsize::new(0));
    let parts = (0..4).map(|_| Some(Stuck(starts.clone()))).collect();
    let mut world: World<Stuck> = World::new(4, Config { root_wait: 300, ..Config::default() }, 1, parts);
    world.wait(200);
    assert_eq!(starts.load(SeqCst), 1);
    world.wait(200);
    assert_eq!(starts.load(SeqCst), 2);
}

/// The number of requests of the root in what a node puts out.
fn requests(out: &[Out]) -> usize {
    out.iter().filter(|out| matches!(out, Out::Send(_, Message::RootRequest { .. }))).count()
}

/// The step that makes the requests takes 5 s, or a replay does. Neither counts against the parties.
#[test]
fn a_long_step_of_the_root_makes_nobody_late() {
    for replays in [false, true] {
        let config = Config { root_wait: 300, rooting: Rooting::Turns, ..Config::default() };
        let mut parts = IdealRoot::deal(&[1; 32], 4, 2, 3, 10);
        parts[0].replays = replays;
        let mut world: World<IdealRoot> = World::new(4, config, 1, parts.into_iter().map(Some).collect());
        let node = world.nodes[0].as_mut().unwrap();
        assert_eq!(requests(&node.tick(10, &mut world.rng)), usize::from(!replays));
        assert_eq!(requests(&node.tick(5010, &mut world.rng)), 0);
        if let Some(work) = node.replay() {
            assert_eq!(requests(&node.found(work.run(), 5010, &mut world.rng)), 1);
            assert_eq!(requests(&node.tick(5011, &mut world.rng)), 0);
        }
        assert_eq!(requests(&node.tick(5300, &mut world.rng)), 0);
        assert_eq!(requests(&node.tick(5320, &mut world.rng)), 1);
    }
}

#[test]
fn a_member_keeps_few_runs_for_a_coordinator() {
    let mut puppet = Puppet::new();
    puppet.world.run(14);
    let runs = |puppet: &Puppet| puppet.world.nodes[1].as_ref().unwrap().load().0;
    let before = runs(&puppet);
    for serial in 0..9u64 {
        let invite = Message::Invite { serial, slot: puppet.slot(), keep: (0..serial).collect() };
        puppet.world.inject(0, 1, &invite);
        puppet.world.run(7);
    }
    assert_eq!(runs(&puppet), before + puppet.world.config.runs);
}
