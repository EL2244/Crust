//! Signing on coverings, and with checks that fold on slots.
mod common;
#[path = "common/hand.rs"]
#[allow(dead_code)]
mod hand;

use common::play::Play;
use common::{World, fixed_signers, keys, schedule, set_up};
use frazil::Abort::{self, Malformed, Order, Test};
use frazil::coordinator::response;
use frazil::fixed::{Host, Moved, Mover, Names};
use frazil::items::Order as Body;
use frazil::key::Share;
use frazil::keygen::Keygen;
use frazil::profile::{Form, Profile, Seeds as Sets};
use frazil::sources::{self, Want};
use frazil::view::{self, Name};
use frazil::{Approval, Coordinator, Party, families, lab, rule};
use harness::{Meter, seed::Seeds};
use mldsa::{Q, ring};
use seed_engine::family::Family;
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Long, Terms, deal, deal_on, sets};
use seed_engine::name::Request;
use seed_engine::pieces::Pieces;
use seed_engine::program::members;
use seed_engine::{Set, fq, large, wire};

const SEEDS: Seeds = Seeds::Run(7);

/// A dealt key for five fixed signers among nine, with both set-ups.
struct Fixed {
    p: Profile,
    family: Family,
    secret: Vec<i32>,
    stored: Vec<[Vec<u8>; 3]>,
}

impl Fixed {
    fn new(form: Form, signers: u32) -> Fixed {
        let p = Profile::row(form, 5, 9, 3).unwrap();
        let (keys, family) = (set_up(&p, Long::Aes, SEEDS), families::for_signers(&p, signers).unwrap());
        let (shares, secret) = lab::deal(&p, &keys, &SEEDS.get("key", 0, 0));
        let second = keys::set_up_beside(&mut Meter::new(9), &keys, &family, SEEDS).unwrap();
        let each = |j: usize| [shares[j].encode(), keys[j].encode(), second[j].encode()].map(|x| x.to_vec());
        Fixed { p, family, secret, stored: (0..9).map(each).collect() }
    }

    fn of(&self, j: usize) -> (Share, Keys, Keys) {
        let (first, [s, k, l]) = (families::covering(&self.p).unwrap(), &self.stored[j]);
        (
            Share::decode(s).unwrap(),
            Keys::decode_on(&first, k).unwrap(),
            Keys::decode_on(&self.family, l).unwrap(),
        )
    }

    fn all(&self) -> (Vec<Share>, (Vec<Keys>, Vec<Keys>)) {
        (0..9).map(|j| self.of(j)).map(|x| (x.0, (x.1, x.2))).unzip()
    }

    fn moved(
        &self,
        seeds: Seeds,
        lie: &mut dyn FnMut(usize, &mut Vec<Vec<u8>>),
    ) -> Vec<Result<Moved, Abort>> {
        let ((shares, keys), mut m) = (self.all(), Meter::new(9));
        keys::move_key(&mut m, &shares, (&keys.0, &keys.1), &self.family, (seeds, 0), lie).unwrap().0
    }

    /// The request and the reply to round 1 of a move, however it ends.
    fn recorded(&self, rules: u64) -> (Request, Vec<u8>) {
        let ((shares, keys), mut seen) = (self.all(), Vec::new());
        let mut look = |_, replies: &mut Vec<Vec<u8>>| seen.push(replies[0].clone());
        let on = (&keys.0[..], &keys.1[..]);
        let end = keys::move_key(&mut Meter::new(9), &shares, on, &self.family, (SEEDS, rules), &mut look);
        assert_eq!(end.unwrap().0.iter().all(Result::is_ok), rules == 0);
        (Request::decode(&seen[0]).unwrap(), seen.remove(2))
    }

    /// The values of piece k in that reply.
    fn piece(&self, reply: &[u8], k: usize) -> Vec<u32> {
        let count = |k: usize| self.p.piece(0, k).1 - self.p.piece(0, k).0;
        let at = (0..k).map(|k| wire::bytes(count(k), 23)).sum::<usize>();
        wire::take_residues(&reply[at..at + wire::bytes(count(k), 23)], count(k)).unwrap()
    }
}

/// A stored form of keys on a family, with its digest.
fn sealed(family: &Family, body: &[u8]) -> Keys {
    let end = hash::digest("seed-engine/stored", &[family.digest(), body]);
    Keys::decode_on(family, &[body, &end].concat()).unwrap()
}

/// The same keys with another last key.
fn other(family: &Family, keys: &Keys) -> Keys {
    let mut body = keys.encode()[..keys.stored_bytes() - 64].to_vec();
    body[keys.stored_bytes() - 194] ^= 1;
    sealed(family, &body)
}

/// For each held seed its set and its pieces of the masks of a move, from the text.
fn masks(keys: &Keys, rid: &Digest) -> Vec<(Set, Vec<u32>, Vec<u64>)> {
    let mut pieces = Pieces::new(keys, &hash::digest("frazil/key-move", &[rid]));
    let mut one = |at: usize| {
        let mut words = vec![0; 768];
        pieces.read(at, &[(0, 384)], &mut words);
        let short = |i: usize| Some((words[i / 2] >> (32 * (i % 2))) as u32 & 0x7f_ffff).filter(|x| *x < Q);
        let long = |i: usize| Some(words[640 + i]).filter(|x| *x < large::ROOM);
        let spare = |i: usize| pieces.spare_under(at, 1280 + 2 * i, large::ROOM);
        (
            pieces.sets()[at],
            (0..1280).map(|i| short(i).unwrap_or_else(|| pieces.spare(at, i))).collect(),
            (0..128).map(|i| long(i).unwrap_or_else(|| spare(i)) % large::P).collect(),
        )
    };
    (0..keys.signed().len()).map(&mut one).collect()
}

#[test]
fn keys_on_coverings_sign() {
    for form in [Form::Three, Form::Two] {
        for (t, n, d) in [(5, 6, 2), (7, 9, 3), (5, 9, 3)] {
            let (p, mut m) = (Profile::row(form, t, n, d).unwrap(), Meter::new(n));
            let mut w = World::with_no_dealer(&mut m, &p, Long::Aes, Seeds::Run(1)).small(6);
            (0..6).for_each(|i| drop(w.sign(&mut m, w.signers(i), b"", &[i as u8]).unwrap()));
            println!("{form:?} {t} of {n}: {:?}", w.coordinator.counts);
        }
    }
}

/// The table of section 2: slots, then panels and digits in both forms, p' and the least prime.
#[test]
fn the_new_rows_are_those_of_the_text() {
    for ((t, n, d), f, slots, three, two, primes) in [
        ((5, 6, 2), 2, 2, [3, 5, 11], [3, 5, 11], [151, 31]),
        ((17, 19, 8), 8, 3, [12, 17, 12], [12, 18, 12], [151, 41]),
        ((17, 21, 8), 8, 5, [12, 17, 12], [12, 19, 12], [151, 41]),
        ((17, 23, 8), 8, 7, [12, 17, 12], [12, 17, 12], [101, 41]),
        ((7, 9, 3), 2, 3, [4, 6, 11], [4, 6, 12], [151, 31]),
        ((21, 25, 10), 8, 5, [12, 17, 12], [12, 19, 13], [151, 41]),
        ((5, 9, 3), 2, 3, [6, 7, 11], [6, 7, 12], [151, 31]),
        ((17, 25, 10), 8, 5, [15, 17, 12], [16, 17, 13], [101, 31]),
    ] {
        let [a, b] = [Form::Three, Form::Two].map(|form| Profile::row(form, t, n, d).unwrap());
        let sizes = |p: Profile| [p.panels[0], p.panels[1], p.digits];
        assert_eq!((a.cheaters, a.slots, sizes(a), sizes(b)), (f, slots, three, two));
        assert_eq!([b.last, b.primes()[0]], primes);
    }
}

#[test]
fn keys_on_another_family_are_refused() {
    // A profile on all sets takes no keys on a family.
    let (six, pairs) =
        (Profile::row(Form::Three, 5, 6, 2).unwrap(), Family::covering(6, 1, 2, &[3, 12, 48]).unwrap());
    let (all, kems) = common::listed(&six, Long::Aes, SEEDS);
    let on = keys::as_run(deal_on(&all[0].terms, &pairs, &[5; 64], &[1; 64]).unwrap(), Some(&pairs));
    assert_eq!([&all, &on].map(|x| Keygen::new(&six, &x[0], &kems, &[2; 64]).err()), [None, Some(Order)]);
    let p = Profile::row(Form::Three, 7, 9, 3).unwrap();
    let ((keys, kems), lines) = (common::listed(&p, Long::Aes, SEEDS), families::covering(&p).unwrap());
    let short = Family::untested(9, 2, &lines.sets()[1..]);
    let others = [
        keys::as_run(deal(&keys[0].terms, &[5; 64], &[1; 64]).unwrap(), None),
        keys::as_run(deal_on(&keys[0].terms, &short, &[5; 64], &[1; 64]).unwrap(), Some(&short)),
    ];
    assert!(Keygen::new(&p, &keys[0], &kems, &[2; 64]).is_ok());
    for other in others {
        assert_eq!(Keygen::new(&p, &other[0], &kems, &[2; 64]).err(), Some(Order));
        let (mut shares, mut other) = (lab::deal(&p, &other, &[3; 64]).0, other);
        assert_eq!(Party::new(shares.remove(0), other.remove(0)).err(), Some(Order));
    }
}

#[test]
fn a_move_gives_the_key_at_the_degree_of_the_signers() {
    for form in [Form::Three, Form::Two] {
        let x = Fixed::new(form, 0b110010011);
        let moved: Vec<_> = x.moved(SEEDS, &mut |_, _| {}).into_iter().map(Result::unwrap).collect();
        let signers = members(x.family.signers());
        for (lane, from) in [(0, [0, 1, 2]), (2, [1, 3, 4])] {
            let set = from.iter().fold(0, |s, i| s | 1 << signers[*i]);
            let value = |i: usize| {
                let term =
                    |j: usize| ring::mul(fq::lagrange_at(set, j, lane + 1), moved[j].points().0[lane][i]);
                ring::centre(members(set).into_iter().fold(0, |s, j| ring::add(s, term(j))))
            };
            assert!((0..1280).all(|i| value(i) == x.secret[i]));
        }
        assert!(moved[2].points().0.is_empty() && moved[2].points().1.is_empty());
    }
}

/// The body, the points and the digest of a move, from the text.
#[test]
fn a_move_follows_the_text() {
    let x = Fixed::new(Form::Three, 0b110010011);
    let ((request, reply), (share, _, second)) = (x.recorded(0), x.of(4));
    assert_eq!(request.body, [&[255; 8], &x.family.signers().to_le_bytes()[..], &second.name].concat());
    let (moved, masks) =
        (x.moved(SEEDS, &mut |_, _| {}).remove(4).unwrap(), masks(&second, &request.name(&[])));
    let mut lanes = vec![(0..9).flat_map(|k| x.piece(&reply, k)).collect::<Vec<_>>(); 3];
    let mut gamma = large::take(&reply[reply.len() - 784..], 128).unwrap();
    for ((_, short, long), signed) in masks.iter().zip(second.signed()) {
        for (s, i) in (0..3).flat_map(|s| (0..1280).map(move |i| (s, i))) {
            lanes[s][i] = ring::add(lanes[s][i], ring::mul(short[i], fq::phi_at(*signed, 4, s + 1)));
        }
        (0..128).for_each(|i| gamma[i] = large::add(gamma[i], large::mul(long[i], large::phi(*signed, 4))));
    }
    assert!(moved.points() == (&lanes[..], &gamma[..]));
    let (stored, bound) =
        (moved.encode(), hash::digest("frazil/second", &[&share.group().kid, &[4], &second.encode()]));
    assert_eq!(stored[132..196], hash::digest("frazil/moved", &[&bound, &stored[..132], &stored[196..]]));
}

/// A zero page, a zero tail, lanes in another order and the vectors of another move are read, and serve nobody.
#[test]
fn a_stored_move_is_whole_or_refused() {
    for form in [Form::Three, Form::Two] {
        let x = Fixed::new(form, 0b110010011);
        let [stored, next] =
            [1, 2].map(|run| x.moved(Seeds::Run(run), &mut |_, _| {}).remove(0).unwrap().encode());
        let serve = |b: &[u8]| {
            let (share, keys, second) = x.of(0);
            Moved::decode(&share, b).and_then(|moved| Party::for_signers(share, keys, second, moved)).err()
        };
        let zero = |from: usize, to: usize| [&stored[..from], &vec![0; to - from], &stored[to..]].concat();
        let (len, lane) = (stored.len(), |s: usize| &stored[196 + 3680 * s..][..3680]);
        assert_eq!([serve(&stored), serve(&next)], [None; 2]);
        for torn in [
            zero(4096, 8192),
            zero(len - 700, len),
            zero(196, len),
            [&stored[..196], lane(1), lane(0), &stored[196 + 7360..]].concat(),
            [&stored[..196], &next[196..]].concat(),
            [&next[..132], &stored[132..]].concat(),
        ] {
            assert_eq!(serve(&torn), Some(Order));
        }
        let over = |at: usize| [&stored[..at], &[255; 7], &stored[at + 7..]].concat();
        assert_eq!([serve(&over(196)), serve(&over(len - 7)), serve(&stored[1..])], [Some(Malformed); 3]);
        assert_eq!([Moved::decode(&x.of(2).0, &stored).err(), serve(&stored[..3])], [Some(Malformed); 2]);
    }
}

/// A writer that knows the store forms the digest again, on sets that hold signer 0.
#[test]
fn a_stored_move_names_t_holders() {
    let x = Fixed::new(Form::Three, 0b110010011);
    let stored = x.moved(SEEDS, &mut |_, _| {}).remove(0).unwrap().encode();
    for (signers, want) in
        [(0b110010011, None), (0b10010011, Some(Order)), (0b110010111, Some(Order)), (0x293, Some(Order))]
    {
        let (share, keys, second) = x.of(0);
        let names = [&Set::to_le_bytes(signers), &stored[4..132]].concat();
        let bound = hash::digest("frazil/second", &[&share.group().kid, &[0], &second.encode()]);
        let digest = hash::digest("frazil/moved", &[&bound, &names, &stored[196..]]);
        let moved = Moved::decode(&share, &[&names, &digest[..], &stored[196..]].concat()).unwrap();
        assert!(moved.fits(&share, &second));
        assert_eq!(Party::for_signers(share, keys, second, moved).err(), want);
    }
}

/// At each call holder 0 is given another share, other first keys or other second keys, and stops for good.
#[test]
fn a_mover_keeps_its_share_keys_and_request() {
    let (x, lines) = (Fixed::new(Form::Three, 0b101010101), families::covering);
    let ((shares, (first, second)), lines) = (x.all(), lines(&x.p).unwrap());
    let wrong = (other(&lines, &first[0]), other(&x.family, &second[0]));
    let play = |at: usize, what: usize| {
        let mut host =
            Host::new(shares[0].group(), &first[0].terms, x.family.signers(), &second[0].name).unwrap();
        let new = |j: usize| Mover::new(&shares[j], (&first[j], &second[j]), &x.family, &[1; 64]).unwrap();
        let (mut movers, mut sent): (Vec<_>, Vec<_>) = (0..9).map(new).unzip();
        for round in 0.. {
            let (replies, right) = (host.round(&sent).unwrap(), (&shares[0], (&first[0], &second[0])));
            let lie =
                [(&shares[1], right.1), (right.0, (&wrong.0, right.1.1)), (right.0, (right.1.0, &wrong.1))];
            let own = if round == at { lie[what] } else { right };
            if movers[0].waits_for_verdict() {
                return (round, movers.remove(0).finish(own.0, own.1, &replies[0]).err());
            }
            let Ok(out) = movers[0].step(own.0, own.1, &replies[0]) else {
                return (round, movers[0].step(right.0, right.1, &replies[0]).err());
            };
            let step = |j: usize| movers[j].step(&shares[j], (&first[j], &second[j]), &replies[j]).unwrap();
            sent = [out].into_iter().chain((1..9).map(step)).collect();
        }
        unreachable!()
    };
    let (last, end) = play(99, 0);
    assert!(end.is_none() && (0..=last).all(|at| (0..3).all(|what| play(at, what) == (at, Some(Order)))));
    // The request names other signers, another set-up or no move, or its body has another length.
    let (request, group) = (x.recorded(0).0, shares[0].group());
    let flips = [None, Some(0), Some(8), Some(12), Some(75)].map(|at| (at, 76));
    for (at, len) in flips.into_iter().chain([0, 8, 75, 77].map(|len| (None, len))) {
        let (mut mover, salt) = Mover::new(&shares[0], (&first[0], &second[0]), &x.family, &[1; 64]).unwrap();
        let mut request = Request { salts: vec![salt.try_into().unwrap(); 9], ..request.clone() };
        request.body.resize(len, 0);
        at.iter().for_each(|at| request.body[*at] ^= 1);
        let end = mover.step(&shares[0], (&first[0], &second[0]), &request.encode());
        assert_eq!(end.err(), (at.is_some() || len != 76).then_some(Order));
    }
    // The coordinator serves five holders.
    for (signers, want) in
        [(31, None), (15, Some(Order)), (63, Some(Order)), (0x20f, Some(Order)), (0, Some(Order))]
    {
        let names = Names { signers, setup: [0; 64], last: [0; 64] };
        assert_eq!(Host::new(group, &first[0].terms, signers, &[0; 64]).err(), want);
        assert_eq!(Coordinator::for_signers(group, &first[0].terms, schedule(&x.p), &names).err(), want);
        assert_eq!(Profile { signers, ..x.p }.valid(), want.is_none() || signers == 0);
        assert_eq!(families::for_signers(&x.p, signers).is_some(), want.is_none());
    }
    let (mut false_level, terms) = (group.clone(), first[0].terms);
    false_level.profile.level = 0;
    assert!(Host::new(&false_level, &terms, 31, &[0; 64]).is_err());
    assert!(Host::new(group, &Terms { slots: 2, ..terms }, 31, &[0; 64]).is_err());
    let mut host = Host::new(group, &terms, 31, &[0; 64]).unwrap();
    assert!(host.names().is_none() && host.round(&vec![vec![0; 64]; 9]).is_ok() && host.names().is_none());
    assert_eq!(Host::new(group, &terms, 31, &[0; 64]).unwrap().round(&vec![vec![0; 64]; 8]), Err(Order));
    let any = World::dealt(&Profile::row(Form::Three, 7, 9, 3).unwrap(), Long::Aes, SEEDS);
    let names = Names { signers: 127, setup: [0; 64], last: [0; 64] };
    assert!(Coordinator::for_signers(any.parties[0].group(), &any.terms, schedule(&any.p), &names).is_err());
}

#[test]
fn a_false_reply_in_a_move_is_refused() {
    let x = Fixed::new(Form::Three, 0b101010101);
    for at in [0, 2000, 3700, 4400] {
        let mut lie =
            |round: usize, r: &mut Vec<Vec<u8>>| r.iter_mut().filter(|_| round == 2).for_each(|b| b[at] ^= 1);
        assert!(x.moved(SEEDS, &mut lie).iter().all(|e| e.as_ref().err() == Some(&Test)));
    }
}

#[test]
fn parts_that_do_not_belong_together_are_refused() {
    let (x, y) = (Fixed::new(Form::Three, 0b101010101), Fixed::new(Form::Three, 0b11111));
    let moved = |x: &Fixed, run: u64, j: usize| x.moved(Seeds::Run(run), &mut |_, _| {}).remove(j).unwrap();
    let (share, keys, second) = x.of(0);
    assert!(Mover::new(&share, (&keys, &second), &x.family, &[1; 64]).is_ok());
    assert_eq!(Mover::new(&share, (&keys, &second), &y.family, &[1; 64]).err(), Some(Order));
    assert_eq!(Mover::new(&share, (&keys, &keys), &x.family, &[1; 64]).err(), Some(Order));
    assert_eq!(Mover::new(&share, (&keys, &x.of(1).2), &x.family, &[1; 64]).err(), Some(Order));
    let dealt = deal_on(&keys.terms, &x.family, &[5; 64], &[1; 64]).unwrap().remove(0);
    assert_eq!(Mover::new(&share, (&keys, &dealt), &x.family, &[1; 64]).err(), Some(Order));
    let wide = Family::for_signers(9, 2, 3, 0b111111).unwrap();
    let other = keys::set_up_beside(&mut Meter::new(9), &x.all().1.0, &wide, SEEDS).unwrap().remove(0);
    assert_eq!(Mover::new(&share, (&keys, &other), &wide, &[1; 64]).err(), Some(Order));
    // First keys on which the share was not made, and a profile outside the table.
    let changed = || self::other(&families::covering(&x.p).unwrap(), &x.of(0).1);
    assert_eq!(Mover::new(&share, (&changed(), &second), &x.family, &[1; 64]).err(), Some(Order));
    assert_eq!(Party::for_signers(x.of(0).0, changed(), x.of(0).2, moved(&x, 1, 0)).err(), Some(Order));
    let false_level =
        lab::deal(&Profile { level: 0, ..x.p }, &x.all().1.0, &SEEDS.get("key", 0, 0)).0.remove(0);
    assert_eq!(Party::for_signers(false_level, x.of(0).1, x.of(0).2, moved(&x, 1, 0)).err(), Some(Order));
    assert_eq!(Party::new(share, keys).err(), Some(Order));
    let party = |second: Keys, m: Moved| Party::for_signers(x.of(0).0, x.of(0).1, second, m).err();
    assert_eq!(party(x.of(0).2, moved(&x, 1, 0)), None);
    assert_eq!(party(y.of(0).2, moved(&x, 1, 0)), Some(Order));
    assert_eq!(party(x.of(0).2, moved(&x, 1, 2)), Some(Order));
    assert_eq!(party(x.of(0).2, moved(&y, 1, 0)), Some(Order));
    let group = &x.of(0).0.group().clone();
    assert!(Coordinator::new(group, &second.terms, schedule(&x.p)).is_err());

    // A holder on another move of the key stops the batch at Join.
    let world = || {
        let (shares, keys) = x.all();
        World::moved(&mut Meter::new(9), shares, keys, &x.family, SEEDS).small(3)
    };
    let (mut w, mut m) = (world(), Meter::new(9));
    w.parties[4] = Party::for_signers(x.of(4).0, x.of(4).1, x.of(4).2, moved(&x, 1, 4)).unwrap();
    assert!(w.fill(&mut m).is_err() && w.parties.iter().all(|p| p.held() == [0; 4]));

    // Helpers keep nothing, and a list for other signers is refused.
    let mut w = world();
    w.fill(&mut m).unwrap();
    assert!((0..9).all(|j| (w.parties[j].held() == [0; 4]) == (j % 2 == 1)));
    let names = [0, 1, 2].map(|kind| w.coordinator.draw(kind));
    for (signers, good) in [(0b001110101, false), (fixed_signers(&x.p), true)] {
        let list = frazil::coordinator::list_entry(&w.p, signers, &names[2], &[(names[0], names[1])]);
        let approval = Approval::new(group, signers, b"", b"m");
        assert_eq!(w.parties[0].sign(approval, &list).err(), if good { None } else { Some(Order) });
    }
    assert!(w.coordinator.begin(0b001110101, b"", b"m").is_err());
}

/// Each place that reads a value of the second family has more senders than the degree of this value.
#[test]
fn panels_meet_their_bounds() {
    for (form, t, n, d) in [Form::Three, Form::Two].into_iter().flat_map(|x| [(x, 5, 9, 3), (x, 17, 25, 10)])
    {
        let mut p = Profile::row(form, t, n, d).unwrap();
        p.signers = fixed_signers(&p);
        assert!(p.second_senders() == families::for_signers(&p, p.signers).unwrap().size() + 1);
        for (part, a, k) in (0..2).flat_map(|x| (0..n).flat_map(move |a| (0..n).map(move |k| (x, a, k)))) {
            let panel = p.panel(part, a, k);
            assert!(panel.count_ones() as usize == p.panels[part] && p.panels[part] > d);
            assert!((panel & p.signers).count_ones() as usize > p.cheaters);
            let (garblers, rows) = (p.garblers(k, a), p.row_panel(k, a));
            assert!(garblers & !rows == 0 && rows & !p.signers == 0);
            assert_eq!([garblers, rows].map(|x| x.count_ones() as usize), [t / 2 + 1, t]);
        }
    }
}

/// The reply of a move holds the piece of each member with the factor one. From d + 1 senders it may hold none that two
/// cheaters lack. The move then fails, and has shown them a piece of the key.
#[test]
fn too_few_senders_show_the_key() {
    let p = Profile::row(Form::Three, 5, 9, 3).unwrap();
    let factor = |panel: Set, v: Set| {
        let term = |j: usize| ring::mul(fq::lagrange(panel, j), fq::phi_at(v, j, 0));
        members(panel).into_iter().fold(0, |s, j| ring::add(s, term(j)))
    };
    let bare = |v: &Family, c: Set, k| v.sets().iter().all(|x| x & c != c || factor(p.arc(k, 4), *x) == 0);
    let find = |s: Set| {
        let v = families::for_signers(&p, s).unwrap();
        sets(9, 2, 0).into_iter().find_map(|c| Some((s, c, (0..9).find(|k| bare(&v, c, *k))?)))
    };
    let (signers, cheaters, k) = sets(9, 5, 0).into_iter().find_map(find).unwrap();
    let x = Fixed::new(Form::Three, signers);
    let read = |rules, senders| {
        let (request, reply) = x.recorded(rules);
        let mut known: Vec<_> =
            members(cheaters).iter().flat_map(|j| masks(&x.of(*j).2, &request.name(&[]))).collect();
        known.sort();
        known.dedup();
        let (mut got, from) = (x.piece(&reply, k), p.piece(0, k).0);
        for (v, short, _) in known {
            let by = factor(p.arc(k, senders), v);
            (0..got.len()).for_each(|i| got[i] = ring::add(got[i], ring::mul(by, short[from + i])));
        }
        (0..got.len()).filter(|&i| ring::centre(got[i]) == x.secret[from + i]).count()
    };
    assert_eq!((read(0, 6), read(rule::SENDERS, 4)), (0, p.piece(0, k).1 - p.piece(0, k).0));
}

/// Holders 2 and 7 cheat. Each holder is led to a move for signers in whose family it lies in each member over the two, so
/// that they hold all its seeds. If nobody tests the body, all join, and the first reply shows s_1.
#[test]
fn a_request_names_one_move() {
    let p = Profile::row(Form::Three, 5, 9, 3).unwrap();
    let core = |s| {
        families::for_signers(&p, s)
            .unwrap()
            .sets()
            .iter()
            .filter(|v| *v & 132 == 132)
            .fold(511, |a, v| a & v)
    };
    let of = |j: usize| {
        Fixed::new(Form::Three, sets(9, 5, 0).into_iter().find(|s| core(*s) >> j & 1 == 1).unwrap())
    };
    let x: Vec<_> = (0..9).map(of).collect();
    let own: Vec<_> = (0..9).map(|j| x[j].of(j)).collect();
    let read = |rules| {
        let mut host = Host::new(own[0].0.group(), &own[0].1.terms, x[0].family.signers(), &own[0].2.name)?;
        let new = |j: usize| Mover::without(&own[j].0, (&own[j].1, &own[j].2), &x[j].family, &[1; 64], rules);
        let (mut movers, salts): (Vec<_>, Vec<_>) = (0..9).map(|j| new(j).unwrap()).unzip();
        let mut replies = host.round(&salts)?;
        let rid = Request::decode(&replies[0])?.name(&[]);
        for _ in 0..2 {
            let step = |j: usize| movers[j].step(&own[j].0, (&own[j].1, &own[j].2), &replies[j]);
            replies = host.round(&(0..9).map(step).collect::<Result<Vec<_>, _>>()?)?;
        }
        let mut got: Vec<_> = (0..9).flat_map(|k| x[0].piece(&replies[0], k)).collect();
        for j in 0..9 {
            let known = masks(&Keys::shadow(&x[j].family, &[&x[j].of(2).2, &x[j].of(7).2], j), &rid);
            for (k, (v, short, _)) in (0..9).flat_map(|k| known.iter().map(move |x| (k, x))) {
                let by =
                    (p.arc(k, 6) >> j & 1) * ring::mul(fq::lagrange(p.arc(k, 6), j), fq::phi_at(*v, j, 0));
                let (from, to) = p.piece(0, k);
                (from..to).for_each(|i| got[i] = ring::add(got[i], ring::mul(by, short[i])));
            }
        }
        Ok((0..1280).filter(|&i| ring::centre(got[i]) == x[0].secret[i]).count())
    };
    assert_eq!((read(0), read(rule::MOVE_BODY)), (Err(Order), Ok(1280)));
}

/// On a family for one cheater, with the right pair keys, a move gives the key to each pair of signers.
#[test]
fn the_second_family_bears_all_cheaters() {
    let (x, one) = (Fixed::new(Form::Three, 31), Family::for_signers(9, 1, 3, 31).unwrap());
    let (shares, (first, _)) = x.all();
    let beside = |(a, b): (&Keys, Keys)| {
        let (a, b) = (a.encode(), b.encode());
        sealed(&one, &[&b[..132], &a[132..388], &b[388..b.len() - 64]].concat())
    };
    let second: Vec<_> =
        first.iter().zip(deal_on(&first[0].terms, &one, &[5; 64], &[1; 64]).unwrap()).map(beside).collect();
    let read = |rules| {
        let on = (&first[..], &second[..]);
        let moved = keys::move_key(&mut Meter::new(9), &shares, on, &one, (SEEDS, rules), &mut |_, _| {})?.0;
        let term =
            |j: usize, i| ring::mul(fq::lagrange_at(3, j, 1), moved[j].as_ref().unwrap().points().0[0][i]);
        Ok((0..1280).filter(|&i| ring::centre(ring::add(term(0, i), term(1, i))) == x.secret[i]).count())
    };
    assert_eq!((read(0), read(rule::MOVE_BOUND)), (Err(Order), Ok(1280)));
}

/// A list of one position, to its end. It gives the challenge too.
fn listed(w: &mut World) -> (Play, [i64; 256]) {
    let mut x = Play::fresh(w, w.signers(0), b"m", 1);
    x.round(w).and_then(|_| x.go(w, 1)).and_then(|_| x.go(w, 0)).unwrap();
    let (group, kept) = (w.parties[0].group(), w.coordinator.kept(&x.positions[0].0).unwrap());
    let c =
        view::picked((group, &view::offsets(group)), (&x.mu, &x.shown, &x.first), 0, &kept.w).unwrap().pick.c;
    (x, c)
}

/// The point of holder j, under the accept key that these keys give.
fn unlocked(w: &World, x: &Play, j: usize, keys: &Keys) -> Vec<u8> {
    let (kit, rank) = (x.positions[0].1, (x.signers & ((1 << j) - 1)).count_ones() as usize);
    let want = |i: usize| Want { block: sources::seed(kit.index, j) + 2 * i, slot: 0, owner: 1 << j };
    let got = sources::expand(keys, &w.parties[j].kit(&kit).unwrap().0, &[want(0), want(1)], &[]);
    let (mut key, mut point) = (Vec::new(), x.locked[rank].clone());
    got.own_k[0].plus(&got.own_k[1]).encode(&mut key);
    view::lock(&x.d, 0, j, &key, &mut point);
    point
}

/// The factor of coefficient k of a polynomial in coefficient i of its product with c.
fn turned(c: &[i64; 256], i: usize, k: usize) -> u32 {
    ring::from_signed(if i >= k { c[i - k] } else { -c[256 + i - k] } as i32)
}

/// The point of the response at holder j, from its points of mu and of the key.
fn point(p: &Profile, j: usize, c: &[i64; 256], mut mu: Vec<u32>, lanes: &[Vec<u32>]) -> Vec<u32> {
    for i in 0..1280 {
        let lane = &lanes[i % p.lanes()][i / 256 * 256..];
        let sum = (0..256).fold(0, |s, k| ring::add(s, ring::mul(turned(c, i % 256, k), lane[k])));
        let by = view::lane_weight(p, i % p.lanes(), j);
        mu[i / p.lanes()] = ring::add(mu[i / p.lanes()], ring::mul(by, sum));
    }
    mu
}

/// The weights at a point, from the values at these nodes.
fn weights(nodes: &[u32], at: u32) -> Vec<u32> {
    let factor = |a: u32, b: u32| ring::mul(ring::sub(at, b), fq::inverse(ring::sub(a, b)));
    nodes
        .iter()
        .map(|&a| nodes.iter().filter(|b| **b != a).fold(1, |w, &b| ring::mul(w, factor(a, b))))
        .collect()
}

/// Holders 0 and 1 cheat. They hold all seeds of holder 2, the third one on their line, so they open its bodies and take
/// mu off. At degree f four bodies give s_1.
#[test]
fn a_dealer_deals_at_the_degree_of_the_covering() {
    let p = Profile::row(Form::Three, 7, 9, 3).unwrap();
    let read = |degree| {
        let keys = set_up(&p, Long::Aes, SEEDS);
        let third = Keys::shadow(&families::covering(&p).unwrap(), &[&keys[0], &keys[1]], 2);
        let (shares, secret) = lab::deal_at(&p, &keys, &[1; 64], degree);
        let (mut w, mut rows) = (World::of(shares, keys, SEEDS, (0, 0)), Vec::new());
        w.batch(&mut Meter::new(9), &Body { attempts: 4, kits: 4, coins: 4, short: true, turn: 0 }).unwrap();
        // The point of a lane at holder 2 is a multiple of s_1 plus a known part.
        let by: Vec<_> = (0..4).map(|s| weights(&[Q - 1 - s, 1, 2], 3)).collect();
        let own =
            |j: usize, s: usize, i: usize| ring::mul(by[s][1 + j], w.parties[j].secrets().0.points().0[s][i]);
        let known: Vec<Vec<_>> =
            (0..4).map(|s| (0..1280).map(|i| ring::add(own(0, s, i), own(1, s, i))).collect()).collect();
        for _ in 0..4 {
            let (x, c) = listed(&mut w);
            let (name, shown) =
                (x.positions[0].0, wire::take_residues(&unlocked(&w, &x, 2, &third), 320).unwrap());
            let mu = lab::packed(&p, &third, &w.parties[0].attempt(&name).unwrap().0, name.index);
            let rest = point(&p, 2, &c, mu, &known);
            for t in 0..64 {
                let weight = |s: usize| ring::mul(by[s][0], view::lane_weight(&p, s, 2));
                let left =
                    |k| (0..4).fold(0, |x, s| ring::add(x, ring::mul(weight(s), turned(&c, 4 * t + s, k))));
                let right = |l: usize| ring::sub(shown[64 * l + t], rest[64 * l + t]);
                rows.push((0..256).map(left).chain((0..5).map(right)).collect());
            }
        }
        let found = hand::solve(rows);
        (0..1280).filter(|i| ring::centre(found[i % 256][256 + i / 256]) == secret[*i]).count()
    };
    assert_eq!((read(3), read(2)), (0, 1280));
}

/// Two cheaters hold all second seeds of an honest signer off their line, so they open its bodies. Its point is one that
/// they can form. With mu and the lanes on the covering it shows sums of two values of a refused response.
#[test]
fn mu_comes_from_the_second_family() {
    let (p, inside) = (Profile::row(Form::Three, 5, 9, 3).unwrap(), |c: Set, x: &&Set| *x & c == c);
    let lines = families::covering(&p).unwrap();
    let find = |s: Set| {
        let v = families::for_signers(&p, s).unwrap();
        let line = |c: Set| *lines.sets().iter().find(|x| inside(c, x)).unwrap();
        let shared = |c: Set| v.sets().iter().filter(|x| inside(c, x)).fold(s & !line(c), |all, x| all & x);
        sets(9, 2, 0).into_iter().find(|c| shared(*c) != 0).map(|c| (s, c, line(c), members(shared(c))[0]))
    };
    let (signers, cheaters, line, honest) = sets(9, 5, 0).into_iter().find_map(find).unwrap();
    let (x, [a, b]) = (Fixed::new(Form::Three, signers), [0, 1].map(|i| members(cheaters)[i]));
    let first = |j| Keys::shadow(&lines, &[&x.of(a).1, &x.of(b).1], j);
    let second = Keys::shadow(&x.family, &[&x.of(a).2, &x.of(b).2], honest);
    for rules in [0, rule::SECOND_MU] {
        // Without the rule there are T - d lanes at degree d, and d + 1 signers in each panel.
        let p = Profile { cheaters: 2 + (rules != 0) as usize, signers, ..p };
        let deal = |p: &Profile| lab::deal(p, &x.all().1.0, &SEEDS.get("key", 0, 0)).0;
        let (mut moved, lanes): (Vec<_>, _) = (
            x.moved(SEEDS, &mut |_, _| {}).into_iter().flatten().collect(),
            deal(&Profile { seeds: Sets::Covering, ..p }),
        );
        (0..9).filter(|_| rules != 0).for_each(|j| moved[j].replace(lanes[j].points().0));
        let (own, names, terms) = (moved[honest].points().0.to_vec(), moved[0].names, x.of(0).1.terms);
        let party = |(s, m): (Share, _)| (s.me(), s, m);
        let all = deal(&p).into_iter().zip(moved).map(party);
        let all: Vec<_> =
            all.map(|(j, s, m)| Party::fixed_without(s, (x.of(j).1, x.of(j).2), m, (rules, 0))).collect();
        let mut row = all[0].group().clone();
        row.profile.cheaters = 2;
        let mut coordinator = Coordinator::for_signers(&row, &terms, schedule(&p), &names).unwrap();
        coordinator.serve(&p);
        coordinator.leave_out(rules);
        let mut w = World::around(all, coordinator, SEEDS, terms, 0);
        w.batch(&mut Meter::new(9), &Body { attempts: 15, kits: 15, coins: 15, short: true, turn: 0 })
            .unwrap();
        let (list, c) = (0..15).map(|_| listed(&mut w)).find(|x| x.0.passed().is_none()).unwrap();
        let (name, rid): (Name, _) =
            (list.positions[0].0, w.parties[honest].attempt(&list.positions[0].0).unwrap().0);
        let shown = wire::take_residues(&unlocked(&w, &list, honest, &second), p.bundles()).unwrap();
        let from = if rules == 0 { &second } else { &first(honest) };
        let formed = point(&p, honest, &c, lab::packed(&p, from, &rid, name.index), &own);
        assert_eq!((0..shown.len()).filter(|&t| shown[t] != formed[t]).count(), 640 * (rules != 0) as usize);
        if rules != 0 {
            // The points of the key on the line follow from their seeds after a key generation.
            let of = |j| point(&p, j, &c, lab::packed(&p, &first(j), &rid, name.index), lanes[j].points().0);
            let (on, e) = (members(line), &w.coordinator.kept(&name).unwrap().e);
            let nodes = [Q - 1, Q - 2, on[0] as u32 + 1, on[1] as u32 + 1, on[2] as u32 + 1];
            let (by, known): (_, Vec<_>) =
                (weights(&nodes, honest as u32 + 1), on.iter().map(|j| of(*j)).collect());
            let all: Vec<_> =
                members(signers).iter().map(|&j| unlocked(&w, &list, j, w.parties[j].seeds())).collect();
            let z = response(&p, signers, &all, e).unwrap();
            for t in 0..640 {
                let value =
                    |i: usize| if i < 2 { ring::sub(z[2 * t + i], e[2 * t + i]) } else { known[i - 2][t] };
                assert_eq!(shown[t], (0..5).fold(0, |s, i| ring::add(s, ring::mul(by[i], value(i)))));
            }
        }
    }
}

/// In the wide form no key of a chain opens, so an honest run ends with no signature.
#[test]
fn values_after_the_message_need_the_form_of_the_signers() {
    let x = Fixed::new(Form::Three, 0b101010101);
    for (rules, signs) in [(0, true), (rule::SIGNED_FORM, false)] {
        let (shares, keys) = x.all();
        let mut w = World::moved(&mut Meter::new(9), shares, keys, &x.family, SEEDS).small(9);
        w.parties.iter_mut().for_each(|p| p.leave_out((rules, 0)));
        w.last = 1;
        assert_eq!(w.sign(&mut Meter::new(9), w.signers(0), b"", b"m").is_ok(), signs);
    }
}

/// A row for fixed signers names none until a move has run.
#[test]
fn a_row_that_names_no_signers_has_empty_panels() {
    for (form, t, n, d) in [(Form::Three, 5, 9, 3), (Form::Two, 5, 9, 3), (Form::Two, 17, 25, 10)] {
        let p = Profile::row(form, t, n, d).unwrap();
        let sets = |p: Profile| [p.panel(0, 1, 2), p.panel(1, 1, 2), p.garblers(1, 2), p.row_panel(1, 2)];
        assert!(p.valid() && sets(p) == [0; 4]);
        assert!(sets(Profile { signers: fixed_signers(&p), ..p }).iter().all(|&x| x != 0));
    }
}

#[test]
fn coverings_refuse_late_approval() {
    let late = |t, n, f| Profile::row(Form::Three, t, n, f).unwrap().with_late_approval(true);
    assert!(late(3, 4, 1).valid() && Profile::decode(&late(3, 4, 1).encode()).is_some());
    assert!(!late(7, 9, 3).valid() && Profile::decode(&late(5, 9, 3).encode()).is_none());
}
