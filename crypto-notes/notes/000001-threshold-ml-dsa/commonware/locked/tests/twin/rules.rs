use super::alt::rules::{self as alt, Doom, Next, Run};
use super::{Draw, Outcome, compare, same};
use crate::desk::Kept;
use crate::ext::Spread;
use crate::locks::{members, note};
use crate::mocks::Dealt;
use crate::prepare::{rules::*, wire::*};
use crate::record::find;
use bytes::Bytes;
use chain_scheme::{Party, Plain, mocks::parties};
use commonware_cryptography::ed25519::PublicKey;
use commonware_parallel::Sequential;
use commonware_utils::test_rng;
use freshet::prepare::coordinator::{Checking, lives};
use freshet::prepare::{Group, Shape, party::hello};
use freshet::{PK_LEN, SIG_LEN, Setting, card, members::retirement};
use std::{collections::BTreeMap, collections::BTreeSet, sync::Arc};

struct Term {
    parties: Vec<Party<PublicKey, Plain>>,
    group: Arc<Group>,
    shape: Arc<Shape>,
}

impl Term {
    fn new(n: usize) -> Self {
        let parties = parties::<Plain, _>(&mut test_rng(), b"chain", n as u32).0.schemes;
        let (setting, voters) = (Setting::new(n).unwrap(), parties[0].voters());
        let members = members(&setting, voters.committee(), voters.domain()).unwrap();
        let shape =
            Shape { spare_nonces: 1, spare_keys: 1, ..Shape::new(&note(voters.domain(), 9), 1, 2, 2) };
        Term { group: Group::new(&setting, members, &[5; 32]).into(), shape: shape.into(), parties }
    }

    fn both(&self, began: u64, tried: usize) -> (Next, Plan) {
        let (term, epoch, group, shape) = ([1; 8], 9, self.group.clone(), self.shape.clone());
        let next = Next { term, epoch, group, shape, began, tried, carded: BTreeSet::new() };
        let (group, shape, carded) = (self.group.clone(), self.shape.clone(), BTreeSet::new());
        (next, Plan { me: 0, term, epoch, group, shape, began, tried, carded, recorded: None })
    }

    fn signed(&self, i: usize, body: &[u8]) -> Vec<u8> {
        self.parties[i].sign(body).unwrap().1.as_ref().to_vec()
    }

    /// The joins and dealings of all but the last member, from which a coordinator's state is made again and again.
    fn dealings(&self) -> impl Fn(usize) -> Checking {
        let (g, n) = (&*self.group, self.parties.len());
        let (greeted, hellos): (Vec<_>, Vec<_>) =
            (1..=n).map(|i| hello(g, i, &[i as u8; 64], &[0; 32]).unwrap()).unzip();
        let listed = lives(g, &hellos);
        let joined = greeted.into_iter().take(n - 1).enumerate().map(|(i, p)| {
            let (p, keys, body) = p.join(g, &self.shape, &listed, &[i as u8 + 40; 64], &[0; 32]).unwrap();
            (p, [keys, self.signed(i, &body)].concat())
        });
        let (joined, joins): (Vec<_>, Vec<_>) = joined.unzip();
        let requests = Checking::new(g, &self.shape, &listed, &joins).unwrap().1;
        let deal = |(p, request): (freshet::prepare::party::Joined, &Vec<u8>)| {
            p.deal(g, request, &[80; 64], &[0; 32]).unwrap().1
        };
        let deals: Vec<_> = joined.into_iter().zip(&requests).map(deal).collect();
        move |absent| {
            let mut checking = Checking::new(g, &self.shape, &listed, &joins).unwrap().0;
            for (i, deal) in deals.iter().enumerate().filter(|(i, _)| *i != absent) {
                assert!(checking.take(g, i + 1, &deal.front, &deal.back));
            }
            checking
        }
    }
}

fn routes(term: &Term) -> Outcome {
    let (mut draw, n, mut met) = (Draw(12), 7, BTreeMap::new());
    let kinds: Vec<u8> = (0..=37).chain([INVITE; 8]).chain([RETIRE, CARD, RELAY, SUPPLY, 255]).collect();
    for _ in 0..300 {
        let (mut next, mut plan) = term.both(draw.pick(&[0, 100]), draw.pick(&[0, 0, 1, 2, usize::MAX]));
        let head = Head { term: [1; 8], epoch: 9, attempt: draw.below(2) as u8, kind: 0, about: 0 };
        let lead = coordinator(9, head.attempt.into(), n);
        same("coordinator", alt::coordinator(9, head.attempt.into(), n), lead)?;
        let mut run = Run { head, coordinator: lead, seen: BTreeSet::new(), asked: BTreeSet::new() };
        let (mut gate, planned, runs) = (Gate::new(head, lead), !draw.one_in(6), !draw.one_in(3));
        for _ in 0..150 {
            if draw.one_in(6) {
                let (kind, count) = (draw.pick(&kinds), draw.below(4));
                let to: Vec<_> = (0..1 + draw.below(3)).map(|_| draw.below(n)).collect();
                let body: Vec<_> = (0..count).map(|_| draw.below(4) as u8).collect();
                alt::ask(&mut run, &to, kind, &body);
                gate.ask(&to, kind, &body);
            }
            let (kind, about) = (draw.pick(&kinds), draw.pick(&[0, 0, 0, 1, 2, 3]));
            let mut asked = Head { kind, about, ..head };
            match draw.below(24) {
                0 => asked.term[7] = 2,
                1 => asked.epoch += 1,
                2..6 => asked.attempt = draw.below(5) as u8,
                _ => {}
            }
            let most = longest(&term.group, &term.shape, kind);
            let total = draw.pick(&[0, 0, 1, most, most + 1, SIG_LEN, SIG_LEN + 1]);
            let leads = coordinator(asked.epoch, asked.attempt.into(), n);
            let from = draw.pick(&[None, Some(lead), Some(leads), Some(0), Some(3), Some(6)]);
            let (carded, times) = (draw.one_in(8), (draw.pick(&[0, 150, 260, 999]), draw.pick(&[0, 100])));
            same("due", alt::due(&next, times.0, times.1), plan.due(times.0, times.1))?;
            let (a, b) = (planned.then_some(&next), runs.then_some(&run));
            let was = alt::route(a, b, (from, n), asked, total, carded, times);
            let (a, b) = (planned.then_some(&plan), runs.then_some(&gate));
            same("route", was, route(a, b, (from, n), &asked, total, carded, times))?;
            *met.entry(was as u8).or_insert(0) += 1;
            if let (Route::Take, Some(from), true) = (was, from, draw.one_in(2)) {
                if kind == CARD {
                    next.carded.insert(from);
                    plan.carded.insert(from);
                } else {
                    run.seen.insert((from, kind, about));
                    gate.see(from, &asked);
                }
            }
        }
    }
    assert!(met.len() == 5 && met.values().all(|count| *count > 50), "{met:?}");
    Ok(())
}

fn cards_and_calls(term: &Term) -> Outcome {
    let (mut draw, party, voters) = (Draw(13), &term.parties[0], term.parties[0].voters());
    let (mut taken, t) = (0, term.group.setting.t);
    for _ in 0..12 {
        let ((mut next, mut plan), tab) = (term.both(0, 0), draw.array());
        let shape = Shape { views: draw.pick(&[2, 2, 1]), ..Shape::clone(&term.shape) };
        let terms = shape.terms(draw.bytes(PK_LEN));
        let body = card::statement(&term.group.members, &tab, &terms);
        let list = |count| voters.assemble(count, term.parties.iter().filter_map(|p| p.sign(&body))).unwrap();
        let good = [&card::front(&tab, &terms)[..], &list(draw.pick(&[t, t, t - 1]))].concat();
        let (mut calls, mut held) = (Calls { tab, calls: BTreeMap::new() }, BTreeMap::new());
        for _ in 0..10 {
            let (from, bytes) =
                (draw.below(7), if draw.one_in(2) { draw.spoil(&good) } else { good.clone() });
            let passes = plan.card(&Spread(party, &Sequential), from, &bytes);
            same("card", alt::card(&mut next, party, from, &bytes), passes)?;
            same("carded", &next.carded, &plan.carded)?;
            let signer = if draw.one_in(4) { draw.below(7) } else { from };
            let call = term.signed(signer, &retirement(&tab));
            let call = if draw.one_in(4) { draw.spoil(&call) } else { call };
            same("call", alt::call(&mut held, &tab, party, from, &call), calls.take(party, from, &call))?;
            same("calls", &held, &calls.calls)?;
            taken += usize::from(passes);
        }
        let other = draw.array();
        assert!(plan.keeps(&other));
        plan.record(&tab);
        assert!(plan.keeps(&tab) && !plan.keeps(&other) && plan.tried == usize::MAX);
    }
    assert!(taken > 5);
    Ok(())
}

fn files(dealt: &[Dealt]) -> Outcome {
    let mut draw = Draw(14);
    for _ in 0..200 {
        let of = &dealt[draw.below(dealt.len())];
        let (table, holding) = (of.table.bytes(), &of.holdings[draw.below(4)]);
        let table = if draw.one_in(6) { draw.spoil(table) } else { table.to_vec() };
        let mut bytes = file(&table, holding).to_vec();
        same("file", &alt::file(&table, holding)[..], &bytes[..])?;
        match draw.below(6) {
            0 => bytes = draw.spoil(&bytes),
            1 => bytes.truncate(draw.pick(&[0, 47, 48, 51, 52, 53])),
            // A false length under a true digest.
            2 => {
                bytes.truncate(bytes.len() - DIGEST);
                let len = draw.pick(&[0, bytes.len() - 4, bytes.len() - 3, u32::MAX as usize]) as u32;
                bytes[..4].copy_from_slice(&len.to_be_bytes());
                bytes.extend(digest(FILE, &bytes));
            }
            _ => {}
        }
        let (n, len) = (draw.pick(&[4, 4, 4, 3, 7]), draw.pick(&[24, 24, 8, 7, 0]));
        let name = draw.bytes(len);
        let now = read(n, &name, &bytes).map(|(epoch, table, held)| (epoch, table.tab, held.to_vec()));
        same("read", alt::read(n, &name, &bytes).map(|(epoch, table, held)| (epoch, table.tab, held)), now)?;
        let count = draw.below(5);
        let kept: Vec<Kept> =
            (0..count).map(|_| (dealt[draw.below(3)].table.clone(), Vec::new().into())).collect();
        let card = (!draw.one_in(3)).then(|| Bytes::from(of.card()));
        let spare = surplus(&kept, card.as_ref()).map(|at| crate::prepare::rules::name(3, &kept[at].0.tab));
        same("surplus", alt::surplus(3, &kept, card.as_ref()), spare)?;
        same("find", kept.iter().position(|(t, _)| t.tab == of.table.tab), find(&kept, &of.table.tab))?;
    }
    Ok(())
}

fn erasures() -> Outcome {
    let (mut draw, epochs) = (Draw(15), [0, 1, 6, 7, 8, u64::MAX - 1, u64::MAX]);
    let tabs = [[1; 64], std::array::from_fn(|i| 1 + u8::from(i == 63))];
    for _ in 0..4000 {
        let (epoch, tab, other) = (draw.pick(&epochs), draw.pick(&tabs), draw.pick(&epochs));
        same("name", alt::name(epoch, &tab), name(epoch, &tab))?;
        let runs = draw.pick(&[None, Some((other, tab))]);
        let spare = draw.pick(&[None, Some(name(epoch, &tab))]);
        let (doom, rule) = match draw.below(6) {
            0 => (Doom::Begin(epoch, runs), Erasure::begin(epoch, runs)),
            1 => (Doom::Recorded(epoch, tab), Erasure::recorded(epoch, &tab)),
            2 => (Doom::Running(epoch, tab), Erasure::running(epoch, &tab)),
            3 => (Doom::Below(epoch), Erasure::below(epoch)),
            4 => (Doom::Above(epoch), Erasure::above(epoch)),
            _ => (Doom::Surplus(spare.clone()), Erasure::One(spare.unwrap_or_default())),
        };
        let (held, tab) = (draw.pick(&[epoch, other]), draw.pick(&tabs));
        let file = name(held, &tab);
        same("kept", alt::doomed(&doom, held, &file), rule.takes(&file))?;
        let file = &file[..draw.pick(&[0, 7, 8, 71, 72])];
        same("file", alt::erases(&doom, file), rule.takes(file))?;
        let (count, f) = (draw.below(5), draw.below(4));
        let mut named: Vec<u8> = (0..count).map(|_| draw.below(6) as u8).collect();
        if draw.one_in(2) {
            named.sort();
        }
        same("fair", alt::fair(&named, f), fair(&named, f))?;
    }
    Ok(())
}

fn repairs(term: &Term, made: &impl Fn(usize) -> Checking) -> Outcome {
    let (mut draw, setting) = (Draw(16), &term.group.setting);
    for _ in 0..25 {
        let absent = draw.below(9);
        let (mut a, mut b) = (made(absent), made(absent));
        // A second repair starts from what the first one left.
        for _ in 0..3 {
            let mut lack =
                |_| (0..draw.below(4)).map(|_| draw.pick(&[0, 0, 0, 1, 1, 2, 5, 6, 7, 200])).collect();
            let lacks: Vec<Vec<u8>> = (0..7).map(&mut lack).collect();
            let fetched = fetches(&mut b, setting, &lacks);
            let each = fetched.iter().enumerate();
            let pairs = each.clone().flat_map(|(i, l)| l.iter().map(move |l| (i, usize::from(*l)))).collect();
            let sent = each.filter(|(_, l)| !l.is_empty()).map(|(i, l)| (i, l.clone())).collect();
            same("repair", alt::repair(&mut a, setting.n, setting.f, &lacks), (sent, pairs))?;
            let left = |c: &Checking| (1..=7).map(|i| c.front(i).is_empty()).collect::<Vec<_>>();
            same("left out", left(&a), left(&b))?;
        }
    }
    Ok(())
}

#[test]
fn routes_cards_and_calls() {
    let term = Term::new(7);
    compare(&[60, 61, 62, 63], || routes(&term));
    compare(&[64, 65], || cards_and_calls(&term));
}

#[test]
fn files_erasures_and_repairs() {
    let dealt: Vec<_> = (0..3).map(|seed| Dealt::new(4, &[1; 48], 3, 1, &[seed; 32], |_, _| ())).collect();
    compare(&[66, 67, 68], || files(&dealt));
    compare(&[69, 70, 72], erasures);
    let term = Term::new(7);
    let made = term.dealings();
    compare(&[71], || repairs(&term, &made));
}
