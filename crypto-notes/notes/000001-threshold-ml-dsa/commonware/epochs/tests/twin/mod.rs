//! The plain rules against second forms, which are not independent of them, on random and hostile inputs.
//! The runs on rules, key store, search and gathering have a control that spoils the second form, and the rows
//! named twin in tests/mutants.tsv spoil the first form for the others.

mod keys;
mod rules;
mod small;

use crate::pool;
use crate::rules::{Change, Item, Members, Params, Recorded, State, Term, changes, committee};
use bytes::Bytes;
use chain_core::header::{Header, epoch};
use chain_core::{Digest, NONE, committee::quorum, list, vote};
use chain_scheme::{Backend, RustCrypto, Signature, VoteKey};
use commonware_utils::ordered::Map;

type Name = [u8; 2];

/// A generator of test inputs.
pub struct Dice(pub u64);

impl Dice {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    /// True once in n draws.
    pub fn once(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }
}

/// Few keys, names and strings of extra bytes, so that they meet often.
struct World {
    keys: Vec<(<RustCrypto as Backend>::Secret, VoteKey)>,
    params: Params,
    dice: Dice,
}

impl World {
    fn sign(&mut self, key: &VoteKey, domain: &Digest, index: usize, body: &[u8]) -> Signature {
        let secret = &self.keys.iter().find(|(_, public)| public == key).unwrap().0;
        let mut signature = RustCrypto::sign(secret, &vote::message(domain, index, body));
        signature[0] ^= u8::from(self.dice.once(12));
        Signature::new(signature.to_vec().into()).unwrap()
    }

    fn key(&mut self) -> VoteKey {
        self.keys[self.dice.below(self.keys.len())].1.clone()
    }

    fn extra(&mut self) -> Bytes {
        let size = if self.dice.once(12) { self.dice.below(3) } else { self.params.extra };
        vec![self.dice.below(16) as u8; size].into()
    }

    fn place(&mut self, n: usize) -> u32 {
        match self.dice.below(20) {
            0 => u32::MAX,
            1 => n as u32,
            _ => self.dice.below(n) as u32,
        }
    }

    fn item(&mut self, state: &State<Name>) -> Item<Name> {
        let (term, n) = (&state.term, state.term.members.len());
        match (self.dice.below(if state.change.is_some() { 30 } else { 5 }), &state.change) {
            (0, _) => {
                let sequence =
                    self.dice.below(4) as u64 + state.change.as_ref().map_or(0, |r| r.change.sequence);
                let names = 5 + self.dice.below(6) as u8;
                let entry = |i: u8| (!self.dice.once(4)).then_some([0, i]);
                let named: Vec<Name> = (0..names).filter_map(entry).collect();
                let keyed = |world: &mut Self, name: Name| {
                    let sits = term.members.position(&name).is_some();
                    (
                        name,
                        (world.dice.once(if sits { 4 } else { 1 }) ^ world.dice.once(30))
                            .then(|| world.key()),
                    )
                };
                let names = Map::from_iter_dedup(named.into_iter().map(|name| keyed(self, name)));
                let change = Change { sequence, names };
                let count = quorum(n) - usize::from(self.dice.once(8));
                let who: Vec<usize> = (0..count).collect();
                let mut approvals = list::encode_head(n, &who).unwrap();
                for i in who {
                    let body = vote::change(&change.digest());
                    approvals.extend(self.sign(&term.members.values()[i], &term.domain, i, &body).as_ref());
                }
                Item::Change { change, approvals: approvals.into() }
            }
            (1..18, Some(recorded)) => {
                let (position, extra) = (self.place(recorded.ready.len()), self.extra());
                let listed = recorded.change.names.value(position as usize).cloned().flatten();
                let key = listed.unwrap_or_else(|| self.key());
                let body = [&vote::ready(&recorded.digest), &extra[..]].concat();
                Item::Ready {
                    position,
                    signature: self.sign(&key, &term.domain, position as usize, &body),
                    extra,
                }
            }
            _ => {
                let (index, key, extra) = (self.place(n), self.key(), self.extra());
                let running = term.members.value(index as usize).unwrap_or(&key).clone();
                let body = [&vote::post(key.bytes()), &extra[..]].concat();
                let owns = self.params.owned() ^ self.dice.once(15);
                let own = owns.then(|| self.sign(&key, &term.domain, index as usize, &body));
                let signature = self.sign(&running, &term.domain, index as usize, &body);
                Item::Post { index, key, extra, signature, own }
            }
        }
    }
}

fn same(a: &State<Name>, b: &State<Name>) -> bool {
    let term =
        |t: &Term<Name>| (t.origin.encode(), t.domain, t.members.clone(), t.first_epoch, t.extras.clone());
    let recorded = |r: &Recorded<Name>| ((*r.change).clone(), r.digest, r.ready.clone(), r.extras.clone());
    term(&a.term) == term(&b.term)
        && a.term.committee.encode() == b.term.committee.encode()
        && (&a.posts, &a.extras) == (&b.posts, &b.extras)
        && a.change.as_ref().map(recorded) == b.change.as_ref().map(recorded)
}

fn header(params: &Params, parent: &Header, domain: Digest, named: Option<&Members<Name>>) -> Header {
    let next = named.and_then(|members| committee(params, members)).map_or(NONE, |named| named.digest());
    Header { height: parent.height + 1, parent: parent.digest(), domain, next, body: [1; 48] }
}

/// Runs chains under all options. It counts differences, items taken, posts displaced and turns.
fn play(slack: usize) -> [usize; 4] {
    let keys =
        || (0..30).map(|i| RustCrypto::generate(&[i; 32])).map(|(secret, key)| (secret, VoteKey::new(key)));
    let mut seen = [0; 4];
    for options in 0..12u64 {
        let (extra, distinct) = (if options % 6 < 2 { 0 } else { 2 }, options % 6 >= 4);
        let (labelled, addressed) = (options % 2 == 1, options >= 6);
        let (max_members, max_items, max_payload) = (9, 5, 100);
        let (length, refresh, quiet, form) = (4, options % 3, 1, 0);
        let params = Params {
            length,
            refresh,
            quiet,
            extra,
            distinct,
            labelled,
            addressed,
            form,
            max_members,
            max_items,
            max_payload,
        };
        let mut world = World { keys: keys().collect(), params, dice: Dice(options) };
        let members = Map::from_iter_dedup((0..4).map(|i| ([0, i], world.keys[usize::from(i)].1.clone())));
        let next = committee(&params, &members).unwrap().digest();
        let mut tip = Header { height: 0, parent: NONE, domain: NONE, next, body: NONE };
        let extras: Vec<Bytes> = (0..4).filter(|_| extra > 0).map(|i| vec![i; extra].into()).collect();
        let mut state = State::fresh(Term::opened(&params, &tip, members).unwrap().with(&extras));
        let mut waiting = Vec::new();
        for _ in 0..60 {
            let (mut lib, mut alt, mut items) = (state.clone(), state.clone(), Vec::new());
            for _ in 0..6 {
                let item = world.item(&lib);
                let mut agree = lib.clashes(&params, &item) == rules::clashes(&alt, &params, &item)
                    && lib.repeats(&params, &item) == rules::repeats(&alt, &params, &item)
                    && pool::open(&params, &lib, &item) == small::open(&params, &alt, &item)
                    && small::agree_on_scopes(&params, &lib, &item, &mut world.dice);
                if let Item::Change { change, .. } = &item {
                    agree &= change.digest() == rules::digest(change)
                        && lib.admits(&params, change) == rules::admits(&alt, &params, change);
                }
                let posts = lib.posts.iter().flatten().count();
                let taken = lib.apply(&params, &item);
                agree &= taken == rules::apply(&mut alt, &params, &item) && same(&lib, &alt);
                agree &= lib.change.as_ref().is_none_or(|r| {
                    r.ripe() == rules::ripe(r)
                        && r.scope(&lib.term.domain) == rules::scope(r, &lib.term.domain)
                });
                agree &= lib.turn(&params, 9) == rules::turn(&alt, &params, 9, slack);
                agree &= small::agree_on_pools(&params, &state, tip.height + 1, &mut waiting, &item);
                seen[0] += usize::from(!agree);
                seen[1] += usize::from(taken);
                seen[2] += usize::from(lib.posts.iter().flatten().count() < posts);
                if (taken || world.dice.once(30))
                    && items.len() < params.room(tip.height + 1) + world.dice.below(9) / 8
                {
                    items.push(item);
                }
            }
            let ending = epoch(length, tip.height + 1);
            let due = state.turn(&params, ending);
            seen[0] += usize::from(due != rules::turn(&state, &params, ending, slack));
            let mut extras = due.as_ref().map_or(Vec::new(), |next| state.extras_of(&params, next));
            seen[0] += usize::from(
                due.as_ref().is_some_and(|next| extras != rules::extras_of(&state, &params, next)),
            );
            let encoded = |members| committee(&params, members).map(|named| named.encode());
            let was = |members| rules::committee(&params, members).map(|named| named.encode());
            seen[0] += usize::from(due.as_ref().is_some_and(|next| encoded(next) != was(next)));
            let last = (tip.height + 2).is_multiple_of(length);
            let named = due.filter(|_| last ^ world.dice.once(12));
            if world.dice.once(12) {
                extras.reverse();
            }
            if changes(&items) > 1 && !world.dice.once(6) {
                items.clear();
            }
            let mut block = header(&params, &tip, state.term.domain, named.as_ref());
            block.domain[0] ^= u8::from(world.dice.once(20));
            let stepped = state.step(&params, &tip, &block, &items, named.as_ref(), &extras);
            let twin = rules::step(&state, &params, &tip, &block, &items, named.as_ref(), &extras, slack);
            seen[0] += usize::from(stepped.is_some() != twin.is_some());
            if let (Some(stepped), Some(twin)) = (stepped, twin) {
                seen[0] += usize::from(!same(&stepped, &twin));
                seen[3] += usize::from(block.is_turn());
                pool::prune(&mut waiting, &params, &stepped, block.is_turn());
                (state, tip) = (stepped, block);
            }
        }
    }
    seen
}

#[test]
fn the_rules_agree_with_their_twins() {
    let [differ, taken, displaced, turns] = play(0);
    assert_eq!(differ, 0);
    assert!(taken > 200 && displaced > 0 && turns > 5, "{taken} {displaced} {turns}");
    assert!(play(1)[0] > 0, "the control differs");
}
