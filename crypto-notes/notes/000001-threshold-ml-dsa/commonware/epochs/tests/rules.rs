//! The rules of membership, with no network. Each refusal has a twin that passes.

mod testnet;

use bytes::Bytes;
use chain_core::{NONE, vote};
use chain_epochs::{
    Block, Change, Members, Params,
    rules::{Item, State, Term},
};
use chain_scheme::{Backend, Party, RustCrypto, Signature, VoteKey, VoteSecret, Voters};
use commonware_codec::{Decode, Encode};
use commonware_consensus::BoundedBlock;
use commonware_cryptography::{Signer as _, ed25519::PrivateKey};
use commonware_utils::ordered::Map;
use harness::seed::fixed;
use testnet::{Id, genesis_seed, key, params};

fn ids(n: usize) -> Vec<Id> {
    let mut ids: Vec<Id> = (0..n as u64).map(|i| PrivateKey::from_seed(i).public_key()).collect();
    ids.sort();
    ids
}

fn fresh(i: usize) -> [u8; 32] {
    fixed("chain-epochs/fresh-key", i as u64)
}

/// A committee of the first seven of nine identities, at genesis.
struct Chain {
    params: Params,
    ids: Vec<Id>,
    genesis: Block<Id>,
    state: State<Id>,
}

impl Chain {
    fn new(refresh: u64, launch: u64) -> Chain {
        let (params, ids) = (params(4, refresh), ids(9));
        let members = Map::from_iter_dedup((0..7).map(|i| (ids[i].clone(), key(&genesis_seed(i)))));
        let genesis = Block::genesis(&params, members.clone(), &fixed("launch", launch)).unwrap();
        let state = State::fresh(Term::opened(&params, genesis.header(), members).unwrap());
        Chain { params, ids, genesis, state }
    }

    fn party(&self, i: usize) -> Party<Id, RustCrypto> {
        let voters = Voters::new(self.state.term.domain, &self.state.term.members).unwrap();
        Party::signer(voters, &self.ids[i], VoteSecret::from_seed(&genesis_seed(i))).unwrap()
    }

    fn post(&self, i: usize, key: VoteKey) -> Item<Id> {
        let (_, signature) = self.party(i).sign(&vote::post(key.bytes())).unwrap();
        Item::Post { own: None, extra: Bytes::new(), index: i as u32, key, signature }
    }

    fn names(&self, sequence: u64, names: &[usize], keyed: &[usize]) -> Change<Id> {
        let entry = |i: &usize| (self.ids[*i].clone(), keyed.contains(i).then(|| key(&fresh(*i))));
        Change { sequence, names: Map::from_iter_dedup(names.iter().map(entry)) }
    }

    fn approve(&self, change: &Change<Id>, by: &[usize]) -> Item<Id> {
        let body = vote::change(&change.digest());
        let signatures = by.iter().map(|i| self.party(*i).sign(&body).unwrap());
        let approvals = self.party(0).voters().assemble(by.len(), signatures).unwrap();
        Item::Change { change: change.clone(), approvals }
    }

    fn ready(&self, change: &Change<Id>, i: usize, seed: &[u8; 32]) -> Item<Id> {
        let position = change.names.position(&self.ids[i]).unwrap();
        let signed = vote::message(&self.state.term.domain, position, &vote::ready(&change.digest()));
        let signature = RustCrypto::sign(&RustCrypto::generate(seed).0, &signed);
        Item::Ready {
            extra: Bytes::new(),
            position: position as u32,
            signature: Signature::new(signature.to_vec().into()).unwrap(),
        }
    }

    fn apply(&mut self, item: &Item<Id>) -> bool {
        self.state.apply(&self.params, item)
    }

    fn post_all(&mut self, members: impl IntoIterator<Item = usize>) {
        for i in members {
            assert!(self.apply(&self.post(i, key(&fresh(i)))));
        }
    }

    fn block(&self, parent: &Block<Id>, items: Vec<Item<Id>>, named: Option<Members<Id>>) -> Block<Id> {
        let (height, digest) = (parent.header().height + 1, parent.header().digest());
        Block::new(&self.params, height, digest, self.state.term.domain, items, named, Bytes::new()).unwrap()
    }

    fn step(&self, parent: &Block<Id>, block: &Block<Id>) -> Option<State<Id>> {
        self.state.step(&self.params, parent.header(), block.header(), block.items(), block.named(), &[])
    }
}

/// A post on a chain where addresses count, with a second signature by the key of `holder`.
fn owned(chain: &Chain, i: usize, posted: &[u8; 32], holder: &[u8; 32]) -> Item<Id> {
    let Item::Post { index, key, extra, signature, .. } = chain.post(i, key(posted)) else { unreachable!() };
    let signed = vote::message(&chain.state.term.domain, i, &vote::post(key.bytes()));
    let own = RustCrypto::sign(&RustCrypto::generate(holder).0, &signed);
    Item::Post { index, key, extra, signature, own: Signature::new(own.to_vec().into()) }
}

#[test]
fn a_labelled_chain_takes_no_copied_or_repeated_key() {
    no_copied_or_repeated_key(true);
}

#[test]
fn the_rule_on_addresses_also_runs_with_no_labels() {
    let mut plain = Chain::new(1, 0);
    assert!(plain.apply(&plain.post(2, key(&fresh(2)))) && plain.apply(&plain.post(3, key(&fresh(2)))));
    no_copied_or_repeated_key(false);
}

fn no_copied_or_repeated_key(labelled: bool) {
    let mut chain = Chain::new(1, 0);
    assert!(!chain.apply(&owned(&chain, 2, &fresh(2), &fresh(2))), "no second signature on a plain chain");
    (chain.params.labelled, chain.params.addressed) = (labelled, !labelled);
    assert!(!chain.apply(&chain.post(2, key(&fresh(2)))), "no second signature");
    assert!(!chain.apply(&owned(&chain, 3, &fresh(2), &fresh(3))), "a copy ahead of the holder's post");
    let Item::Post { own, .. } = owned(&chain, 2, &fresh(2), &fresh(2)) else { unreachable!() };
    let Item::Post { index, key: copy, extra, signature, .. } = chain.post(3, key(&fresh(2))) else {
        unreachable!()
    };
    assert!(!chain.apply(&Item::Post { index, key: copy, extra, signature, own }), "the holder's signature");
    assert!(chain.apply(&owned(&chain, 2, &fresh(2), &fresh(2))));
    assert!(!chain.apply(&owned(&chain, 3, &fresh(2), &fresh(2))), "a shared key that is posted");
    assert!(!chain.apply(&owned(&chain, 3, &genesis_seed(4), &genesis_seed(4))), "a shared key that sits");
    assert!(chain.apply(&owned(&chain, 3, &genesis_seed(3), &genesis_seed(3))), "the member's own key");

    // A mark displaces a post with its address, yields to a sitting key, and bars later posts.
    let mut change = chain.names(1, &[0, 1, 2, 3, 7, 8], &[7, 8]);
    let entry = |(id, listed): (&Id, &Option<VoteKey>)| {
        (id.clone(), if *id == chain.ids[8] { Some(key(&fresh(2))) } else { listed.clone() })
    };
    change.names = Map::from_iter_dedup(change.names.iter_pairs().map(entry));
    assert!(chain.apply(&chain.approve(&change, &[0, 1, 2, 3, 4])));
    assert!(chain.state.posts[2].is_some() && chain.apply(&chain.ready(&change, 8, &fresh(2))));
    assert!(chain.state.posts[2].is_none() && chain.state.posts[3].is_some());
    assert!(chain.apply(&chain.ready(&change, 7, &fresh(7))));
    assert!(!chain.apply(&owned(&chain, 1, &fresh(7), &fresh(7))), "a marked key");
    assert!(chain.apply(&owned(&chain, 1, &fresh(1), &fresh(1))));
    change.sequence = 2;
    change.names = change.names.map_values(|_, listed| listed.as_ref().map(|_| key(&genesis_seed(5))));
    assert!(chain.apply(&chain.approve(&change, &[0, 1, 2, 3, 4])));
    assert!(!chain.apply(&chain.ready(&change, 7, &genesis_seed(5))), "a listed key that sits");
}

#[test]
fn distinct_extra_bytes_are_not_repeated_under_another_name() {
    let mut chain = Chain::new(0, 0);
    let held: Vec<Bytes> = (0..7u8).map(|i| Bytes::from(vec![i])).collect();
    let term = Term::opened(&chain.params, chain.genesis.header(), chain.state.term.members.clone());
    chain.state = State::fresh(term.unwrap().with(&held));
    let post = |chain: &Chain, i: usize, extra: u8| {
        let (key, extra) = (key(&fresh(i)), Bytes::from(vec![extra]));
        let (_, signature) = chain.party(i).sign(&[&vote::post(key.bytes()), &extra[..]].concat()).unwrap();
        Item::Post { own: None, extra, index: i as u32, key, signature }
    };
    let start = chain.state.clone();
    assert!(chain.apply(&post(&chain, 0, 1)) && chain.apply(&post(&chain, 2, 1)), "copies pass by default");
    (chain.state, chain.params.distinct) = (start, true);
    for (member, extra, passes) in [(0, 1, false), (0, 0, true), (1, 9, true), (2, 9, false), (2, 10, true)] {
        assert_eq!(chain.apply(&post(&chain, member, extra)), passes);
    }
    let change = chain.names(1, &[0, 1, 2, 3, 4, 7, 8], &[7, 8]);
    assert!(chain.apply(&chain.approve(&change, &[0, 1, 2, 3, 4])));
    let mark = |chain: &Chain, i: usize, extra: u8| {
        let (position, extra) = (change.names.position(&chain.ids[i]).unwrap(), Bytes::from(vec![extra]));
        let body = [&vote::ready(&change.digest()), &extra[..]].concat();
        let signed = vote::message(&chain.state.term.domain, position, &body);
        let signature = RustCrypto::sign(&RustCrypto::generate(&fresh(i)).0, &signed);
        Item::Ready {
            position: position as u32,
            extra,
            signature: Signature::new(signature.to_vec().into()).unwrap(),
        }
    };
    for (name, extra, passes) in [(7, 3, false), (7, 9, true), (8, 9, false), (8, 11, true)] {
        assert_eq!(chain.apply(&mark(&chain, name, extra)), passes);
    }
    assert!(chain.state.posts[1].is_none() && chain.state.posts[2].is_some(), "a mark displaces a post");
    assert!(!chain.apply(&post(&chain, 3, 11)) && chain.apply(&post(&chain, 3, 12)));
    let later = chain.names(2, &[0, 1, 2, 3, 4, 5, 6], &[]);
    assert!(!chain.apply(&post(&chain, 1, 9)));
    assert!(chain.apply(&chain.approve(&later, &[0, 1, 2, 3, 4])));
    assert!(chain.apply(&post(&chain, 1, 9)), "a displaced post returns under a new change");
}

#[test]
fn the_first_post_of_a_member_stands() {
    let mut chain = Chain::new(1, 0);
    assert!(chain.apply(&chain.post(2, key(&fresh(2)))));
    assert!(!chain.apply(&chain.post(2, key(&fresh(3)))));
    assert_eq!(chain.state.posts[2], Some(key(&fresh(2))));
}

#[test]
fn a_post_counts_for_its_signer_and_term_alone() {
    let mut chain = Chain::new(1, 0);
    let Item::Post { key: posted, signature, .. } = chain.post(2, key(&fresh(2))) else { unreachable!() };
    for index in [3, 7, u32::MAX] {
        assert!(!chain.apply(&Item::Post {
            own: None,
            extra: Bytes::new(),
            index,
            key: posted.clone(),
            signature: signature.clone()
        }));
    }
    assert!(!chain.apply(&Item::Post {
        own: None,
        extra: Bytes::new(),
        index: 2,
        key: key(&fresh(3)),
        signature: signature.clone()
    }));
    let other_launch = Chain::new(1, 1).post(2, posted.clone());
    assert!(!chain.apply(&other_launch));
    assert!(chain.apply(&Item::Post { own: None, extra: Bytes::new(), index: 2, key: posted, signature }));
}

#[test]
fn a_copied_key_shuts_no_member_out() {
    let mut chain = Chain::new(1, 0);
    assert!(chain.apply(&chain.post(6, key(&fresh(0)))));
    chain.post_all(0..6);
    let next = chain.state.turn(&chain.params, 0).unwrap();
    assert_eq!(next.values()[0], key(&fresh(0)));
    assert_eq!(next.values()[6], key(&fresh(0)));
}

#[test]
fn a_forced_turn_waits_for_its_epoch_and_for_all_but_f_fresh_keys() {
    let mut chain = Chain::new(2, 0);
    chain.post_all(0..4);
    assert!(chain.state.turn(&chain.params, 1).is_none());
    // A member that posts its running key again still carries it.
    assert!(chain.apply(&chain.post(4, key(&genesis_seed(4)))));
    assert!(chain.state.turn(&chain.params, 1).is_none());
    chain.post_all(5..6);
    assert!(chain.state.turn(&chain.params, 0).is_none());
    let next = chain.state.turn(&chain.params, 1).unwrap();
    assert_eq!(next.values()[3], key(&fresh(3)));
    assert_eq!(next.values()[6], key(&genesis_seed(6)));
    for refresh in [0, u64::MAX] {
        let mut never = Chain::new(refresh, 0);
        never.post_all(0..7);
        assert!(never.state.turn(&never.params, 1000).is_none());
    }
}

#[test]
fn a_change_needs_a_quorum_a_rising_number_and_keys_for_newcomers() {
    let mut chain = Chain::new(0, 0);
    let change = chain.names(5, &[0, 1, 2, 7], &[7]);
    assert!(!chain.apply(&chain.approve(&change, &[0, 1, 2, 3])));
    assert!(!chain.apply(&chain.approve(&change, &[0, 1, 2, 3, 4, 5])));
    assert!(!chain.apply(&chain.approve(&chain.names(5, &[0, 1, 2, 7], &[]), &[0, 1, 2, 3, 4])));
    assert!(!chain.apply(&chain.approve(&chain.names(5, &[0, 1, 2], &[]), &[0, 1, 2, 3, 4])));
    assert!(!chain.apply(&Chain::new(0, 1).approve(&change, &[0, 1, 2, 3, 4])));
    let Item::Change { approvals, .. } = chain.approve(&change, &[0, 1, 2, 3, 4]) else { unreachable!() };
    let other = chain.names(5, &[0, 1, 2, 8], &[8]);
    assert!(!chain.apply(&Item::Change { change: other, approvals: approvals.clone() }));
    assert!(chain.apply(&Item::Change { change, approvals }));
    for (sequence, counts) in [(4, false), (5, false), (6, true)] {
        let later = chain.names(sequence, &[0, 1, 2, 8], &[8]);
        assert_eq!(chain.apply(&chain.approve(&later, &[2, 3, 4, 5, 6])), counts);
    }
}

#[test]
fn an_approval_asks_more_than_a_block() {
    let mut chain = Chain::new(0, 0);
    let approves =
        |chain: &Chain, height, change: &Change<Id>| chain.state.approves(&chain.params, height, change);
    let numbered = |chain: &Chain, sequence| chain.names(sequence, &[0, 1, 2, 7], &[7]);
    let top = u64::MAX;
    for (height, sequence, passes) in
        [(0, 1, true), (0, 2, false), (4, 5, true), (4, 6, false), (top - 2, top, false), (top, top, true)]
    {
        assert_eq!(approves(&chain, height, &numbered(&chain, sequence)), passes, "{height} {sequence}");
    }
    assert!(!approves(&chain, 9, &chain.names(5, &[0, 1, 2, 7], &[])), "a newcomer with no key");
    for (held, passes) in [(0, false), (1, true), (6, false)] {
        let mut change = numbered(&chain, 5);
        let list = |id: &Id, listed: &Option<VoteKey>| {
            if *id == chain.ids[1] { Some(key(&genesis_seed(held))) } else { listed.clone() }
        };
        change.names = change.names.map_values(list);
        assert_eq!(approves(&chain, 9, &change), passes, "the key of member {held}");
        assert!(chain.state.clone().apply(&chain.params, &chain.approve(&change, &[0, 1, 2, 3, 4])));
    }
    for name in [0, 1, 2, 7] {
        let mut change = numbered(&chain, 5);
        let list = |id: &Id, listed: &Option<VoteKey>| {
            if *id == chain.ids[name] { Some(key(&genesis_seed(6))) } else { listed.clone() }
        };
        change.names = change.names.map_values(list);
        assert!(!approves(&chain, 9, &change), "the key of member 6 for {name}");
    }
    // A block takes any higher number that a quorum has signed.
    assert!(chain.apply(&chain.approve(&numbered(&chain, 5), &[0, 1, 2, 3, 4])));
    assert!(!approves(&chain, 9, &numbered(&chain, 5)) && approves(&chain, 9, &numbered(&chain, 6)));
    assert!(chain.apply(&chain.approve(&numbered(&chain, top), &[0, 1, 2, 3, 4])));
}

#[test]
fn a_change_waits_for_ready_marks_and_for_the_posts_of_those_who_stay() {
    let mut chain = Chain::new(0, 0);
    let change = chain.names(1, &[0, 1, 2, 3, 7, 8], &[3, 7, 8]);
    assert!(!chain.apply(&chain.ready(&change, 7, &fresh(7))));
    assert!(chain.apply(&chain.approve(&change, &[0, 1, 2, 3, 4])));
    assert!(!chain.apply(&chain.ready(&change, 7, &fresh(8))));
    assert!(!chain.apply(&chain.ready(&change, 0, &genesis_seed(0))));
    assert!(chain.apply(&chain.ready(&change, 7, &fresh(7))));
    assert!(!chain.apply(&chain.ready(&change, 7, &fresh(7))));
    assert!(chain.apply(&chain.ready(&change, 8, &fresh(8))));
    chain.post_all(0..1);
    // A thief of member 3's running key has posted for it. The key that the change lists goes first.
    assert!(chain.apply(&chain.post(3, key(&fresh(100)))));
    assert!(chain.state.turn(&chain.params, 0).is_none());
    assert!(chain.apply(&chain.ready(&change, 3, &fresh(3))));
    let next = chain.state.turn(&chain.params, 0).unwrap();
    let expected = [fresh(0), genesis_seed(1), genesis_seed(2), fresh(3), fresh(7), fresh(8)];
    assert_eq!(next.values(), expected.map(|seed| key(&seed)));

    // With three carried keys the same change is held, and a new change clears the marks.
    chain.state.posts[0] = None;
    assert!(chain.state.turn(&chain.params, 0).is_none());
    chain.post_all(0..1);
    let again = Change { sequence: 2, ..change.clone() };
    assert!(chain.apply(&chain.approve(&again, &[0, 1, 2, 3, 4])));
    assert!(chain.state.turn(&chain.params, 0).is_none());
    assert!(!chain.apply(&chain.ready(&change, 7, &fresh(7))));
    assert!(chain.apply(&chain.ready(&again, 7, &fresh(7))));
}

#[test]
fn a_block_seats_the_committee_that_is_due_at_the_last_height_alone() {
    let mut chain = Chain::new(1, 0);
    let posts = |from, to| (from..to).map(|i| chain.post(i, key(&fresh(i)))).collect::<Vec<_>>();
    let (first, late) = (posts(0, 6), posts(6, 7));
    let one = chain.block(&chain.genesis, first, None);
    chain.state = chain.step(&chain.genesis, &one).unwrap();
    let due = chain.state.turn(&chain.params, 0).unwrap();
    assert!(chain.step(&one, &chain.block(&one, vec![], Some(due.clone()))).is_none());
    let two = chain.block(&one, vec![], None);
    assert!(chain.step(&one, &two).is_some());
    assert!(chain.step(&chain.genesis, &two).is_none());

    assert!(chain.step(&two, &chain.block(&two, vec![], None)).is_none());
    assert!(chain.step(&two, &chain.block(&two, late, Some(due.clone()))).is_none());
    let other = due.map_values(|id, held| if *id == chain.ids[6] { key(&fresh(6)) } else { held.clone() });
    assert!(chain.step(&two, &chain.block(&two, vec![], Some(other))).is_none());
    let turn = chain.block(&two, vec![], Some(due));
    let next = chain.step(&two, &turn).unwrap();
    assert_eq!(next.term.domain, turn.header().digest());
    assert_eq!(next.term.first_epoch, 1);

    // The next block names the new domain, and a post of the old term no longer counts.
    let stale = chain.block(&turn, vec![], None);
    let replay = chain.post(6, key(&fresh(6)));
    chain.state = next;
    assert!(chain.step(&turn, &stale).is_none());
    assert!(chain.step(&turn, &chain.block(&turn, vec![], None)).is_some());
    assert!(!chain.apply(&replay));
}

#[test]
fn the_cap_on_carried_keys_is_that_of_the_old_committee() {
    let mut chain = Chain::new(0, 0);
    // Seven shrink to four: the old f is 2, and the new one is 1.
    let change = chain.names(1, &[0, 1, 2, 3], &[]);
    assert!(chain.apply(&chain.approve(&change, &[0, 1, 2, 3, 4])));
    chain.post_all(0..1);
    assert!(chain.state.turn(&chain.params, 0).is_none());
    chain.post_all(1..2);
    assert!(chain.state.turn(&chain.params, 0).is_some());
}

#[test]
fn the_cap_on_carried_keys_does_not_grow_with_the_committee() {
    let mut chain = Chain::new(0, 0);
    // Four grow to seven: the old f is 1, and the new one is 2.
    let members = chain.state.term.members.iter_pairs().take(4).map(|(id, key)| (id.clone(), key.clone()));
    let members = Map::from_iter_dedup(members);
    let genesis = Block::genesis(&chain.params, members.clone(), &[0; 32]).unwrap();
    chain.state = State::fresh(Term::opened(&chain.params, genesis.header(), members).unwrap());
    let change = chain.names(1, &[0, 1, 2, 3, 4, 5, 6], &[4, 5, 6]);
    assert!(chain.apply(&chain.approve(&change, &[0, 1, 2])));
    for i in 4..7 {
        assert!(chain.apply(&chain.ready(&change, i, &fresh(i))));
    }
    chain.post_all(0..2);
    assert!(chain.state.turn(&chain.params, 0).is_none());
    chain.post_all(2..3);
    assert!(chain.state.turn(&chain.params, 0).is_some());
}

#[test]
fn constants_out_of_range_make_no_chain() {
    let chain = Chain::new(0, 0);
    let members = || chain.state.term.members.clone();
    assert!(chain.genesis.starts(&chain.params));
    assert!(!chain.genesis.starts(&Params { max_items: 9, ..chain.params }));
    assert!(!chain.genesis.starts(&Params { form: 1, ..chain.params }));
    assert!(!chain.genesis.starts(&Params { labelled: true, ..chain.params }));
    assert!(!chain.genesis.starts(&Params { addressed: true, ..chain.params }));
    let all = Params { addressed: true, labelled: true, form: u32::MAX, ..chain.params };
    let options = Block::genesis(&all, members(), &[0; 32]).unwrap().payload().slice(88..);
    assert_eq!(options[..], [0, 0, 0, 7, 255, 255, 255, 254]);
    let extra = Params { extra: 2, ..chain.params };
    let extras = (0..members().len() as u8).map(|i| Bytes::from(vec![0, i])).collect();
    let genesis = Block::genesis_with(&extra, members(), extras, &[0; 32]).unwrap();
    assert!(genesis.starts(&extra) && !genesis.starts(&Params { distinct: true, ..extra }));
    for wrong in [
        Params { quiet: 0, ..chain.params },
        Params { quiet: 4, ..chain.params },
        Params { max_members: 1025, ..chain.params },
        Params { max_items: 0, ..chain.params },
    ] {
        assert!(Block::genesis(&wrong, members(), &[0; 32]).is_none());
    }
}

#[test]
fn a_term_opens_only_on_the_committee_that_its_turn_names() {
    let mut chain = Chain::new(0, 0);
    let members = chain.state.term.members.clone();
    let other = members.map_values(|_, _| key(&fresh(0)));
    assert!(Term::opened(&chain.params, chain.genesis.header(), other).is_none());
    let three = Map::from_iter_dedup(members.iter_pairs().take(3).map(|(id, key)| (id.clone(), key.clone())));
    assert!(Block::genesis(&chain.params, three, &[0; 32]).is_none());
    chain.params.max_members = 7;
    let approvers = [0, 1, 2, 3, 4];
    assert!(!chain.apply(&chain.approve(&chain.names(1, &[0, 1, 2, 3, 4, 5, 6, 7], &[7]), &approvers)));
    assert!(chain.apply(&chain.approve(&chain.names(1, &[0, 1, 2, 3, 4, 5, 7], &[7]), &approvers)));
}

#[test]
fn extra_bytes_are_signed_and_follow_their_key() {
    let mut chain = Chain::new(1, 0);
    chain.params.extra = 2;
    let old: Vec<Bytes> = (0..7).map(|i| Bytes::from(vec![0, i])).collect();
    let members = chain.state.term.members.clone();
    chain.genesis = Block::genesis_with(&chain.params, members.clone(), old.clone(), &[0; 32]).unwrap();
    let term = Term::opened(&chain.params, chain.genesis.header(), members).unwrap();
    chain.state = State::fresh(term.with(&old));
    let post = |chain: &Chain, i: usize, signed: u8, sent: u8| {
        let key = key(&fresh(i));
        let body = [vote::post(key.bytes()), vec![signed, i as u8]].concat();
        let (signature, extra) = (chain.party(i).sign(&body).unwrap().1, vec![sent, i as u8].into());
        let message = vote::message(&chain.state.term.domain, i, &body);
        let own = RustCrypto::sign(&RustCrypto::generate(&fresh(i)).0, &message);
        Item::Post { index: i as u32, key, extra, signature, own: Signature::new(own.to_vec().into()) }
    };
    assert!(!chain.apply(&post(&chain, 0, 1, 2)));
    for i in 0..6 {
        assert!(chain.apply(&post(&chain, i, 1, 1)));
    }
    let mut changed =
        Chain { state: chain.state.clone(), genesis: chain.genesis.clone(), ..Chain::new(1, 0) };
    changed.params = chain.params;
    let change = changed.names(1, &[0, 1, 2, 7], &[7]);
    assert!(changed.apply(&changed.approve(&change, &[0, 1, 2, 3, 4])));
    for (sent, passes) in [(2, false), (1, true)] {
        let body = [vote::ready(&change.digest()), vec![1, 7]].concat();
        let signed = vote::message(&changed.state.term.domain, 3, &body);
        let signature = RustCrypto::sign(&RustCrypto::generate(&fresh(7)).0, &signed);
        let signature = Signature::new(signature.to_vec().into()).unwrap();
        let mark = Item::Ready { position: 3, extra: vec![sent, 7].into(), signature };
        assert_eq!(changed.apply(&mark), passes);
    }
    let due = chain.state.turn(&chain.params, 0).unwrap();
    let extras = chain.state.extras_of(&chain.params, &due);
    assert_eq!((&extras[5][..], &extras[6][..]), (&[1, 5][..], &[0, 6][..]));
    let (one, domain) = (chain.block(&chain.genesis, vec![], None), chain.state.term.domain);
    let two = chain.block(&one, vec![], None);
    for (extras, passes) in [(extras, true), (old, false)] {
        let (parent, named) = (two.header().digest(), (Some(due.clone()), extras));
        let turn = Block::with_extras(&chain.params, 3, parent, domain, vec![], named, Bytes::new()).unwrap();
        let next =
            chain.state.step(&chain.params, two.header(), turn.header(), &[], turn.named(), turn.extras());
        assert_eq!(next.is_some(), passes);
    }
}

/// The state keeps extra bytes for a term, so they must not keep the block or message alive that brought them.
#[test]
fn extra_bytes_hold_no_buffer() {
    let chain = Chain::new(1, 0);
    let (params, extra) = (Params { extra: 2, ..chain.params }, Bytes::from_static(b"ab"));
    let (members, extras) = (chain.state.term.members.clone(), vec![extra.clone(); 7]);
    let apart =
        |bytes: &Bytes, kept: &Bytes| *kept == extra && !bytes.as_ptr_range().contains(&kept.as_ptr());
    let bytes = Block::genesis_with(&params, members, extras, &[0; 32]).unwrap().encode();
    let block = Block::<Id>::decode_cfg(bytes.clone(), &params).unwrap();
    assert!(block.extras().iter().all(|kept| apart(&bytes, kept)));
    let Item::Post { index, key, signature, .. } = chain.post(0, key(&fresh(0))) else { unreachable!() };
    let (own, mark) = (Some(signature.clone()), signature.clone());
    let post = Item::<Id>::Post { index, key, extra: extra.clone(), signature, own };
    for item in [post, Item::Ready { position: 0, extra: extra.clone(), signature: mark }] {
        let bytes = item.encode();
        match Item::<Id>::decode_cfg(bytes.clone(), &params).unwrap() {
            Item::Post { extra, .. } | Item::Ready { extra, .. } => assert!(apart(&bytes, &extra)),
            Item::Change { .. } => unreachable!(),
        }
    }
}

#[test]
fn the_quiet_heights_carry_no_item() {
    let mut chain = Chain::new(0, 0);
    let one = chain.block(&chain.genesis, vec![], None);
    let two = chain.block(&one, vec![chain.post(0, key(&fresh(0)))], None);
    assert!(chain.step(&one, &two).is_some());
    chain.params.quiet = 2;
    assert!(chain.step(&one, &two).is_none());
}

#[test]
fn a_last_block_names_no_committee_when_no_turn_is_due() {
    let chain = Chain::new(0, 0);
    let one = chain.block(&chain.genesis, vec![], None);
    let two = chain.block(&one, vec![], None);
    let same = chain.state.term.members.clone();
    assert!(chain.step(&two, &chain.block(&two, vec![], Some(same))).is_none());
    let three = chain.block(&two, vec![], None);
    assert_eq!(three.header().next, NONE);
    assert!(chain.step(&two, &three).is_some());
}

#[test]
fn a_block_of_height_zero_holds_no_item() {
    let chain = Chain::new(0, 0);
    let bytes = chain.block(&chain.genesis, vec![chain.post(0, key(&fresh(0)))], None).encode();
    let mut lowered = bytes.to_vec();
    lowered[..8].fill(0);
    assert!(Block::<Id>::decode_cfg(bytes, &chain.params).is_ok());
    assert!(Block::<Id>::decode_cfg(Bytes::from(lowered), &chain.params).is_err());
}

#[test]
fn blocks_decode_within_their_bounds() {
    let chain = Chain::new(0, 0);
    let change = |sequence| chain.approve(&chain.names(sequence, &[0, 1, 2, 7], &[7]), &[0, 1, 2, 3, 4]);
    let mut items = vec![change(1)];
    items.extend((0..7).map(|i| chain.post(i, key(&fresh(i)))));
    let block = chain.block(&chain.genesis, items.clone(), None);
    let bytes = block.encode();
    assert!(bytes.len() <= Block::<Id>::max_encode_size(&chain.params));
    let decoded = Block::<Id>::decode_cfg(bytes.clone(), &chain.params).unwrap();
    assert_eq!(decoded.header().encode(), block.header().encode());
    assert_eq!(decoded.encode(), bytes);
    for cut in (0..bytes.len()).step_by(997) {
        assert!(Block::<Id>::decode_cfg(bytes.slice(..cut), &chain.params).is_err());
    }
    let refused =
        |items| Block::<Id>::decode_cfg(chain.block(&chain.genesis, items, None).encode(), &chain.params);
    assert!(refused([items.clone(), items[1..2].to_vec()].concat()).is_err());
    assert!(refused(vec![change(1), change(2)]).is_err());
    assert!(
        chain.step(&chain.genesis, &chain.block(&chain.genesis, vec![change(1), change(2)], None)).is_none()
    );
    let decodes = |height, items, named, payload: usize| {
        let block = Block::new(&chain.params, height, NONE, NONE, items, named, vec![0; payload].into());
        Block::<Id>::decode_cfg(block.unwrap().encode(), &Params { max_payload: 10, ..chain.params }).is_ok()
    };
    let members = || Some(chain.state.term.members.clone());
    assert!(decodes(2, vec![change(1)], None, 10) && !decodes(2, vec![], None, 11));
    assert!(decodes(3, vec![], members(), 0) && !decodes(2, vec![], members(), 0));
    assert!(!decodes(3, vec![change(1)], None, 0));
    assert!(
        Block::<Id>::decode_cfg(chain.genesis.encode(), &Params { max_payload: 0, ..chain.params }).is_ok()
    );
    assert!(
        Block::<Id>::decode_cfg(chain.genesis.encode(), &Params { max_members: 6, ..chain.params }).is_err()
    );
}

#[test]
fn a_genesis_that_repeats_extra_bytes_is_refused_where_they_are_distinct() {
    let chain = Chain::new(1, 0);
    let members = || chain.state.term.members.clone();
    for (last, distinct, starts) in [(6, true, true), (5, true, false), (0, true, false), (5, false, true)] {
        let params = Params { extra: 1, distinct, ..chain.params };
        let extras = |last| [0, 1, 2, 3, 4, 5, last].map(|i| Bytes::from(vec![i])).to_vec();
        assert_eq!(Block::genesis_with(&params, members(), extras(last), &[0; 32]).is_some(), starts);
        let payload = Block::genesis_with(&params, members(), extras(6), &[0; 32]).unwrap().payload().clone();
        let given =
            Block::with_extras(&params, 0, NONE, NONE, vec![], (Some(members()), extras(last)), payload);
        assert_eq!(given.unwrap().starts(&params), starts);
    }
}

#[test]
fn a_genesis_that_repeats_a_key_is_refused_where_addresses_count() {
    let chain = Chain::new(1, 0);
    let members = |last| {
        let seeds = [0, 1, 2, 3, 4, 5, last].map(genesis_seed);
        Map::from_iter_dedup(chain.ids.iter().cloned().zip(seeds.iter().map(key)))
    };
    for (last, addressed, starts) in [(6, true, true), (5, true, false), (0, true, false), (5, false, true)] {
        let params = Params { addressed, ..chain.params };
        assert_eq!(Block::genesis(&params, members(last), &[0; 32]).is_some(), starts);
        let payload = Block::genesis(&params, members(6), &[0; 32]).unwrap().payload().clone();
        let given = Block::new(&params, 0, NONE, NONE, vec![], Some(members(last)), payload);
        assert_eq!(given.unwrap().starts(&params), starts);
    }
}
