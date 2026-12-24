//! A corrupt leader lists ML-KEM keys of its own for honest members, at a turn of chain-epochs in the form with
//! prepared seeds (specs/simplex-terms.md, step 2 of Step). No turn ends the next epoch, so its session runs on these
//! keys. The members stay out of it, helpers send capsules to the listed keys, and the leader forms the fields of
//! these places. At f places session and epoch go on only while all cheaters take part.
//! Blocks, posts, Step, the session and the fields are those of the crates, with voters that skip the test of place
//! and run, as the leader needs. Consensus is ideal: a block stands if Step passes, a cheater leads the last height
//! of the term, and an honest leader follows a refusal. Epochs have four heights and empty payloads, so the session
//! runs on an ideal log. The form's own tests of a block do not run, and on a turn they read no extra bytes.
#![cfg(feature = "prepared")]

#[path = "../../prepared/tests/single/mod.rs"]
mod single;

use bytes::Bytes;
use chain_attacks::played;
use chain_core::{KEY, vote};
use chain_epochs::rules::{Item, State, Term};
use chain_epochs::{Block, Members, Params};
use chain_prepared::{LISTING, Opened, Prepared, mocks, service};
use chain_scheme::{Backend, Party, RustCrypto, Signature, VoteKey, VoteSecret, Voters};
use commonware_consensus::simplex::types::Subject;
use commonware_consensus::types::{Epoch, Round, View};
use commonware_cryptography::certificate::{Membership, Scheme as _};
use commonware_cryptography::{Signer as _, ed25519::PrivateKey};
use commonware_parallel::Sequential;
use commonware_utils::{Participant, non_empty, ordered::Map};
use harness::seed::fixed;
use single::{Digest, Id, Side};
use std::{collections::BTreeSet, sync::Arc};
use varve::{Identity, Plan};

const PARAMS: Params = Params {
    length: 4,
    refresh: 2,
    quiet: 1,
    extra: LISTING,
    distinct: false,
    labelled: false,
    addressed: false,
    form: 3,
    max_members: 16,
    max_items: 16,
    max_payload: 1024,
};
const VIEWS: u64 = 16;

fn vote_seed(term: usize, j: usize) -> [u8; 32] {
    fixed("terms-listings/vote", (16 * term + j) as u64)
}

fn vote_key(term: usize, j: usize) -> VoteKey {
    VoteKey::new(RustCrypto::generate(&vote_seed(term, j)).1)
}

/// The keys for sessions that member j draws for a term.
fn own(term: usize, j: usize) -> (Identity, Bytes) {
    service::identity(&fixed("terms-listings/service", (16 * term + j) as u64))
}

/// The keys that the leader draws for place j.
fn made_up(j: usize) -> (Identity, Bytes) {
    service::identity(&fixed("terms-listings/leader", j as u64))
}

struct Chain {
    tip: Block<Id>,
    state: State<Id>,
}

impl Chain {
    /// Adds the block if Step passes on it.
    fn add(&mut self, items: Vec<Item<Id>>, named: (Option<Members<Id>>, Vec<Bytes>)) -> bool {
        let (parent, domain) = (self.tip.header(), self.state.term.domain);
        let block = Block::with_extras(
            &PARAMS,
            parent.height + 1,
            parent.digest(),
            domain,
            items,
            named,
            Bytes::new(),
        )
        .unwrap();
        let next =
            self.state.step(&PARAMS, parent, block.header(), block.items(), block.named(), block.extras());
        next.map(|state| (self.tip, self.state) = (block, state)).is_some()
    }

    fn empty(&mut self, blocks: usize) {
        (0..blocks).for_each(|_| assert!(self.add(vec![], (None, vec![]))));
    }

    /// The post of member j for the second term, signed under its running key and under the posted one.
    fn post(&self, ids: &[Id], j: usize) -> Item<Id> {
        let (key, extra) = (vote_key(1, j), own(1, j).1);
        let body = [&vote::post(key.bytes())[..], &extra].concat();
        let voters = Voters::new(self.state.term.domain, &self.state.term.members).unwrap();
        let party: Party<Id, RustCrypto> =
            Party::signer(voters, &ids[j], VoteSecret::from_seed(&vote_seed(0, j))).unwrap();
        let signed = vote::message(&self.state.term.domain, j, &body);
        let second = RustCrypto::sign(&RustCrypto::generate(&vote_seed(1, j)).0, &signed);
        let signature = party.sign(&body).unwrap().1;
        Item::Post { index: j as u32, key, extra, signature, own: Signature::new(second.to_vec().into()) }
    }
}

/// The last f of n members cheat. All members post for the second term, and the leader of the turn puts ML-KEM keys
/// of its own at the first places.
fn play(n: usize, places: usize) -> String {
    let f = (n - 1) / 3;
    let mut ids: Vec<Id> = (0..n as u64).map(|i| PrivateKey::from_seed(i).public_key()).collect();
    ids.sort();
    let members: Members<Id> = Map::from_iter_dedup((0..n).map(|j| (ids[j].clone(), vote_key(0, j))));
    let first: Vec<Bytes> = (0..n).map(|j| own(0, j).1).collect();
    let tip = Block::genesis_with(&PARAMS, members.clone(), first.clone(), &[0; 32]).unwrap();
    let state = State::fresh(Term::opened(&PARAMS, tip.header(), members).unwrap().with(&first));
    let mut chain = Chain { tip, state };
    chain.empty(3);
    let posts = (0..n).map(|j| chain.post(&ids, j)).collect();
    assert!(chain.add(posts, (None, vec![])));
    chain.empty(2);

    let due = chain.state.turn(&PARAMS, 1).unwrap();
    let posted = chain.state.extras_of(&PARAMS, &due);
    let mut listed = posted.clone();
    (0..places).for_each(|j| listed[j] = [&posted[j][..KEY], &made_up(j).1[KEY..]].concat().into());
    let stands = chain.add(vec![], (Some(due.clone()), listed));
    assert!(stands || chain.add(vec![], (Some(due), posted)));
    chain.empty(3);

    // No turn ends epoch 2, so the session for epoch 3 takes the extra bytes of the term, and a member joins only if
    // they hold its own keys (coming and join in prepared/src/service.rs).
    assert!(chain.state.turn(&PARAMS, 2).is_none());
    let term = &chain.state.term;
    let setup = service::setup(Plan::plain(VIEWS as usize), &term.domain, 3, &term.extras).unwrap();
    let keys: Vec<Identity> = (0..n).map(|j| own(1, j).0).collect();
    let out: Vec<u16> = (0..n).filter(|j| term.extras[*j] != own(1, *j).1).map(|j| j as u16 + 1).collect();
    let done = mocks::session(&setup, &keys, &out, 1);
    let prepared = Arc::new(Prepared { setup: setup.into(), table: done.table });

    let field = |j: usize, held: &Identity, view: u64| {
        let voter = varve::lab::voter(held, j as u16 + 1, &prepared.table.head, &prepared.table.capsules);
        let (names, me) = (term.members.keys().clone(), Membership::Signer(Participant::new(j as u32)));
        let side =
            Side::new(Epoch::new(3), names, Some(me), prepared.clone(), voter, Opened::default()).unwrap();
        side.sign(Subject::<Digest>::Nullify { round: Round::new(Epoch::new(3), View::new(view)) })
    };
    let seed = |fields: Vec<_>| {
        let names = term.members.keys().clone();
        let reader =
            Side::new(Epoch::new(3), names, None, prepared.clone(), None, Opened::default()).unwrap();
        reader.assemble(non_empty![@fields.into_iter()], &Sequential).ok()?.seed
    };
    // The least number of honest fields on which cheaters and leader open the seed of a view, by the crate's own
    // opening. The judge opens it from the fields of all members that can vote.
    let needed = |view: u64| {
        let honest: Vec<_> = (0..n - f).filter_map(|j| field(j, &keys[j], view)).collect();
        let cheaters: Vec<_> = (n - f..n).filter_map(|j| field(j, &keys[j], view)).collect();
        let leader: Vec<_> = (0..places).filter_map(|j| field(j, &made_up(j).0, view)).collect();
        let true_seed = seed([&honest[..], &cheaters[..]].concat()).unwrap();
        (0..=honest.len())
            .find(|k| seed([&leader[..], &cheaters[..], &honest[..*k]].concat()) == Some(true_seed))
    };
    let needs = needed(1).unwrap();
    assert!((2..=VIEWS).all(|view| needed(view) == Some(needs)));
    let voting = (0..n - f).filter(|j| field(*j, &keys[*j], 1).is_some()).count();
    line(stands, voting, needs)
}

fn line(stands: bool, voting: usize, needs: usize) -> String {
    let turn = if stands { "stands" } else { "is refused" };
    format!(
        "the turn {turn}; honest members with a field: {voting}; honest fields still needed for a seed: {needs}"
    )
}

#[test]
fn a_leader_lists_its_own_keys() {
    for (n, f) in [(4, 1), (7, 2), (10, 3)] {
        for places in BTreeSet::from([0, 1, f]) {
            let name = format!("N = {n}, f = {f}, keys of the leader in its block: {places}");
            played(&name, &play(n, places), &line(places == 0, n - f, f + 1));
        }
    }
}
