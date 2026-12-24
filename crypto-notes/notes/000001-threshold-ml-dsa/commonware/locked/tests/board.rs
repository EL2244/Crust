//! The form alone: blocks, records, stores and what the actor is told.

use bytes::Bytes;
use chain_core::header::Header;
use chain_epochs::{
    Block, Form, Params,
    rules::{State, Term},
};
use chain_locked::{
    Rule,
    desk::Request,
    locks::members,
    mocks::Dealt,
    service::{self, Started, max_record},
};
use chain_scheme::{Digest48, Party, Plain, VoteSecret, Voters};
use commonware_consensus::simplex::types::{Proposal, Subject};
use commonware_consensus::types::{Epoch, Round, View};
use commonware_cryptography::{
    Digested, Digestible, Signer as _,
    certificate::Scheme as _,
    ed25519::{PrivateKey, PublicKey},
};
use commonware_runtime::{Clock, Runner, Supervisor as _, deterministic};
use commonware_utils::ordered::Map;
use freshet::{Setting, card::statement, members::retirement};
use std::{sync::Arc, time::Duration};

const PARAMS: Params = Params {
    length: 4,
    refresh: 0,
    quiet: 1,
    extra: 0,
    distinct: false,
    labelled: false,
    addressed: true,
    form: 2,
    max_members: 4,
    max_items: 1,
    max_payload: 50_000,
};

struct Chain {
    context: deterministic::Context,
    state: State<PublicKey>,
    parties: Vec<Party<PublicKey, Plain>>,
    node: Started<PublicKey, Plain>,
    lives: u64,
}

async fn start(
    context: &deterministic::Context,
    life: u64,
    filler: usize,
    on: &str,
) -> Started<PublicKey, Plain> {
    let config = service::Config { params: PARAMS, filler, partition: on.into(), patience: Duration::ZERO };
    service::start(context.child("node").with_attribute("life", life), config).await
}

impl Chain {
    async fn new(context: deterministic::Context) -> Self {
        let secrets: Vec<_> = (0..4).map(|i| VoteSecret::<Plain>::from_seed(&[i; 32])).collect();
        let mut ids: Vec<_> = (0..4).map(|i| PrivateKey::from_seed(i).public_key()).collect();
        ids.sort();
        let keys = Map::from_iter_dedup(ids.iter().cloned().zip(secrets.iter().map(|s| s.public().clone())));
        let genesis = Block::genesis(&PARAMS, keys.clone(), &[0; 32]).unwrap();
        let voters = Voters::new(genesis.digest().0, &keys).unwrap();
        let party = |(id, secret)| Party::signer(voters.clone(), id, secret).unwrap();
        let parties = ids.iter().zip(secrets).map(party).collect();
        let state = State::fresh(Term::opened(&PARAMS, genesis.header(), keys).unwrap());
        let mut chain =
            Self { node: start(&context, 0, 0, "board").await, context, state, parties, lives: 0 };
        chain.resume(genesis.header()).await;
        chain
    }

    async fn resume(&mut self, tip: &Header) {
        let resumed = self.node.form.resume(tip, &self.state, &Bytes::new(), &|_| None);
        let load = async {
            let Some(Request::Load(_, reply)) = self.node.requests.recv().await else { panic!("a load") };
            reply.send(()).unwrap();
        };
        futures::join!(resumed, load);
    }

    async fn restart(&mut self, tip: &Header) {
        self.lives += 2;
        // The old node must let go of its store first.
        self.node = start(&self.context, self.lives - 1, 0, &format!("between-{}", self.lives)).await;
        self.context.sleep(Duration::from_millis(5)).await;
        self.node = start(&self.context, self.lives, 0, "board").await;
        self.resume(tip).await;
    }

    fn list(&self, count: usize, body: &[u8]) -> Vec<u8> {
        let signatures = self.parties.iter().filter_map(|party| party.sign(body));
        self.parties[0].voters().assemble(count, signatures).unwrap().to_vec()
    }

    /// The records of a card for this epoch and of its retirement.
    fn records(&self, epoch: u64) -> [Vec<u8>; 2] {
        let term = &self.state.term;
        let dealt = Dealt::new(4, &term.domain, epoch, 1, &[1; 32], |_, _| ());
        let members = members(&dealt.setting, &term.committee, &term.domain).unwrap();
        let vouches = self.list(3, &statement(&members, &dealt.table.tab, &dealt.table.terms));
        [
            [vec![1], dealt.card(), vouches].concat(),
            [vec![2], self.list(2, &retirement(&dealt.table.tab))].concat(),
        ]
    }

    fn child(&self, parent: &Header, turn: bool, record: &[u8]) -> Digested<Block<PublicKey>> {
        let (term, payload) = (&self.state.term, Bytes::copy_from_slice(record));
        let named = turn.then(|| term.members.clone());
        let block =
            Block::new(&PARAMS, parent.height + 1, parent.digest(), term.domain, vec![], named, payload);
        let digest = block.as_ref().unwrap().digest();
        Digested::precomputed(block.unwrap(), digest)
    }

    /// Whether the child passes, and whether it is locked.
    fn step(&self, parent: &Header, record: &[u8]) -> Option<bool> {
        let block = self.child(parent, false, record);
        self.node.form.step(&block, &self.state).then(|| self.node.form.locked(&block.digest().0))
    }

    async fn take(&mut self, parent: &Header, turn: bool, record: &[u8]) -> Header {
        let block = self.child(parent, turn, record);
        assert!(self.node.form.step(&block, &self.state));
        self.node.form.finalized(&block, &self.state, &|_| None).await;
        block.inner().header().clone()
    }

    /// What the actor was told since the last call.
    fn told(&mut self) -> Vec<String> {
        std::iter::from_fn(|| self.node.requests.try_recv().ok())
            .map(|request| match request {
                Request::Load(..) => "load".into(),
                Request::Begin { epoch, .. } => format!("begin {epoch}"),
                Request::Recorded { epoch, .. } => format!("recorded {epoch}"),
                Request::Running { epoch, .. } => format!("running {epoch}"),
                Request::Retire { epoch } => format!("retire {epoch}"),
                Request::Retired { epoch } => format!("retired {epoch}"),
                Request::Erase { below, above } => format!("keep {below} to {above}"),
                Request::Halt(_) => "halt".into(),
            })
            .collect()
    }
}

fn run<F: Future<Output = ()>>(test: impl FnOnce(Chain, Header) -> F) {
    deterministic::Runner::default().start(|context| async move {
        let chain = Chain::new(context).await;
        let genesis = chain.state.term.origin.clone();
        test(chain, genesis).await;
    });
}

#[test]
fn a_member_with_the_holding_of_another_calls_to_retire() {
    for whose in [0, 1] {
        run(move |mut chain, genesis| async move {
            let [card, _] = chain.records(1);
            let one = chain.take(&genesis, false, &card).await;
            let two = chain.take(&one, false, &[0]).await;
            chain.take(&two, false, &[0]).await;
            let dealt = Dealt::new(4, &chain.state.term.domain, 1, 1, &[1; 32], |_, _| ());
            let kept = (dealt.table.clone(), dealt.holdings[whose].clone().into());
            chain.node.desk.lock().kept.insert(1, vec![kept]);
            chain.node.form.scheme(Epoch::new(1), chain.parties[0].clone());
            assert_eq!(chain.told().contains(&"retire 1".into()), whose == 1);
        });
    }
}

#[test]
fn records_decide_which_blocks_are_locked() {
    run(|mut chain, genesis| async move {
        let ([card, calls], [later, _]) = (chain.records(1), chain.records(2));
        let one = chain.take(&genesis, false, &card).await;
        assert_eq!(chain.told(), ["recorded 1"]);
        let two = chain.take(&one, false, &[0]).await;
        assert_eq!([chain.step(&one, &[0]), chain.step(&two, &[0])], [Some(false), Some(false)]);
        let three = chain.take(&two, false, &[0]).await;
        chain.node.form.scheme(Epoch::new(1), chain.parties[0].clone());
        assert_eq!(chain.told(), ["keep 1 to 2", "running 1", "retire 1", "begin 2"]);
        assert_eq!([chain.step(&three, &[0]), chain.step(&three, &calls)], [Some(true), Some(false)]);
        let four = chain.take(&three, false, &calls).await;
        assert_eq!((chain.told(), chain.step(&four, &[0])), (vec!["retired 1".into()], Some(false)));
        let five = chain.take(&four, false, &[0]).await;
        let six = chain.take(&five, false, &[0]).await;
        assert_eq!([chain.step(&five, &later), chain.step(&six, &later)], [None, None]);
        chain.restart(&six).await;
        assert_eq!([chain.step(&six, &[0]), chain.step(&six, &later)], [Some(false), None]);
        chain.node.form.stalled(1);
        assert!(chain.told().is_empty());
    });
}

#[test]
fn a_turn_drops_the_card_and_erases_the_sessions() {
    for turn in [false, true] {
        run(move |mut chain, genesis| async move {
            let one = chain.take(&genesis, false, &chain.records(1)[0]).await;
            let two = chain.take(&one, false, &[0]).await;
            chain.told();
            chain.take(&two, turn, &[0]).await;
            assert_eq!((chain.node.form.card(1).is_none(), chain.told() == ["keep 2 to 1"]), (turn, turn));
            chain.node.form.scheme(Epoch::new(1), chain.parties[0].clone());
            assert_eq!(chain.told()[0], if turn { "keep 2 to 2" } else { "keep 1 to 2" });
            // A card serves its own term alone.
            let other = Voters::new([9; 48], &chain.state.term.members).unwrap();
            chain.node.form.scheme(Epoch::new(1), Party::verifier(other));
            assert_eq!(chain.told().len(), 1);
        });
    }
}

#[test]
fn a_node_with_no_vote_key_keeps_no_session() {
    for signs in [true, false] {
        run(move |mut chain, genesis| async move {
            let one = chain.take(&genesis, false, &chain.records(1)[0]).await;
            let two = chain.take(&one, false, &[0]).await;
            chain.take(&two, false, &[0]).await;
            chain.told();
            let dealt = Dealt::new(4, &chain.state.term.domain, 1, 1, &[1; 32], |_, _| ());
            let kept = (dealt.table.clone(), dealt.holdings[0].clone().into());
            chain.node.desk.lock().kept.insert(1, vec![kept]);
            let verifier = Party::verifier(chain.parties[0].voters().clone());
            let party = if signs { chain.parties[0].clone() } else { verifier };
            let _scheme = chain.node.form.scheme(Epoch::new(1), party);
            let erase = format!("keep {} to 2", if signs { 1 } else { u64::MAX });
            assert_eq!(chain.told()[..2], [erase, "running 1".into()]);
            assert_eq!(Arc::strong_count(&dealt.table), if signs { 4 } else { 2 });
        });
    }
}

#[test]
fn the_holding_ends_at_a_halt_with_its_epoch_and_with_the_next_scheme() {
    for end in ["nothing", "halt", "last block", "turn", "scheme"] {
        run(move |mut chain, genesis| async move {
            let dealt = Dealt::new(4, &chain.state.term.domain, 1, 1, &[1; 32], |_, _| ());
            let mut tip = chain.take(&genesis, false, &chain.records(1)[0]).await;
            tip = chain.take(&tip, false, &[0]).await;
            tip = chain.take(&tip, false, &[0]).await;
            let kept = (dealt.table.clone(), dealt.holdings[0].clone().into());
            chain.node.desk.lock().kept.insert(1, vec![kept]);
            let scheme = chain.node.form.scheme(Epoch::new(1), chain.parties[0].clone());
            for _ in 0..3 {
                tip = chain.take(&tip, false, &[0]).await;
            }
            let payload = Digest48(tip.digest());
            match end {
                "halt" => drop(chain.node.form.halts()),
                "last block" | "turn" => _ = chain.take(&tip, end == "turn", &[0]).await,
                "scheme" => drop(chain.node.form.scheme(Epoch::new(2), chain.parties[0].clone())),
                _ => {}
            }
            let round = Round::new(Epoch::new(1), View::new(1));
            let proposal = &Proposal::new(round, View::new(0), payload);
            // The dealer, the desk and the scheme hold the table, and so does the session with the holding.
            let held = Arc::strong_count(&dealt.table);
            let vote = scheme.sign(Subject::Notarize { proposal });
            let form = vote.map(|vote| vote.signature.get().unwrap().form());
            assert_eq!((form, held), if end == "nothing" { (Some(1), 4) } else { (None, 3) }, "{end}");
            // The end is no fault, so the key still signs.
            let skips = scheme.sign(Subject::Nullify::<Digest48> { round }).is_some();
            assert!(skips && scheme.sign(Subject::Finalize { proposal }).is_some() == (end == "nothing"));
        });
    }
}

#[test]
fn a_term_opens_on_an_empty_board_whatever_is_stored() {
    for opens in [false, true] {
        run(move |mut chain, genesis| async move {
            let one = chain.take(&genesis, false, &chain.records(1)[0]).await;
            let two = chain.take(&one, false, &[0]).await;
            let three = chain.take(&two, false, &[0]).await;
            if opens {
                Arc::get_mut(&mut chain.state.term).unwrap().origin = three.clone();
            }
            chain.restart(&three).await;
            assert_eq!((chain.node.form.card(1).is_none(), chain.step(&three, &[0])), (opens, Some(!opens)));
            let four = chain.take(&three, false, &[0]).await;
            chain.restart(&four).await;
            assert_eq!((chain.node.form.card(1).is_none(), chain.step(&four, &[0])), (opens, Some(!opens)));
        });
    }
}

#[test]
fn a_start_at_a_turn_forgets_the_stored_cards() {
    run(|mut chain, genesis| async move {
        let mut tip = chain.take(&genesis, false, &chain.records(1)[0]).await;
        while tip.height < 7 {
            tip = chain.take(&tip, tip.height == 6, &[0]).await;
        }
        assert!(chain.node.form.card(1).is_some());
        Arc::get_mut(&mut chain.state.term).unwrap().origin = tip.clone();
        chain.restart(&tip).await;
        assert!(chain.node.form.card(1).is_none());
    });
}

#[test]
fn a_restart_tells_of_the_record_again() {
    run(|mut chain, genesis| async move {
        let one = chain.take(&genesis, false, &[0]).await;
        chain.restart(&one).await;
        assert!(chain.told().is_empty());
        let two = chain.take(&one, false, &chain.records(1)[0]).await;
        chain.restart(&two).await;
        assert_eq!(chain.told(), ["recorded 1"]);
    });
}

#[test]
fn a_restart_shows_the_cards_that_serve() {
    for turn in [false, true] {
        run(move |mut chain, genesis| async move {
            let one = chain.take(&genesis, false, &chain.records(1)[0]).await;
            chain.restart(&one).await;
            assert!(chain.node.form.card(1).is_none());
            let two = chain.take(&one, false, &[0]).await;
            let three = chain.take(&two, turn, &[0]).await;
            chain.restart(&three).await;
            assert_eq!(chain.node.form.card(1).is_none(), turn);
        });
    }
}

#[test]
fn no_card_shows_before_the_node_resumes() {
    run(|mut chain, genesis| async move {
        let one = chain.take(&genesis, false, &chain.records(1)[0]).await;
        let two = chain.take(&one, false, &[0]).await;
        let three = chain.take(&two, false, &[0]).await;
        chain.node = start(&chain.context, 1, 0, "between").await;
        chain.context.sleep(Duration::from_millis(5)).await;
        chain.node = start(&chain.context, 2, 0, "board").await;
        assert!(chain.node.form.card(1).is_none());
        // The stored card already serves the check of certificates.
        chain.node.form.scheme(Epoch::new(1), chain.parties[0].clone());
        assert_eq!(chain.told()[..2], ["keep 1 to 2", "running 1"]);
        let mut resumed = chain.node.form.resume(&three, &chain.state, &Bytes::new(), &|_| None);
        assert!(futures::poll!(&mut resumed).is_pending() && chain.node.form.card(1).is_none());
        let Some(Request::Load(_, reply)) = chain.node.requests.recv().await else { panic!("a load") };
        reply.send(()).unwrap();
        resumed.await;
        assert!(chain.node.form.card(1).is_some());
    });
}

#[test]
fn no_stored_card_serves_beside_an_empty_chain_store() {
    run(|mut chain, genesis| async move {
        chain.take(&genesis, false, &chain.records(1)[0]).await;
        chain.node = start(&chain.context, 1, 0, "between").await;
        chain.context.sleep(Duration::from_millis(5)).await;
        chain.node = start(&chain.context, 2, 0, "board").await;
        chain.node.form.fresh();
        chain.node.form.scheme(Epoch::new(1), chain.parties[0].clone());
        assert_eq!(chain.told(), ["keep 2 to 2", "begin 2"]);
    });
}

#[test]
fn a_halt_waits_for_the_actor_and_ends_without_it() {
    run(|mut chain, _| async move {
        let mut halts = chain.node.form.halts();
        assert!(futures::poll!(&mut halts).is_pending());
        let Some(Request::Halt(reply)) = chain.node.requests.recv().await else { panic!("a halt") };
        assert!(futures::poll!(&mut halts).is_pending());
        reply.send(()).unwrap();
        halts.await;
        let service::Started { form, requests, .. } = chain.node;
        drop(requests);
        form.halts().await;
    });
}

#[test]
fn a_block_may_come_again_after_a_crash() {
    run(|mut chain, genesis| async move {
        let card = chain.records(1)[0].clone();
        let one = chain.take(&genesis, false, &[0]).await;
        chain.take(&one, false, &card).await;
        chain.restart(&one).await;
        let two = chain.take(&one, false, &card).await;
        let three = chain.take(&two, false, &[0]).await;
        chain.restart(&two).await;
        assert_eq!(chain.take(&two, false, &[0]).await.digest(), three.digest());
        chain.restart(&three).await;
        assert_eq!(chain.step(&three, &[0]), Some(true));
        // With the store of the chain emptied, the board starts again.
        chain.restart(&genesis).await;
        assert!(chain.node.form.card(1).is_none() && chain.step(&genesis, &card).is_some());
    });
}

#[test]
#[should_panic(expected = "the board does not fit")]
fn a_board_two_blocks_ahead_is_refused() {
    run(|mut chain, genesis| async move {
        let one = chain.take(&genesis, false, &[0]).await;
        let two = chain.take(&one, false, &[0]).await;
        chain.take(&two, false, &[0]).await;
        chain.restart(&one).await;
    });
}

#[test]
#[should_panic(expected = "the board does not fit")]
fn a_board_of_an_earlier_epoch_is_refused() {
    run(|mut chain, genesis| async move { chain.restart(&Header { height: 4, ..genesis }).await });
}

#[test]
#[should_panic(expected = "a card fits a block")]
fn a_filler_that_leaves_no_room_is_refused() {
    run(|chain, _| async move {
        start(&chain.context, 1, PARAMS.max_payload - max_record(4), "one").await;
        start(&chain.context, 2, PARAMS.max_payload - max_record(4) + 1, "two").await;
    });
}

#[test]
fn equal_vote_keys_give_no_session() {
    run(|chain, _| async move {
        let (term, setting) = (&chain.state.term, Setting::new(4).unwrap());
        let keys = term.members.values();
        let copied = [&keys[..3], &keys[..1]].concat();
        let copied = Map::from_parts(term.members.keys().clone(), copied).unwrap();
        let copied = chain_epochs::rules::committee(&PARAMS, &copied).unwrap();
        assert!(members(&setting, &term.committee, &term.domain).is_some());
        assert!(members(&setting, &copied, &term.domain).is_none() && Setting::new(3).is_err());
    });
}
