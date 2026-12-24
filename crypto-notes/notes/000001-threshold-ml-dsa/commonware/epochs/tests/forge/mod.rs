//! What a holder of keys of the first term can make.

#![allow(dead_code)]

use crate::testnet::{BROADCAST, CERTIFICATES, GOSSIP, Id, Testnet, genesis_seed, key, params};
use bytes::Bytes;
use chain_core::vote;
use chain_epochs::{
    Block, Change, Form, Params,
    rules::{Item, State, Term},
    wire::Message,
};
use chain_scheme::{Digest48, List, Party, RustCrypto, VoteSecret, Voters, simplex::Scheme};
use commonware_codec::{Decode, Encode};
use commonware_consensus::{
    simplex::types::{Certificate, Finalization, Proposal},
    types::{Epoch, Round, View},
};
use commonware_cryptography::{Signer as _, ed25519::PrivateKey};
use commonware_p2p::{Receiver as _, Recipients, Sender as _};
use commonware_runtime::{Spawner as _, Supervisor as _};
use commonware_utils::ordered::Map;
use harness::seed::fixed;

/// The place of member `i` in the first term, for whoever holds `seed`.
pub fn first_term<F>(net: &Testnet<F>, i: usize, seed: &[u8; 32]) -> Option<Party<Id, RustCrypto>> {
    let voters = Voters::new(net.genesis.header().digest(), net.genesis.named()?)?;
    Party::signer(voters, &net.ids[i], VoteSecret::from_seed(seed))
}

/// The list of the signatures of `signers` on `body`.
pub fn list(signers: &[Party<Id, RustCrypto>], body: &[u8]) -> Bytes {
    let signatures = signers.iter().map(|signer| signer.sign(body).unwrap());
    signers[0].voters().assemble(signers.len(), signatures).unwrap()
}

/// A finalization of a block in the first epoch by the first `keys` members.
pub fn finalize<F>(net: &Testnet<F>, block: &Block<Id>, keys: usize) -> Finalization<Scheme<Id>, Digest48> {
    finalize_in(net, 0, block, keys)
}

/// The same in any epoch.
pub fn finalize_in<F>(
    net: &Testnet<F>,
    epoch: u64,
    block: &Block<Id>,
    keys: usize,
) -> Finalization<Scheme<Id>, Digest48> {
    let view = View::new(8 + block.header().height);
    let signers: Vec<_> = (0..keys).map(|i| first_term(net, i, &genesis_seed(i)).unwrap()).collect();
    let digest = Digest48(block.header().digest());
    let proposal = Proposal::new(Round::new(Epoch::new(epoch), view), View::new(4), digest);
    let body = vote::body(&vote::Subject::Finalize(chain_scheme::simplex::proposal(&proposal)));
    Finalization { proposal, certificate: List::new(list(&signers, &body)).unwrap() }
}

/// One peer shows another a block of the first epoch, and a finalization by the first `keys` members.
pub async fn show_final<F: Form<Id, RustCrypto>>(
    net: &Testnet<F>,
    block: &Block<Id>,
    keys: usize,
    (from, to): (usize, usize),
) {
    let finalization = finalize(net, block, keys);
    let to = || Recipients::One(net.ids[to].clone());
    net.channel(from, BROADCAST).await.0.send(to(), block.encode(), false);
    net.sleep(100).await;
    let epoch_zero = [0u8];
    let framed = [&epoch_zero[..], &Certificate::Finalization(finalization).encode()].concat();
    net.channel(from, CERTIFICATES).await.0.send(to(), framed, false);
}

/// A child of `parent` in the first term.
pub fn child(net: &Testnet, parent: &Block<Id>, payload: &'static str) -> Block<Id> {
    let (header, domain) = (parent.header(), net.genesis.header().digest());
    Block::new(&net.params, header.height + 1, header.digest(), domain, vec![], None, payload.into()).unwrap()
}

/// Peer `i` answers each request for a turn by `answer`, given the height and the flag of the request.
pub async fn serve(
    net: &Testnet,
    i: usize,
    mut answer: impl FnMut(u64, bool) -> Message<Id> + Send + 'static,
) {
    let (mut sender, mut receiver) = net.channel(i, GOSSIP).await;
    let params = net.params;
    net.context.child("server").spawn(move |_| async move {
        while let Ok((from, bytes)) = receiver.recv().await {
            if let Ok(Message::Want(above, flag)) = Message::<Id>::decode_cfg(bytes, &params) {
                sender.send(Recipients::One(from), answer(above, flag).encode(), false);
            }
        }
    });
}

/// The chain of the test vectors: four members vote, and a fifth joins at height 3.
pub fn small_chain() -> (Params, Vec<Block<Id>>) {
    let params = params(4, 0);
    let mut ids: Vec<Id> = (0..5).map(|i| PrivateKey::from_seed(i).public_key()).collect();
    ids.sort();
    let first = |i: usize| fixed::<32>("first", i as u64);
    let members = Map::from_iter_dedup((0..4).map(|i| (ids[i].clone(), key(&first(i)))));
    let genesis = Block::genesis(&params, members.clone(), &[7; 32]).unwrap();
    let domain = genesis.header().digest();
    let sign = |members: &Map<Id, _>, i: usize, body: &[u8]| {
        let voters = Voters::<Id, RustCrypto>::new(domain, members).unwrap();
        Party::signer(voters, &ids[i], VoteSecret::from_seed(&first(i))).unwrap().sign(body).unwrap()
    };
    let names = Map::from_iter_dedup((0..5).map(|i| (ids[i].clone(), (i == 4).then(|| key(&first(4))))));
    let change = Change { sequence: 1, names };
    let signatures = (0..3).map(|i| sign(&members, i, &vote::change(&change.digest())));
    let approvals = Voters::<Id, RustCrypto>::new(domain, &members).unwrap().assemble(3, signatures).unwrap();
    let places = change.names.map_values(|_, _| key(&first(4)));
    let signature = sign(&places, 4, &vote::ready(&change.digest())).1;
    let ready = Item::Ready { position: 4, extra: Bytes::new(), signature };
    let post = |i: usize| {
        let key = key(&fixed("next", i as u64));
        let signature = sign(&members, i, &vote::post(key.bytes())).1;
        Item::Post { index: i as u32, key, extra: Bytes::new(), signature, own: None }
    };
    let mut state = State::fresh(Term::opened(&params, genesis.header(), members.clone()).unwrap());
    let mut chain = vec![genesis];
    for items in [vec![Item::Change { change, approvals }], vec![ready, post(0), post(1), post(2)], vec![]] {
        let parent = chain.last().unwrap().header();
        let named = if parent.height == 2 { state.turn(&params, 0) } else { None };
        let payload = Bytes::from_static(b"payload");
        let block =
            Block::new(&params, parent.height + 1, parent.digest(), domain, items, named, payload).unwrap();
        state = state.step(&params, parent, block.header(), block.items(), block.named(), &[]).unwrap();
        chain.push(block);
    }
    (params, chain)
}
