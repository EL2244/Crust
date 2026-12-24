//! The steps that a node takes as a client: the walk at its first start, and the wait after a halt.

use crate::block::Block;
use crate::directory::Directory;
use crate::form::Form;
use crate::node::{Runtime, Turns, voters};
use crate::rules::{Members, Params, State, Term};
use crate::search::{Fate, Said, Search, enter, fate};
use crate::store::{Keys, Previous, Snapshot};
use crate::wire::{Message, Turn};
use chain_core::{Digest, client::Client, header::epoch};
use chain_scheme::{Backend, Digest48, Party};
use commonware_codec::{Decode, Encode};
use commonware_consensus::{simplex::types::Finalization, types::Epoch};
use commonware_cryptography::{Digestible, PublicKey, certificate::Verifier};
use commonware_macros::select;
use commonware_p2p::{Receiver, Recipients, Sender};
use commonware_parallel::Strategy;
use commonware_runtime::Clock;
use commonware_storage::archive::Archive;
use std::{collections::BTreeMap, time::Duration};
use tracing::warn;

/// A walk to the newest turn that peers show. Each turn needs a quorum of attestations, is kept and goes to
/// `Keys::settle`. Hidden turns leave the node in an old term, under the specification's first limit. Once no
/// peer has given the block of a turn, the members on both sides of the newest turn are asked for it too.
#[allow(clippy::too_many_arguments)]
pub(crate) async fn walk<E, P, B, F, T, S, R>(
    context: &mut E,
    (params, form, strategy, tick): (&Params, &F, &T, Duration),
    (peers, directory, trusted): (&[P], &mut dyn Directory<P>, Option<Term<P>>),
    (me, keys): (&P, &mut Keys<E>),
    mut snapshot: Snapshot<P>,
    mut turns: Turns<E, P>,
    (sender, receiver): &mut (S, R),
) -> (Snapshot<P>, Turns<E, P>)
where
    E: Runtime,
    P: PublicKey,
    B: Backend,
    F: Form<P, B>,
    T: Strategy,
    S: Sender<PublicKey = P>,
    R: Receiver<PublicKey = P>,
{
    let first = trusted.as_ref().unwrap_or(&snapshot.state.term);
    let client = Client::start(params.length, &first.origin, &first.committee.encode());
    let mut client = client.expect("the origin names its committee");
    if trusted.is_some() {
        // The turns below the trusted one are skipped, and keys that they retired must go too.
        let genesis = &snapshot.state.term;
        keys.settle::<B>(genesis.members.get_value(me), &genesis.origin, false).await;
        keys.skip::<B>(first.members.get_value(me), &first.origin).await;
    }
    keys.settle::<B>(first.members.get_value(me), &first.origin, false).await;
    // The newest turn, and the term that it ended.
    let mut newest: Option<(Turn<P>, Digest, Members<P>)> = None;
    let mut members = first.members.clone();
    let mut search = Search::new(peers.len());
    let (mut late, mut known, mut vain) = (Late::default(), peers.to_vec(), false);
    loop {
        // The search ends when all peers in a row show nothing new, and one of them has said so. A silent
        // peer is asked twice, since it may have used up its answers for this interval. After two silent rounds above
        // a turn the members are asked too, in one round that the first such word ends.
        search.restart();
        let (mut rounds, mut wide) = (0, None);
        while !peers.is_empty() {
            let peer = wide.map_or(&peers[search.peer()], |at| &known[at]);
            let (peer, request) = ((peer, &known[..]), (client.height(), false));
            let mut answer = ask(context, (params, tick), peer, request, &mut late, sender, receiver).await;
            if answer.is_none() {
                answer = ask(context, (params, tick), peer, request, &mut late, sender, receiver).await;
            }
            let said = matches!(answer, Some(Message::Nothing(above)) if above == client.height());
            let mut moved = false;
            for turn in &late.turns(answer) {
                let domain = *client.domain();
                if enter(&mut client, params, &turn.header, &turn.attestations, &turn.members) {
                    let key = Digest48(*client.domain());
                    keys.settle::<B>(turn.members.get_value(me), &turn.header, false).await;
                    turns = turns.put_sync(turn.header.height, key, turn).await.expect("the turn is stored");
                    let ended = std::mem::replace(&mut members, turn.members.clone());
                    newest = Some((turn.clone(), domain, ended));
                    moved = true;
                }
            }
            if moved {
                search.restart();
                rounds = 0;
                continue;
            }
            if let Some(at) = wide {
                if said {
                    break;
                }
                wide = Some(at + 1).filter(|next| *next < known.len());
                continue;
            }
            let ended = search.passed(said, late.nothing == Some(client.height()));
            let below = trusted.is_some() && newest.is_none();
            if below && search.round() {
                warn!("no peer shows a turn above the trusted one, and the node cannot start below it");
            }
            if ended && !below {
                break;
            }
            rounds += usize::from(search.round());
            if let Some((turn, _, ended)) = newest.as_ref().filter(|_| rounds == 2) {
                known = holders(directory, (peers, me), turn, ended);
                (rounds, wide, vain) = (0, Some(0), true);
            }
        }
        let Some((turn, domain, ended)) = newest.clone() else { return (snapshot, turns) };
        let ends = Epoch::new(epoch(params.length, turn.header.height));
        let scheme = form.stored(ends, Party::verifier(voters::<P, B>(domain, &ended)));
        // If no peer holds the block of this turn, the search for later turns starts again.
        if vain {
            known = holders(directory, (peers, me), &turn, &ended);
        }
        for peer in &known {
            let (peer, request) = ((peer, &known[..]), (turn.header.height - 1, true));
            let answer = ask(context, (params, tick), peer, request, &mut late, sender, receiver).await;
            for answer in answer.into_iter().chain(std::mem::take(&mut late.held).into_values()) {
                if let Message::Turn(_, floor, block) = answer
                    && let Ok(block) = Block::<P>::decode_cfg(block, params)
                    && block.digest().0 == *client.domain()
                    && let Ok(finalization) = Finalization::<F::Scheme, Digest48>::decode_cfg(
                        floor.clone(),
                        &scheme.certificate_codec_config(),
                    )
                    && finalization.proposal.payload.0 == *client.domain()
                    && finalization.proposal.round.epoch() == ends
                    && finalization.verify(context, &scheme, strategy)
                {
                    let term = Term::opened(params, &turn.header, turn.members).expect("the client took it");
                    snapshot.state = State::fresh(term.with(block.extras()));
                    snapshot.peers_at = turn.header.height;
                    snapshot.header = turn.header;
                    snapshot.previous = Some(Previous {
                        domain,
                        members: ended,
                        attestation: None,
                        floor,
                        payload: block.payload().clone(),
                    });
                    return (snapshot, turns);
                }
            }
            context.sleep(tick).await;
        }
        vain = true;
    }
}

/// The bootstrap peers, then the members that `turn` names and those of the term that it ends, who hold its block if
/// they follow the chain. The network learns of them under the number that all nodes give the turn. It dials the
/// named members if it knows their addresses, and the others must dial this node.
fn holders<P: PublicKey>(
    directory: &mut dyn Directory<P>,
    (bootstrap, me): (&[P], &P),
    turn: &Turn<P>,
    ended: &Members<P>,
) -> Vec<P> {
    directory.track(turn.header.height, turn.members.keys(), ended.keys().clone(), bootstrap);
    let mut peers = bootstrap.to_vec();
    for member in turn.members.iter().chain(ended.iter()) {
        if member != me && !peers.contains(member) {
            peers.push(member.clone());
        }
    }
    peers
}

/// A node that has stopped inside a term waits for the attested turn that ends it, and then brings
/// its keys to the next term.
pub(crate) async fn retire<E, P, B, S, R>(
    context: &E,
    (params, tick, me): (&Params, Duration, &P),
    (term, bootstrap): (&Term<P>, &[P]),
    keys: &mut Keys<E>,
    (sender, receiver): &mut (S, R),
) where
    E: Runtime,
    P: PublicKey,
    B: Backend,
    S: Sender<PublicKey = P>,
    R: Receiver<PublicKey = P>,
{
    let client = Client::start(params.length, &term.origin, &term.committee.encode());
    let mut client = client.expect("the origin names its committee");
    let peers: Vec<P> = term.members.iter().chain(bootstrap).filter(|peer| *peer != me).cloned().collect();
    let mut late = Late::default();
    for peer in peers.iter().cycle() {
        let (peer, request) = ((peer, &peers[..]), (term.origin.height, false));
        let answer = ask(context, (params, tick), peer, request, &mut late, sender, receiver).await;
        for turn in late.turns(answer) {
            if enter(&mut client, params, &turn.header, &turn.attestations, &turn.members) {
                keys.settle::<B>(turn.members.get_value(me), &turn.header, false).await;
                return;
            }
        }
        context.sleep(tick).await;
    }
}

/// Late answers: for each peer one turn with a block and one with none, and the last nothing of any peer.
struct Late<P: PublicKey> {
    held: BTreeMap<P, Message<P>>,
    bare: BTreeMap<P, Turn<P>>,
    nothing: Option<u64>,
    /// The height at which each peer last let a request of the search lapse. What it then says may answer that request.
    lapsed: BTreeMap<P, u64>,
}

impl<P: PublicKey> Default for Late<P> {
    fn default() -> Self {
        Self { held: BTreeMap::new(), bare: BTreeMap::new(), nothing: None, lapsed: BTreeMap::new() }
    }
}

impl<P: PublicKey> Late<P> {
    /// The turn of an answer, then the late turns with no block.
    fn turns(&mut self, answer: Option<Message<P>>) -> Vec<Turn<P>> {
        let asked = if let Some(Message::Turn(turn, ..)) = answer { Some(turn) } else { None };
        asked.into_iter().chain(std::mem::take(&mut self.bare).into_values()).collect()
    }
}

/// Asks one of the peers for the first turn above a height, and waits one tick for an answer that fits. Answers of
/// the peers to earlier requests go to `late`, and do not cut the wait short.
async fn ask<E: Clock, P: PublicKey>(
    context: &E,
    (params, tick): (&Params, Duration),
    (peer, peers): (&P, &[P]),
    (above, floor): (u64, bool),
    late: &mut Late<P>,
    sender: &mut impl Sender<PublicKey = P>,
    receiver: &mut impl Receiver<PublicKey = P>,
) -> Option<Message<P>> {
    sender.send(Recipients::One(peer.clone()), Message::<P>::Want(above, floor).encode(), false);
    let deadline = context.current() + tick;
    loop {
        select! {
            _ = context.sleep_until(deadline) => {
                if !floor {
                    late.lapsed.insert(peer.clone(), above);
                }
                return None;
            },
            received = receiver.recv() => {
                let Ok((from, bytes)) = received else { return futures::future::pending().await };
                let (asked, known) = (from == *peer, peers.contains(&from));
                let Some(answer) = (asked || known).then(|| Message::decode_cfg(bytes, params).ok()).flatten() else {
                    continue;
                };
                let said = match &answer {
                    Message::Nothing(height) => Said::Nothing(*height),
                    Message::Turn(turn, _, block) => Said::Turn(turn.header.height, !block.is_empty()),
                    _ => Said::Other,
                };
                let lapsed = late.lapsed.get(peer) == Some(&above);
                match (fate(asked, lapsed, known, above, floor, said), answer) {
                    (Fate::Fits, answer) => return Some(answer),
                    (Fate::Held, answer) => drop(late.held.insert(from, answer)),
                    (Fate::Bare, Message::Turn(turn, ..)) => drop(late.bare.insert(from, turn)),
                    (Fate::Noted, _) => late.nothing = Some(above),
                    _ => {}
                }
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bytes::Bytes;
    use chain_core::{KEY, NONE, header::Header};
    use chain_scheme::VoteKey;
    use commonware_cryptography::{Signer as _, ed25519::PrivateKey};

    #[test]
    fn the_holders_of_a_block_are_named_once() {
        let mut ids: Vec<_> = (0..7).map(|i| PrivateKey::from_seed(i).public_key()).collect();
        ids.sort();
        let named = |at: &[usize]| at.iter().map(|i| ids[*i].clone()).collect::<Vec<_>>();
        let members =
            |at| Members::from_iter_dedup(named(at).into_iter().map(|id| (id, VoteKey::new([0; KEY]))));
        let header = Header { height: 5, parent: NONE, domain: NONE, next: NONE, body: NONE };
        let turn = Turn { header, attestations: Bytes::new(), members: members(&[1, 2, 3]) };
        let asked = holders(&mut (), (&named(&[5, 2]), &ids[3]), &turn, &members(&[0, 1, 3]));
        assert_eq!(asked, named(&[5, 2, 1, 0]));
    }
}
