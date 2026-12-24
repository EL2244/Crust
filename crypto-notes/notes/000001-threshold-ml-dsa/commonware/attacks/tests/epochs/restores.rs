//! Stores that are cut, lost or put back, against the nodes of chain-epochs.

use crate::net::{Bag, Files, Log, Net, What, key, params, skips, yes};
use chain_attacks::played;
use chain_core::{evidence, vote::Subject};
use chain_scheme::simplex::proposal;
use commonware_runtime::{Runner as _, deterministic::Runner};
use commonware_utils::Participant;
use mldsa::keccak::Xof;

#[derive(Clone, Copy, PartialEq)]
enum Event {
    Restart,
    Cut,
    LostEarly,
    Lost,
    Empty,
    YoungCopy,
    OldCopy,
    BothCopies,
    KeyCopy,
    KeyCopyOnEmpty,
    FirstKey,
    KeysOfTheTermBefore,
}

/// Four members, of which 3 is corrupt. Members 0 and 1 see a block notarized and vote to finalize it, while 2 and 3
/// vote to skip its view. Then member 0 stops, the event strikes its stores, and it starts again.
#[test]
fn a_member_returns() {
    let twice = "it votes, evidence against it yes, two blocks pass at one height yes";
    let silent = "it has erased its key, evidence against it no, two blocks pass at one height no";
    let plays = [
        (
            Event::Restart,
            "a restart on whole stores",
            "it votes, evidence against it no, two blocks pass at one height no",
        ),
        (Event::Cut, "the end of the record of votes is cut off", twice),
        (Event::LostEarly, "the record of votes is lost in the first interval", silent),
        (Event::Lost, "the record of votes is lost later", silent),
        (Event::Empty, "the chain store is lost", silent),
        (Event::YoungCopy, "a copy of the chain store from within the interval", twice),
        (Event::OldCopy, "a copy of the chain store from before the interval", silent),
        (Event::BothCopies, "copies of both stores from before the interval", twice),
        (Event::KeyCopy, "a copy of the key store alone, from before the interval", silent),
        (Event::KeyCopyOnEmpty, "the same on an empty chain store", silent),
        (
            Event::FirstKey,
            "a copy of the key store from before the first start, on an empty chain store",
            twice,
        ),
        (
            Event::KeysOfTheTermBefore,
            "a copy of the key store from the term before, on an empty chain store",
            twice,
        ),
    ];
    for (event, name, wanted) in plays {
        Runner::seeded(41).start(|context| async move {
            let later = event == Event::KeysOfTheTermBefore;
            let params = if later { params(30, 1) } else { params(1000, 0) };
            let (mut net, mut bag) = (Net::new(context, params, 4, 4).await, Bag::default());
            let installed = net.keys(0).await;
            net.start_all(0..4).await;
            // The counters rise at each 500 ms, so the copies are made just after a rise, or just after the start.
            net.sleep(if event == Event::LostEarly { 10 } else { 1010 }).await;
            let before = net.keys(0).await;
            if later {
                net.pass(&[0, 1, 2, 3], 0).await;
            }
            bag.take(&net.keys(3).await);
            let (status, height) = (net.status(0).await.unwrap(), net.tip(0).await + 3);
            let origin = net.block(0, status.origin.height).await;
            net.rule(move |from, to, what, log| skips(height, &[0, 1], from, to, what, log));
            let (chain, keys, votes) = (net.chain(0).await, net.keys(0).await, net.copy_votes(0, 0).await);
            let first = move |log: &Log| log.at(height).next().map(|(_, block)| block.clone());
            let voted =
                |log: &Log| log.finalizes(&first(log)?.header().digest()).map(|(_, votes)| votes.len());
            assert!(net.sees(5, |log| voted(log) == Some(2)).await);
            if !matches!(event, Event::LostEarly | Event::YoungCopy) {
                net.sleep(1200).await;
            }
            net.stop(0).await;
            // Its votes in lower views would make its peers block it, so the network drops them.
            let view = net.log(|log| log.finalizes(&first(log)?.header().digest())).unwrap().0.round.view();
            net.rule(move |from, to, what, log| {
                let lower = match what {
                    What::Notarize(p, ..) | What::Finalize(p, ..) => p.round.view() < view,
                    What::Nullify(_, at, ..) => *at < view.get(),
                    _ => false,
                };
                skips(height, &[0, 1], from, to, what, log) && !lower
            });
            match event {
                Event::Restart => {}
                Event::Cut => net.put(&[net.votes(0, 0)], &cut(net.copy_votes(0, 0).await, &votes)).await,
                Event::LostEarly | Event::Lost => net.put(&[net.votes(0, 0)], &Files::new()).await,
                Event::Empty => net.empty(0),
                Event::YoungCopy | Event::OldCopy => net.put_chain(0, &chain).await,
                Event::BothCopies => {
                    net.put_chain(0, &chain).await;
                    net.put_keys(0, &keys).await;
                }
                Event::KeyCopy => net.put_keys(0, &keys).await,
                Event::KeyCopyOnEmpty | Event::FirstKey | Event::KeysOfTheTermBefore => {
                    net.empty(0);
                    let first = if event == Event::FirstKey { &installed } else { &keys };
                    net.put_keys(0, if later { &before } else { first }).await;
                }
            }
            net.start(0, later).await;
            let moved = net.within(20, &[2], |s| s.tip.height >= height).await;

            let (skipped, term, own) = (net.log(first).unwrap(), net.term(&origin), Participant::new(0));
            let (finalized, votes) = net.log(|log| log.finalizes(&skipped.header().digest())).unwrap();
            let (.., nullify) = net.log(|log| log.view_of(&skipped.header().digest())).unwrap();
            let skip = Subject::Nullify { epoch: height / params.length, view: view.get() };
            let accused = nullify.get(&own).is_some_and(|second| {
                let (subject, first) = (Subject::Finalize(proposal(&finalized)), votes[&own].as_ref());
                evidence::check(&term.committee, &term.domain, 0, &subject, first, &skip, second.as_ref())
            });
            let forked = moved && {
                let kept = net.block(2, height).await;
                kept.header().digest() != skipped.header().digest()
                    && net.client_steps(&bag, &origin, &kept)
                    && net.client_steps(&bag, &origin, &skipped)
            };
            let signer = net.status(0).await.unwrap().signer;
            let state = if signer { "it votes" } else { "it has erased its key" };
            let gave = format!(
                "{state}, evidence against it {}, two blocks pass at one height {}",
                yes(accused),
                yes(forked)
            );
            played(name, &gave, wanted);
            // Where nothing was gained, the chain goes on with the notarized block once all messages arrive.
            if !moved {
                net.rule(|_, _, _, _| true);
                net.reach(&[1, 2], height + 3).await;
                assert_eq!(net.block(2, height).await.header().digest(), skipped.header().digest());
            }
        });
    }
}

/// Nobody is corrupt. While member 0 is down, a seed is written into the place of the next key in one file of its key
/// store. A writer that reads the file also sets the number of the write and the digest at its end.
#[test]
fn a_planted_key() {
    for reads in [true, false] {
        Runner::seeded(42).start(|context| async move {
            let mut net = Net::new(context, params(10, 2), 4, 4).await;
            net.start_all(0..4).await;
            net.reach(&[0], 3).await;
            net.stop(0).await;
            let mut files = net.keys(0).await;
            // The number, 112 bytes of names, three places of 65 bytes, the domain of the next key, notes, the digest.
            let (file, next, drawn) = (&mut files[0].2, 120 + 65, 120 + 195);
            file[next] = 1;
            file[next + 1..next + 33].copy_from_slice(&[9; 32]);
            file[drawn..drawn + 48].copy_from_slice(&net.genesis.header().digest());
            if reads {
                file[6] += 1;
                let end = file.len() - 48;
                let (body, digest) = file.split_at_mut(end);
                Xof::labelled(b"simplex-terms/keys").with(body).finish().squeeze(digest);
            }
            net.put_keys(0, &files).await;
            net.start(0, false).await;
            net.pass(&[0, 1, 2, 3], 0).await;
            let seated = net.status(1).await.unwrap().members.values()[0] == key(&[9; 32]);
            let name = if reads { "a writer that reads the file" } else { "a blind writer" };
            played(
                name,
                &format!("the member posts the key {}", yes(seated)),
                &format!("the member posts the key {}", yes(reads)),
            );
        });
    }
}

/// The files of `now` that stood in `before`, at their length of that time.
fn cut(now: Files, before: &Files) -> Files {
    let length = |name: &[u8]| before.iter().find(|(_, old, _)| old == name).map(|(.., bytes)| bytes.len());
    now.into_iter()
        .filter_map(|(at, name, bytes)| Some((at, name.clone(), bytes[..length(&name)?].to_vec())))
        .collect()
}
