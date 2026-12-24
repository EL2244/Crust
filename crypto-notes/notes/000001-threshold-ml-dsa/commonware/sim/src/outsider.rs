//! The attackers: an outsider that floods leaders, and corrupt validators that withhold messages.
use crate::{
    fabric::Fabric,
    probe::{Observer, Only, Probe},
};
use commonware_codec::{Copying, ReadExt};
use commonware_consensus::{
    simplex::elector::{Elector, Mode},
    types::{Epoch, Round, View},
};
use commonware_cryptography::{PublicKey, certificate::Scheme};
use commonware_utils::{channel::mpsc, sync::Mutex};
use std::{
    future::Future,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering::Relaxed},
    },
};

/// An observer of certificates, and the task that floods. The outsider holds no key.
///
/// The outsider learns a certificate when the first validator does, and its flood lands after the given
/// time. It floods the leader of the view that begins and, where the order is public, the next leader.
pub fn outsider<S: Scheme, E: Elector<S>>(
    elector: E,
    fabric: Arc<Fabric>,
    reaction: u64,
) -> (Observer<S>, impl Future<Output = ()> + Send + 'static) {
    let (orders, mut pending) = mpsc::unbounded_channel();
    let (state, clock) = (Mutex::new((elector, View::zero())), fabric.clone());
    let observer = move |view: View, certificate: &S::Certificate| {
        let (elector, highest) = &mut *state.lock();
        if view > *highest {
            *highest = view;
            let round = |view| Round::new(Epoch::zero(), view);
            let mut targets = vec![elector.elect(round(view.next()), E::Mode::input(Some(certificate)))];
            targets.extend(E::Mode::early().map(|input| elector.elect(round(view.next().next()), input)));
            let _ = orders.send((clock.now() + reaction, targets));
        }
    };
    let task = async move {
        let mut flooded = Vec::new();
        while let Some((at, targets)) = pending.recv().await {
            fabric.sleep_until(at).await;
            let targets: Vec<usize> = targets.into_iter().map(|target| target.get() as usize).collect();
            targets.iter().for_each(|&target| fabric.flood(target, true));
            flooded.iter().filter(|old| !targets.contains(old)).for_each(|&old| fabric.flood(old, false));
            flooded = targets;
        }
    };
    (Arc::new(observer), task)
}

/// Whether a message is this validator's own proposal.
fn proposes(probe: &Probe, channel: usize, message: &[u8]) -> bool {
    let view = || Round::read(&mut Copying(&message[1..])).map_or(0, |round| round.view().get());
    channel == 0 && message[0] == 0 && view() == probe.led.load(Relaxed)
}

/// What the last f validators show, so that only validator 0 can notarize a block that one of them proposes.
///
/// They show all to each other. A proposal and its block go to n - 2f honest validators, other votes to
/// notarize or to skip go to validator 0, votes to finalize go to all, and nothing else leaves.
pub fn one_holder<P: PublicKey>(members: Vec<P>, probe: Arc<Probe>) -> Only<P> {
    let (n, f) = (members.len(), (members.len() - 1) / 3);
    assert!(f >= 2, "beside one such validator others notarize too");
    Arc::new(move |channel, message| {
        let honest = match (channel, message[0]) {
            (4, _) => n - 2 * f,
            _ if proposes(&probe, channel, message) => n - 2 * f,
            (0, 2) => n - f,
            (0, _) => 1,
            _ => 0,
        };
        members[..honest].iter().chain(&members[n - f..]).cloned().collect()
    })
}

/// A validator that votes and never shows a proposal.
pub fn mute<P: PublicKey>(members: Vec<P>, probe: Arc<Probe>) -> Only<P> {
    Arc::new(
        move |channel, message| {
            if channel == 4 || proposes(&probe, channel, message) { Vec::new() } else { members.clone() }
        },
    )
}

/// A validator that sends nothing once the flag is set.
pub fn stops<P: PublicKey>(members: Vec<P>, stopped: Arc<AtomicBool>) -> Only<P> {
    Arc::new(move |_, _| if stopped.load(Relaxed) { Vec::new() } else { members.clone() })
}
