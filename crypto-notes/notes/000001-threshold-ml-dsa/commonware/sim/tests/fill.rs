//! A validator that hears no votes draws full answers, which the network must admit.
use chain_sim::{
    context::{Context, Host, Runtime},
    cpu::{Charge, Cores},
    fabric::Fabric,
    forms::{Form, PreparedLists},
    node::{self, Setup, Timers},
    probe::{Only, Probe},
    run::drive,
    store::Store,
    wire::Links,
};
use commonware_cryptography::certificate::Scheme as _;
use commonware_runtime::{Clock, Runner, Spawner, Supervisor, deterministic};
use std::{
    sync::Arc,
    time::{Duration, UNIX_EPOCH},
};
fn last_gets_no_votes(n: usize, payload: usize) -> u64 {
    let config = deterministic::Config::new().with_cycle(Duration::from_nanos(1));
    deterministic::Runner::new(config).start(|context| async move {
        let clock = context.child("clock");
        let clock = move || clock.current().duration_since(UNIX_EPOCH).unwrap().as_nanos() as u64;
        let fabric = Fabric::new(Links::new(Duration::from_millis(20), 1000), n, 0, clock);
        drive(context.child("links"), fabric.clone());
        let members = <PreparedLists>::committee(n as u32, 0);
        let keys: Vec<_> = members[0].scheme.participants().iter().cloned().collect();
        let probes: Vec<Arc<Probe>> = (0..n).map(|_| Arc::default()).collect();
        for (index, member) in members.into_iter().enumerate() {
            let (cores, store) =
                (Cores::new(1, Charge::Nothing, fabric.clone()), Store::new(fabric.clone(), 0));
            let keys = keys.clone();
            let only: Only<_> = Arc::new(move |channel, _| keys[..n - usize::from(channel == 0)].to_vec());
            let setup = Setup {
                member,
                elector: <PreparedLists>::elector(),
                relay: Some((<PreparedLists>::LAYOUT.unwrap(), Default::default())),
                open: Arc::default(),
                payload,
                timers: Timers::default(),
                keep: 10_000,
                probe: probes[index].clone(),
                only: Some(only),
                observer: None,
            };
            let host = Host { index, fabric: fabric.clone(), cores, store };
            let context = context.child("validator").with_attribute("index", index);
            Context::new(Runtime::Simulated(context), host)
                .spawn(move |context| node::run(context, setup, n - 1, async {}));
        }
        context.sleep(Duration::from_secs(6)).await;
        probes[n - 1].blocks.lock().last().map_or(0, |block| block.height)
    })
}
#[test]
fn full_answers_fit_beside_small_blocks() {
    assert!(last_gets_no_votes(16, 1000) > 0);
}
