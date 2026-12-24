//! How the making of a pool is counted.
use glaze_joined::pool::Request;
use harness::Meter;
use harness::meter::Phase::Offline;
use harness::meter::Tally;
use moulin_mpc::crs::Crs;

/// What a tally has gained.
pub fn since(now: &Tally, before: &Tally) -> Tally {
    let mut x = now.clone();
    for i in 0..x.sent.len() {
        x.sent[i] -= before.sent[i];
        x.received[i] -= before.received[i];
        x.cpu[i] -= before.cpu[i];
    }
    (x.rounds, x.wall) = (x.rounds - before.rounds, x.wall - before.wall);
    x.coordinator_cpu -= before.coordinator_cpu;
    x
}

/// The costs of one pool.
pub struct Made {
    /// All sessions up to the one that ended well, with the expansion.
    pub tally: Tally,
    pub sessions: u64,
    /// The seconds of one expansion of the reference string, if this pool made it.
    pub expand: Option<f64>,
}

/// Makes a pool. An honest session ends early by chance, and then another one runs. With no string at hand, each signer
/// and the coordinator first expand it, side by side, so the path holds this work once.
pub fn pool<T>(
    meter: &mut Meter,
    request: &Request,
    crs: &mut Option<Crs>,
    mut session: impl FnMut(&mut Meter, &Crs) -> Option<T>,
) -> (T, Made) {
    let (before, set, mut expand) = (meter.of(Offline).clone(), &request.setting().set, None);
    let expanded = || {
        let mut crs = Crs::new();
        request.expand(&mut crs).expect("within the caps");
        crs
    };
    if crs.is_none() {
        meter.begin(Offline);
        meter.local(set, &mut vec![(); before.cpu.len()], |_, _| drop(expanded()));
        let path = meter.of(Offline).wall;
        *crs = Some(meter.coordinator(expanded));
        expand = Some(meter.of(Offline).wall - path);
    }
    for sessions in 1..=3 {
        meter.begin(Offline);
        if let Some(made) = session(meter, crs.as_ref().expect("a string")) {
            let mut tally = since(meter.of(Offline), &before);
            tally.wall -= expand.unwrap_or(0.0);
            return (made, Made { tally, sessions, expand });
        }
    }
    panic!("three sessions ended early")
}
