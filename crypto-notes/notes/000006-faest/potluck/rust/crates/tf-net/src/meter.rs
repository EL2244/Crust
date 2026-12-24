//! Attribution of time, traffic and rounds to the parts of a protocol.
//!
//! Costs are filed under two labels. The caller of the MPC sets the *stage* (what is being
//! computed); the backend sets the *activity* (evaluating, checking, making triples).

pub use crate::clock::{machine_time, process_cpu_time, thread_cpu_time};
use std::time::{Duration, Instant};

/// What one party spent under one pair of labels.
#[derive(Clone, Debug, Default)]
pub struct Cost {
    /// The part of the computation.
    pub stage: &'static str,
    /// The kind of work.
    pub activity: &'static str,
    /// Elapsed time, including waiting.
    pub wall: Duration,
    /// User and system time, on the [`Net`](crate::Net)'s CPU clock.
    pub cpu: Duration,
    /// Bytes sent, with framing.
    pub sent: u64,
    /// Bytes received, with framing.
    pub received: u64,
    /// Growth of the longest chain of dependent one-way messages that ends at this party.
    pub rounds: u32,
}

/// One party's running costs.
pub struct Meter {
    costs: Vec<Cost>,
    current: usize,
    since: Instant,
    cpu_clock: fn() -> Duration,
    cpu_since: Duration,
    depth: u32,
}

impl Meter {
    pub(crate) fn new(cpu_clock: fn() -> Duration) -> Self {
        let first = Cost { stage: "setup", activity: "evaluate", ..Cost::default() };
        Self {
            costs: vec![first],
            current: 0,
            since: Instant::now(),
            cpu_clock,
            cpu_since: cpu_clock(),
            depth: 0,
        }
    }

    /// Sets the stage and returns the previous one.
    pub fn stage(&mut self, stage: &'static str) -> &'static str {
        let Cost { stage: previous, activity, .. } = self.costs[self.current];
        self.switch(stage, activity);
        previous
    }

    /// Sets the activity and returns the previous one, for the caller to restore.
    pub fn activity(&mut self, activity: &'static str) -> &'static str {
        let Cost { stage, activity: previous, .. } = self.costs[self.current];
        self.switch(stage, activity);
        previous
    }

    /// The costs since the last call, in order of first use.
    pub fn take(&mut self) -> Vec<Cost> {
        let Cost { stage, activity, .. } = self.costs[self.current];
        self.switch(stage, activity);
        self.current = 0;
        std::mem::replace(&mut self.costs, vec![Cost { stage, activity, ..Cost::default() }])
    }

    fn switch(&mut self, stage: &'static str, activity: &'static str) {
        let (now, cpu_now) = (Instant::now(), (self.cpu_clock)());
        let cost = &mut self.costs[self.current];
        cost.wall += now - std::mem::replace(&mut self.since, now);
        cost.cpu += cpu_now.saturating_sub(std::mem::replace(&mut self.cpu_since, cpu_now));
        self.current = self
            .costs
            .iter()
            .position(|cost| (cost.stage, cost.activity) == (stage, activity))
            .unwrap_or_else(|| {
                self.costs.push(Cost { stage, activity, ..Cost::default() });
                self.costs.len() - 1
            });
    }

    pub(crate) fn record_send(&mut self, bytes: usize) -> u32 {
        self.costs[self.current].sent += bytes as u64;
        self.depth.saturating_add(1)
    }

    pub(crate) fn record_recv(&mut self, bytes: usize, depth: u32) {
        let cost = &mut self.costs[self.current];
        cost.received += bytes as u64;
        cost.rounds += depth.saturating_sub(self.depth);
        self.depth = self.depth.max(depth);
    }
}
