//! Rows of a whole session on a simulated network. Bytes are those of messages, for each view: a member's replies,
//! parcels and columns, and a coordinator's requests and card. The time runs from the invitation to the last card, on
//! links of 20 ms at a pace of 100 Mbit/s, with no time for computing.
#[path = "../tests/net/mod.rs"]
mod net;

use chain_locked::prepare::wire::{CARD, HEAD, Head, REPLY};
use commonware_runtime::{
    Clock, Runner as _,
    deterministic::{Config, Runner},
};
use harness::bench::{Row, Setting, cells, quick};
use net::{Change, EPOCH, Net};
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::{sync::Arc, time::Duration};

fn main() {
    for (t, n) in cells(&[(3, 4), (7, 10), (17, 25), (25, 37), (43, 64), (67, 100)]) {
        let span = freshet::Setting::new(n).unwrap().span;
        let views = if quick() { 4 * n } else { (4 * n).next_multiple_of(span) };
        // The runtime charges one cycle per turn of its loop, here next to nothing.
        Runner::new(Config::new().with_cycle(Duration::from_micros(10))).start(|context| async move {
            let mut net = Net::new(context, n).await;
            (net.config.views, net.config.spares, net.config.rate) = (views, (48, 15), 12_500);
            (net.config.wait, net.config.patience) = (Duration::from_secs(2), Duration::from_secs(600));
            // The last counter holds the coordinator's part.
            let sent: Arc<Vec<AtomicUsize>> = Arc::new((0..=n).map(|_| AtomicUsize::new(0)).collect());
            for i in 0..n {
                let sent = sent.clone();
                let count: Change = Arc::new(move |_, head: Head, bytes: &mut Vec<u8>| {
                    let role = if head.kind < REPLY || head.kind == CARD { n } else { i };
                    sent[role].fetch_add(bytes.len() - HEAD, SeqCst) < usize::MAX
                });
                net.launch(i, count).await;
            }
            let lead = EPOCH as usize % n;
            (0..n).filter(|i| *i != lead).chain([lead]).for_each(|i| net.enter(i));
            let start = net.context.current();
            while (0..n).any(|i| net.desk(i).lock().cards.is_empty()) {
                net.context.sleep(Duration::from_millis(5)).await;
            }
            let seconds = net.context.current().duration_since(start).unwrap().as_secs_f64();
            assert_eq!(net.sign(), ((0..n).collect(), views));
            let setting = Setting::new(t, n, n - t).with("views", views).with_text("parcels", "direct");
            let row = |what, bytes: usize| {
                Row::mean("freshet", &setting, what, "B", &[(bytes as f64, views as u64)]).print()
            };
            row("bytes-offline", (0..n).map(|i| sent[i].load(SeqCst)).max().unwrap());
            row("coordinator-bytes-offline", sent[n].load(SeqCst));
            let setting = setting.with("delay-ms", 20).with("mbit", 100);
            Row::median("freshet", &setting, "link-time-session", &[(seconds, 1)]).print();
        });
    }
}
