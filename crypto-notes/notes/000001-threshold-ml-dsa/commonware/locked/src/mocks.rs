//! Sessions from the ideal dealer, for tests and simulations.

use crate::locks::{Rule, Session, note};
use chain_core::Digest;
use freshet::{Carded, Setting, Table, card, dealer::Dealer};
use std::sync::{
    Arc,
    atomic::{AtomicU64, Ordering::SeqCst},
};
use std::time::Duration;

/// A table and the holdings of all members.
pub struct Dealt {
    pub setting: Setting,
    pub table: Arc<Table>,
    pub holdings: Vec<Vec<u8>>,
}

impl Dealt {
    /// Deals the views from 1 on, side by side. `spoil` may change what the dealer made for a view.
    pub fn new(
        n: usize,
        domain: &Digest,
        epoch: u64,
        views: usize,
        seed: &[u8; 32],
        spoil: impl Fn(usize, &mut freshet::dealer::View),
    ) -> Self {
        let setting = Setting::new(n).expect("4 to 128 members");
        let dealer = Dealer::new(&setting, &[0; 32], seed, &note(domain, epoch), 1, setting.span.min(views));
        let places: Vec<usize> = (0..views).collect();
        let threads = std::thread::available_parallelism().map_or(1, usize::from).min(16);
        let mut made: Vec<_> = std::thread::scope(|scope| {
            let part = |places: &[usize]| places.iter().map(|v| dealer.view(*v, 16)).collect::<Vec<_>>();
            let parts = places.chunks(views.div_ceil(threads));
            let jobs: Vec<_> = parts.map(|places| scope.spawn(move || part(places))).collect();
            jobs.into_iter().flat_map(|job| job.join().expect("the dealer ends")).collect()
        });
        made.iter_mut().enumerate().for_each(|(place, view)| spoil(place, view));
        let (table, holdings) = dealer.close(&made).expect("the views fit");
        let table = Arc::new(Table::decode(&setting, &table).expect("the table is well formed"));
        Self {
            setting,
            table,
            holdings: holdings.iter().map(|held| freshet::stored::seal_bytes(held).to_vec()).collect(),
        }
    }

    /// The card without its list.
    pub fn card(&self) -> Vec<u8> {
        card::front(&self.table.tab, &self.table.terms)
    }

    /// The session as member `index` holds it, or as a node that knows the card alone.
    pub fn session(&self, index: Option<usize>) -> Session {
        let carded = Carded::read(&self.setting, &self.card()).expect("the card is well formed").0;
        let held = index.map(|i| (i, self.holdings[i].clone().into()));
        Session::new(self.setting.clone(), carded, index.map(|_| self.table.clone()), held)
    }
}

/// Changes a member's record of a view, so that both rows and the share that it sends are false.
pub fn lie(record: &mut [u8], n: usize) {
    let setting = Setting::new(n).expect("4 to 128 members");
    for at in [0, 3 * setting.row_len(), record.len() - setting.share_len()] {
        record[at] = if record[at] == 0 && record[at + 1] == 0 { 2 } else { 0 };
        record[at + 1] = 0;
    }
}

/// Locks each block, and counts the calls to retire. It gives views no time to end.
#[derive(Default)]
pub struct Always(pub AtomicU64);

impl Rule for Always {
    fn locked(&self, _: &[u8]) -> bool {
        true
    }

    fn stalled(&self, _: u64) {
        self.0.fetch_add(1, SeqCst);
    }

    fn now(&self) -> Duration {
        Duration::ZERO
    }

    fn patience(&self) -> Duration {
        Duration::ZERO
    }
}
