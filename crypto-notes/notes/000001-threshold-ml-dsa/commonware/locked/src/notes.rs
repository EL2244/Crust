//! What the voter reads: the notarizations that opened, and the count for a retirement.

use crate::maps::keep;
use freshet::Opened;
use std::{collections::BTreeMap, time::Duration};

/// A message, the head of its notarization and what the head opens.
#[derive(Clone)]
pub(crate) struct Known {
    pub message: Vec<u8>,
    pub head: Vec<u8>,
    pub opened: Opened,
}

/// A view in which the process voted, or whose finalization it holds.
#[derive(Clone, Copy)]
struct Ended {
    at: Duration,
    skipped: bool,
    done: bool,
}

impl Ended {
    /// Whether view held lies two or more below the view of the vote, and has had time to end.
    fn aged(&self, held: u64, view: u64, now: Duration, patience: Duration) -> bool {
        if held + 2 > view {
            return false;
        }
        let mut end = self.at;
        end += patience;
        end <= now
    }
}

/// No long work runs under the lock of this value.
pub(crate) struct Notes {
    opened: BTreeMap<u64, Known>,
    ended: BTreeMap<u64, Ended>,
}

impl Notes {
    pub fn new() -> Self {
        Self { opened: BTreeMap::new(), ended: BTreeMap::new() }
    }

    /// What is known of a view.
    pub fn opened(&self, view: u64) -> Option<Known> {
        Some(self.opened.get(&view)?.clone())
    }

    /// The head and what it opens, if they are known for this message.
    pub fn opened_on(&self, view: u64, message: &[u8]) -> Option<(Vec<u8>, Opened)> {
        let known = self.opened.get(&view)?;
        if known.message[..] == *message { Some((known.head.clone(), known.opened.clone())) } else { None }
    }

    /// The first notarization of a view stays.
    pub fn open(&mut self, view: u64, known: Known) {
        self.opened.entry(view).or_insert(known);
    }

    fn entry(&self, view: u64, now: Duration) -> Ended {
        match self.ended.get(&view) {
            Some(ended) => *ended,
            None => Ended { at: now, skipped: false, done: false },
        }
    }

    /// The view is final.
    pub fn settle(&mut self, view: u64, now: Duration) {
        let entry = self.entry(view, now);
        self.ended.insert(view, Ended { done: true, ..entry });
        keep(&mut self.opened, view, None);
    }

    /// The lowest view at which a row may still end: the newest that has had its time, or a lower one that has not.
    fn lowest_end(&self, view: u64, now: Duration, patience: Duration) -> u64 {
        let (mut newest, mut waiting) = (0, u64::MAX);
        for (held, ended) in self.ended.iter() {
            if ended.aged(*held, view, now, patience) {
                newest = *held;
            } else if *held < waiting {
                waiting = *held;
            }
        }
        newest.min(waiting)
    }

    /// Among the views from least to end, those from 3 on that have ended with no finalization, and those of them that
    /// the node voted to skip.
    fn failed(&self, least: u64, end: u64, view: u64, now: Duration, patience: Duration) -> (usize, usize) {
        let (mut open, mut skipped) = (0, 0);
        for (held, ended) in self.ended.range(least..end + 1) {
            if *held >= 3 && !ended.done && ended.aged(*held, view, now, patience) {
                open += 1;
                skipped += usize::from(ended.skipped);
            }
        }
        (open, skipped)
    }

    /// Whether a turn of n leaders that has had time to end holds too many failed views. Each view that has had its
    /// time ends such a turn, since many views may come to it between two votes.
    fn stalled(&self, n: usize, f: usize, view: u64, now: Duration, patience: Duration) -> bool {
        let mut found = false;
        for (end, ended) in self.ended.iter() {
            if ended.aged(*end, view, now, patience) {
                let (open, skipped) =
                    self.failed(end.saturating_sub(n as u64 - 1), *end, view, now, patience);
                found = found || too_many(f, skipped, open);
            }
        }
        found
    }

    /// The node votes in this view. The result tells if, in a turn of n leaders that has had time to end, it voted
    /// to skip more than f, or too many brought no finalization. A fresh engine may skip its first two views.
    pub fn votes_in(
        &mut self,
        n: usize,
        f: usize,
        view: u64,
        skips: bool,
        now: Duration,
        patience: Duration,
    ) -> bool {
        let entry = self.entry(view, now);
        self.ended.insert(view, Ended { skipped: entry.skipped || skips, ..entry });
        let stalled = self.stalled(n, f, view, now, patience);
        let end = self.lowest_end(view, now, patience);
        keep(&mut self.ended, end.saturating_sub(n as u64 - 1), None);
        stalled
    }
}

#[cfg(test)]
impl Notes {
    /// All that the notes hold but for what the heads open.
    pub fn shown(&self) -> impl PartialEq + use<> {
        let opened = self.opened.iter().map(|(view, x)| (*view, x.message.clone(), x.head.clone()));
        let ended = self.ended.iter().map(|(view, x)| (*view, x.at, x.skipped, x.done));
        (Vec::from_iter(opened), Vec::from_iter(ended))
    }
}

/// Whether these counts of skipped views and of views with no finalization call for a retirement.
fn too_many(f: usize, skipped: usize, open: usize) -> bool {
    skipped > f || open >= f + (f + 1).min(f.div_ceil(2).max(4))
}

#[cfg(test)]
mod tests {
    use super::{Notes, too_many};
    use std::time::Duration;

    #[test]
    fn a_row_counts_though_later_views_age_with_it() {
        let (mut notes, second) = (Notes::new(), Duration::from_secs(1));
        for view in 3..12 {
            assert!(!notes.votes_in(4, 1, view, false, Duration::ZERO, second));
        }
        (6..12).for_each(|view| notes.settle(view, Duration::ZERO));
        assert!(notes.votes_in(4, 1, 12, false, second, second));
        assert!(!notes.votes_in(4, 1, 13, false, second, second));
    }

    #[test]
    fn a_row_waits_though_a_higher_view_ages_first() {
        let (mut notes, second) = (Notes::new(), Duration::from_secs(1));
        notes.settle(9, Duration::ZERO);
        for view in 3..6 {
            assert!(!notes.votes_in(4, 1, view, false, second / 2, second));
        }
        assert!(!notes.votes_in(4, 1, 12, false, second, second));
        assert!(notes.votes_in(4, 1, 13, false, 2 * second, second));
    }

    #[test]
    fn the_counts_for_a_retirement() {
        for (f, open) in [(1, 3), (2, 5), (8, 12), (9, 14), (33, 50)] {
            assert!(!too_many(f, f, open - 1) && too_many(f, f + 1, f + 1) && too_many(f, 0, open));
        }
    }
}
