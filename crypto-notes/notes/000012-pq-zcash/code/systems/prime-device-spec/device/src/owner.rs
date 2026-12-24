//! The owner's notes on paper: duty O5 and limit R.
use crate::net::Net;
use crate::screen::{Line, Name, Shown};
use crate::world::Screens;
use prime_ledger::check::active;
use prime_ledger::params::DEEP;
use prime_ledger::word::Word;

/// What the owner copies from one screen, and the debt to which each line is allotted.
struct Noted {
    tx: Word,
    last: u32,
    name: Name,
    lines: Vec<(Line, usize)>,
}

#[derive(Default)]
pub struct Book(Vec<Noted>);

fn alike(a: &Line, b: &Line) -> bool {
    (a.value, a.kind, a.fp, &a.text) == (b.value, b.kind, b.fp, &b.text)
}

impl Book {
    pub fn note(&mut self, debts: &[usize], screens: &Screens) {
        let tx = screens.shown.iter().find_map(|s| if let Shown::Txid(tx) = s { Some(*tx) } else { None }).unwrap();
        let lines = screens.lines().into_iter().cloned().zip(debts.iter().copied()).collect();
        self.0.push(Noted { tx, last: screens.last().unwrap(), name: screens.names()[0], lines });
    }

    fn approvals(&self, debt: usize) -> impl Iterator<Item = &Noted> {
        self.0.iter().filter(move |n| n.lines.iter().any(|l| l.1 == debt))
    }

    /// O5.
    pub fn same_name(&self, debt: usize, screens: &Screens) -> bool {
        self.approvals(debt).next().is_none_or(|first| screens.names().contains(&first.name))
    }

    /// The debt that a line pays. Without the rule, equal lines count as one, which pays the first debt noted.
    fn pays(&self, line: &(Line, usize)) -> usize {
        let first = || self.0.iter().flat_map(|n| &n.lines).find(|l| alike(&l.0, &line.0)).unwrap().1;
        if active("R.one-transaction") {
            line.1
        } else {
            first()
        }
    }

    /// Limit R: whether all approvals for a debt are dead. The owner knows an input only by its name.
    pub fn may_start_afresh(&self, debt: usize, net: &Net) -> bool {
        let is_final = |n: &Noted| net.find(&n.tx).is_some_and(|(height, _)| net.tip() >= height + DEEP);
        self.approvals(debt).all(|n| match net.find(&n.tx) {
            None => net.tip() >= n.last.saturating_add(DEEP) || self.0.iter().any(|o| o.name == n.name && is_final(o)),
            Some(_) => is_final(n) && n.lines.iter().all(|l| self.pays(l) != debt),
        })
    }
}
