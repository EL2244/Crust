//! Transactions, and the words that validators compute from them.
use crate::alg::Values;
use crate::relations::{link_fact, tag};
use ledger::bundle;
use ledger::net::Net;
use ledger::witness::Book;
use ledger::{num, W, Z};
use std::collections::HashSet;

/// The recursive design's body. The memo field ends in one extra word for each group, which the sighash thus covers.
#[derive(Clone, PartialEq, Debug)]
pub struct Body {
    pub base: bundle::Body,
}
/// The word that rows sign: the authority item of group 0, on the sighash.
pub fn phi(net: &Net, head: &bundle::Head) -> W {
    net.h(tag::DS, &[head.cells[0], head.txid(net), num(0), *head.cells.last().unwrap()])
}
impl Body {
    pub fn groups(&self) -> usize {
        self.base.head.cells.len()
    }
    pub fn extra(&self) -> &[W] {
        &self.base.head.memo[self.base.head.memo.len() - self.groups()..]
    }
    pub fn phi(&self, net: &Net) -> W {
        phi(net, &self.base.head)
    }
    pub fn link_fact(&self, net: &Net, j: usize) -> W {
        let (cells, c) = (&self.base.head.cells, self.groups());
        link_fact(&mut Values::new(net, &[]), &cells[j], &(j as u64), &cells[(j + c - 1) % c], &self.extra()[j])
    }
    /// For each group, the value fact and the link fact.
    pub fn words(&self, net: &Net) -> Vec<W> {
        (0..self.groups()).flat_map(|j| [self.base.vpub(net, j).digest(net), self.link_fact(net, j)]).collect()
    }
    pub fn row_fact(&self, net: &Net) -> W {
        net.h2(tag::ROW_FACT, &self.extra()[0], &self.phi(net))
    }
    /// What an unmerged transaction's proof asserts.
    pub fn core(&self, net: &Net, book: &mut Book) -> W {
        book.join(net, &self.words(net))
    }
    /// There is an extra word for each group, and it is zero after the first.
    pub fn formed(&self, zeros: bool) -> bool {
        self.groups() > 0 && self.base.head.memo.len() >= self.groups() && (!zeros || self.extra()[1..].iter().all(|x| *x == Z))
    }
}
/// What an aggregate asserts, as a list to be chained: the core and the row fact of each body.
pub fn list(net: &Net, book: &mut Book, bodies: &[Body]) -> Vec<W> {
    bodies.iter().flat_map(|b| [b.core(net, book), b.row_fact(net)]).collect()
}
pub fn distinct(words: impl Iterator<Item = W>) -> bool {
    let mut seen = HashSet::from([Z]);
    words.into_iter().all(|w| seen.insert(w))
}
