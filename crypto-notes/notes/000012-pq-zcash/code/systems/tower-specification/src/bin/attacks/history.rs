//! Traces against the history check: a note that was spent in a closed epoch is spent again.
use crate::kit::*;
use crate::{tr, Trace};
use ledger::checks::*;
use ledger::history::*;
use ledger::word::*;

/// What a forger knows at the epoch whose tree holds the nullifier.
pub struct Gap<'a> {
    c: &'a Ch,
    tree: &'a EpochTree,
    /// The same epoch on the chain without the first spend.
    clean: &'a EpochTree,
    ka: W,
    other: W,
    go: bool,
    port: Option<usize>,
}

impl Gap<'_> {
    fn rank(&self) -> usize {
        self.tree.rank(&h_fin(&self.ka, self.tree.epoch))
    }
    fn at(&self, i: usize) -> Row {
        self.tree.read_at(&self.c.net, self.ka, i, self.go, self.port)
    }
    fn clean_read(&self) -> Row {
        self.clean.read(&self.c.net, self.ka, self.go, self.port).unwrap()
    }
}

/// Note 3, born in epoch 0, is spent at tick `first` and again at tick 21. Reads are honest where they exist, `forge`
/// supplies the others, and `finish` edits the evidence.
fn again(first: u64, forge: impl Fn(&Gap) -> Vec<Row> + 'static, finish: impl Fn(&Ch, &mut History, W) + 'static) -> crate::Attack {
    Box::new(move |c, n| {
        let (net, o) = (&c.net, &Opt::default());
        let clean = c.to(21);
        let c = c.to(first);
        let c = c.add(&[c.one(n[3], first, o)])?.to(21);
        let key = |x: &Nt| h_ka(net, &c.address(Thief).mk(net, &c.note(x)));
        let (ka, other) = (key(&n[3]), key(&n[4]));
        let mut evidence = c.no_history();
        evidence.ports[0] = Row { ws: vec![ka], ns: vec![0], bs: vec![true], path: vec![] };
        evidence.picks[0].bs[0] = true;
        let (mut cursor, mut go) = (net.x0(net.ep(c.at(21))), false);
        while cursor > 0 {
            let (tree, clean) = (&c.ar.trees[cursor as usize - 1], &clean.ar.trees[cursor as usize - 1]);
            cursor = net.lo(tree.epoch);
            let port = (cursor == 0).then_some(0);
            match tree.read(net, ka, go, port) {
                Some(r) => evidence.reads.push(r),
                None => evidence.reads.extend(forge(&Gap { c: &c, tree, clean, ka, other, go, port })),
            }
            go = true;
        }
        finish(&c, &mut evidence, other);
        c.fin(c.mk(21, &[ce(Thief, &[Sp(n[3], 2)])], o).wit(0, |w| w.history = evidence))
    })
}

fn same(_: &Ch, _: &mut History, _: W) {}

/// Index of the bit `go` in a read; the bits `out` follow it.
fn go_bit(c: &Ch) -> usize {
    3 * c.net.p.depth + 5
}

/// The newest read alone, answering the port.
fn first_only(c: &Ch, h: &mut History) {
    h.reads.truncate(1);
    h.reads[0].bs[go_bit(c) + 1] = true;
}

pub fn traces() -> Vec<Trace> {
    let other_key = |g: &Gap| vec![g.tree.read(&g.c.net, g.other, g.go, g.port).unwrap()];
    vec![
        tr("one spend", "no history", &[COVER], again(3, |_| vec![], |c, h, _| *h = c.no_history())),
        tr("one spend", "gap below the nullifier", &[GAP_HI], again(3, |g| vec![g.at(g.rank())], same)),
        tr("one spend", "gap above the nullifier", &[GAP_LO], again(3, |g| vec![g.at(g.rank() + 1)], same)),
        tr("one spend", "record of another chain", &[GAP_AT], again(3, |g| vec![g.clean_read()], same)),
        tr("one spend", "leaf of another chain", &[GAP_IN], again(3, |g| {
            let mut r = g.at(g.rank());
            r.ws[1..5].copy_from_slice(&[ZERO, ONES, ONES, ONES]);
            (r.bs[1], r.bs[2]) = (false, false);
            vec![r]
        }, same)),
        tr("one spend", "skipped level hides another tree", &[slot(10)], again(3, |g| {
            let mut r = g.at(g.rank());
            r.ws[1..5].copy_from_slice(&[ZERO, ONES, ONES, ONES]);
            r.ws[5] = h_leaf(&g.c.net, &[ZERO, ONES, ONES, ONES]);
            r.bs[1..5].fill(false);
            r.bs[2 * g.c.net.p.depth + 5] = true;
            vec![r]
        }, same)),
        tr("one spend", "a read in the run is dropped", &[GAP_AT], again(13, |_| vec![], |c, h, _| h.reads[0].bs[go_bit(c)] = false)),
        tr("one spend", "another key inside the run", &[GAP_MK], again(13, other_key, same)),
        tr("one spend", "the run passes an idle read", &[slot(11)], again(13, |g| {
            let mut r = idle_read(&g.c.net);
            (r.ws[0], *r.ws.last_mut().unwrap()) = (g.tree.prev, g.ka);
            vec![r]
        }, same)),
        tr("one spend", "epoch field runs into lo", &[slot(19)], again(13, |g| {
            let f = g.tree.epoch + (1 << 24);
            let mut r = g.at(g.tree.rank(&h_fin(&g.ka, f)));
            (r.ns[0], r.ns[1]) = (r.ns[0] - 1, f);
            vec![r]
        }, same)),
        tr("one spend", "port with no read", &[slot(12)], again(3, |_| vec![], |_, h, _| h.reads.clear())),
        tr("one spend", "port answered by an idle read", &[slot(13)], again(3, |g| {
            let mut r = idle_read(&g.c.net);
            *r.ws.last_mut().unwrap() = g.ka;
            r.bs[go_bit(g.c) + 1] = true;
            vec![r]
        }, same)),
        tr("one spend", "port answered under another key", &[slot(14)], again(3, |_| vec![], |c, h, other| {
            let count = h.reads.len() + 1;
            let epochs = std::iter::successors(Some(h.reads[0].ns[1]), |f| c.net.lo(*f).checked_sub(1));
            let read = |(i, f): (usize, u64)| c.ar.trees[f as usize].read(&c.net, other, i > 0, (i + 1 == count).then_some(0)).unwrap();
            h.reads = epochs.enumerate().map(read).collect();
        })),
        tr("one spend", "port claims more than the run", &[slot(15)], again(3, |_| vec![], |c, h, _| first_only(c, h))),
        tr("one spend", "port not in use", &[slot(16)], again(3, |_| vec![], |_, h, _| {
            h.reads.clear();
            h.ports[0].bs[0] = false;
        })),
        tr("one spend", "port of another note", &[slot(17)], again(3, |_| vec![], |c, h, other| {
            let count = h.reads.len() + 1;
            let epochs = std::iter::successors(Some(h.reads[0].ns[1]), |f| c.net.lo(*f).checked_sub(1));
            let read = |(i, f): (usize, u64)| c.ar.trees[f as usize].read(&c.net, other, i > 0, (i + 1 == count).then_some(0)).unwrap();
            h.reads = epochs.enumerate().map(read).collect();
            h.ports[0].ws[0] = other;
        })),
        tr("one spend", "run stops above the birth", &[slot(18)], again(3, |_| vec![], |c, h, _| {
            first_only(c, h);
            h.ports[0].ns[0] = h.reads[0].ns[0];
        })),
    ]
}
