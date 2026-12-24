//! Rows of closed runs in the program of an audit.
use super::*;

/// What an audit takes from one closed run: its wires and public vectors, each with its copy.
#[derive(Default)]
pub(crate) struct Taken {
    pub wires: Vec<(Wire, Wire)>,
    pub publics: Vec<(Public, Public)>,
}

impl Program {
    fn copy_wire(&mut self, from: &Plan, w: Wire, taken: &mut Taken) -> Wire {
        for i in 0..taken.wires.len() {
            if taken.wires[i].0 == w {
                return taken.wires[i].1;
            }
        }
        let node = &from.nodes[w.0];
        let out = self.node(node.ring, node.count, 0, 0, Op::Given);
        self.plan.nodes[out.0].slot = node.slot;
        taken.wires.push((w, out));
        out
    }

    fn copy_some(&mut self, from: &Plan, w: Option<Wire>, taken: &mut Taken) -> Option<Wire> {
        match w {
            Some(w) => Some(self.copy_wire(from, w, taken)),
            None => None,
        }
    }

    fn copy_products(&mut self, from: &Plan, products: &mut [(Wire, Wire)], taken: &mut Taken) {
        for t in 0..products.len() {
            let pair = products[t];
            products[t] = (self.copy_wire(from, pair.0, taken), self.copy_wire(from, pair.1, taken));
        }
    }

    fn copy_dot(&mut self, from: &Plan, dot: &mut Option<Dot>, taken: &mut Taken) {
        if let Some(dot) = dot {
            dot.left.wire = self.copy_wire(from, dot.left.wire, taken);
            dot.right.wire = self.copy_wire(from, dot.right.wire, taken);
        }
    }

    fn copy_parts(&mut self, from: &Plan, parts: &mut [Wire], taken: &mut Taken) {
        for k in 0..parts.len() {
            parts[k] = self.copy_wire(from, parts[k], taken);
        }
    }

    /// Adds a line of another plan, which has no star, on given copies of all that it reads.
    pub(crate) fn import(&mut self, from: &Plan, number: usize, taken: &mut Taken) {
        let mut line = from.lines[number].clone();
        self.copy_products(from, &mut line.form.products, taken);
        line.form.linear = self.copy_some(from, line.form.linear, taken);
        line.wire = self.copy_some(from, line.wire, taken);
        self.copy_dot(from, &mut line.dot, taken);
        self.copy_parts(from, &mut line.parts, taken);
        if let Some(p) = line.public {
            let copy = self.shown(line.ring, line.count, 0, true);
            taken.publics.push((p, copy));
            line.public = Some(copy);
        }
        self.plan.lines.push(line);
    }
}

/// Appends a wire, if there is one.
fn push_if(out: &mut Vec<Wire>, w: Option<Wire>) {
    if let Some(w) = w {
        out.push(w);
    }
}

/// Marks these lines as covered.
fn cover(open: &mut [bool], lines: &[usize]) {
    for i in 0..lines.len() {
        open[lines[i]] = false;
    }
}

impl Plan {
    /// The last round after which one of these wires stands, from round first on.
    fn all_ready(&self, wires: &[Wire], first: usize) -> usize {
        let mut out = first;
        for i in 0..wires.len() {
            out = larger(out, self.ready(wires[i]));
        }
        out
    }

    /// The round after whose reply a line of a run stands.
    fn stands_at(&self, number: usize) -> usize {
        let (line, mut wires) = (&self.lines[number], Vec::new());
        let first = match (line.wire, line.public) {
            (Some(w), _) => self.ready(w),
            (_, Some(p)) => self.ready_public(p),
            _ => usize::MAX,
        };
        self.reads(number, &mut wires);
        self.all_ready(&wires, first)
    }

    /// Whether a line has a star.
    pub(crate) fn starred(&self, number: usize) -> bool {
        self.lines[number].form.star.is_some()
    }

    /// For each of count lines, whether no tally with its list by round done covers it.
    fn open_lines(&self, count: usize, done: usize) -> Vec<bool> {
        let mut out = vec![true; count];
        for c in 0..self.tallies().len() {
            if self.tallies()[c].commit < done {
                cover(&mut out, &self.under(c));
            }
        }
        out
    }

    /// The open lines of an attempt that stand after round done.
    fn standing(&self, open: &[bool], done: usize, attempt: usize) -> Vec<usize> {
        let mut out = Vec::new();
        for i in 0..open.len() {
            if open[i] && self.lines[i].name == attempt && self.stands_at(i) <= done {
                out.push(i);
            }
        }
        out
    }

    /// The lines of an attempt that stand after round done, and that no tally with its list by then covers.
    pub(crate) fn audited(&self, done: usize, attempt: usize) -> Vec<usize> {
        self.standing(&self.open_lines(self.lines.len(), done), done, attempt)
    }

    /// Appends the wires that a line reads, but for those of a star.
    pub(crate) fn reads(&self, number: usize, out: &mut Vec<Wire>) {
        let line = &self.lines[number];
        for t in 0..line.form.products.len() {
            out.extend_from_slice(&[line.form.products[t].0, line.form.products[t].1]);
        }
        if let Some(d) = line.dot {
            out.extend_from_slice(&[d.left.wire, d.right.wire]);
        }
        push_if(out, line.form.linear);
        push_if(out, line.wire);
        out.extend_from_slice(&line.parts);
    }

    /// The round of the commit of a check of a firm plan.
    pub fn commit(&self, check: Check) -> usize {
        self.tallies()[check.0].commit
    }

    /// The lines under a tally.
    pub(crate) fn under(&self, tally: usize) -> Vec<usize> {
        let mut out = Vec::new();
        if let Some(firm) = &self.firm {
            for t in 0..firm.tallies[tally].tests.len() {
                out.extend_from_slice(&firm.tallies[tally].tests[t].small);
                out.extend_from_slice(&firm.tallies[tally].tests[t].whole);
            }
        }
        out
    }
}
