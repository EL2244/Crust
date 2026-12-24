//! The vectors of a run that have rows, and the wires that these read.
use super::*;

pub(super) fn dot_reads(dot: Option<Dot>, both: bool, out: &mut Vec<Wire>) {
    if let Some(d) = dot {
        out.push(d.left.wire);
        if both {
            out.push(d.right.wire);
        }
    }
}

pub(super) fn one_read(wire: Option<Wire>, out: &mut Vec<Wire>) {
    if let Some(a) = wire {
        out.push(a);
    }
}

pub(super) fn form_reads(form: &Option<Form>, out: &mut Vec<Wire>) {
    if let Some(form) = form {
        one_read(form.linear, out);
        if let Some((left, right)) = form.star {
            out.extend_from_slice(&[left, right]);
        }
    }
}

/// The wires that a place reads.
pub(super) fn reads(step: &Step, out: &mut Vec<Wire>) {
    dot_reads(step.dot, step.inner.is_none(), out);
    dot_reads(step.inner, true, out);
    form_reads(&step.form, out);
    one_read(step.mask, out);
    out.extend_from_slice(&step.parts);
}

/// A place with its slot and first lane in a vector.
pub(super) type Spot = (usize, usize, usize);

/// The places of a vector.
pub(super) fn places(plan: &Plan, load: &Load) -> Vec<Spot> {
    match &load.carry {
        Carry::Packed(steps) => steps.clone(),
        Carry::Plain(at) | Carry::Bare(at) | Carry::List(at) => vec![(*at, plan.steps[*at].slot, 0)],
    }
}

/// Marks the places under a line.
pub(super) fn mark_under(steps: &[Step], line: &Line, under: &mut [bool]) {
    for i in 0..steps.len() {
        under[i] |= stands_under(&steps[i], line);
    }
}

pub(super) fn stands_under(step: &Step, line: &Line) -> bool {
    if line.wire.is_some() { line.wire == step.out } else { line.public == step.public }
}

/// The places under these lines. It appends the wires that the lines read.
pub(super) fn under(plan: &Plan, lines: &[usize], wanted: &mut Vec<Wire>) -> Vec<bool> {
    let mut out = vec![false; plan.steps.len()];
    for k in 0..lines.len() {
        mark_under(&plan.steps, &plan.lines[lines[k]], &mut out);
        plan.reads(lines[k], wanted);
    }
    out
}

pub(super) fn put_lasts(lasts: &[Last], out: &mut Vec<Place>) {
    for i in 0..lasts.len() {
        out.push(lasts[i].place);
    }
}

/// The places of the levels and of Open.
pub(super) fn tested(tests: &[Test]) -> Vec<Place> {
    let mut out = Vec::new();
    for t in 0..tests.len() {
        out.extend_from_slice(&tests[t].levels);
        put_lasts(&tests[t].lasts, &mut out);
    }
    out
}

pub(super) fn put_wires(from: usize, to: usize, out: &mut Vec<Wire>) {
    for w in from..to {
        out.push(Wire(w));
    }
}

/// The round of the commit of a check and its places, or 0 and none. It appends the wires of the check.
pub(super) fn checked(plan: &Plan, check: Option<usize>, wanted: &mut Vec<Wire>) -> (usize, Vec<Place>) {
    let Some(c) = check else { return (0, Vec::new()) };
    let tally = &plan.tallies()[c];
    put_wires(tally.wires.0, tally.wires.1, wanted);
    (tally.commit, tested(&tally.tests))
}

/// Whether one of these places stands under a line or belongs to the check.
pub(super) fn touches(steps: &[Spot], under: &[bool], whole: &[Place]) -> bool {
    let mut any = false;
    for k in 0..steps.len() {
        let at = steps[k].0;
        any |= under[at] || whole.contains(&Place(at));
    }
    any
}

pub(super) fn all_reads(plan: &Plan, steps: &[Spot], wanted: &mut Vec<Wire>) {
    for k in 0..steps.len() {
        reads(&plan.steps[steps[k].0], wanted);
    }
}

/// The numbers of the vectors of j that have rows. It appends the wires that they read.
pub(super) fn taken(
    plan: &Plan,
    all: &[Load],
    (under, whole): (&[bool], &[Place]),
    j: usize,
    wanted: &mut Vec<Wire>,
) -> Vec<usize> {
    let mut out = Vec::new();
    for i in 0..all.len() {
        let steps = places(plan, &all[i]);
        if touches(&steps, under, whole) && (all[i].senders >> j) & 1 == 1 {
            out.push(i);
            all_reads(plan, &steps, wanted);
        }
    }
    out
}

/// The vectors of a round, and the numbers of those that have rows.
pub(super) struct Round {
    pub(super) all: Vec<Load>,
    pub(super) taken: Vec<usize>,
}

pub(super) fn rounds(
    plan: &Plan,
    last: usize,
    (under, whole): (&[bool], &[Place]),
    j: usize,
    wanted: &mut Vec<Wire>,
) -> Vec<Round> {
    let mut out = Vec::new();
    for r in 1..last + 1 {
        let all = plan.loads(r);
        let taken = taken(plan, &all, (under, whole), j, wanted);
        out.push(Round { all, taken });
    }
    out
}

/// The plan with no dots.
pub(super) fn flat(plan: &Plan) -> Plan {
    let mut out = plan.clone();
    for i in 0..plan.steps.len() {
        drop_dots(&mut out.steps[i]);
    }
    out
}

pub(super) fn drop_dots(step: &mut Step) {
    (step.dot, step.inner) = (None, None);
}

/// What stays fixed while the rows of a run are made.
pub(super) struct Course {
    pub(super) plan: Plan,
    pub(super) flat: Plan,
    pub(super) check: Option<usize>,
    pub(super) commit: usize,
    pub(super) whole: Vec<Place>,
    pub(super) rounds: Vec<Round>,
}

/// What waits for later rows: by place the words or messages of the check, the dots that have inputs, and the words or
/// reveals of the tally.
pub(super) struct Left {
    pub(super) rest: Vec<Data>,
    pub(super) inner: Vec<(Dot, usize)>,
    pub(super) ends: Vec<Data>,
}

/// Marks the words of these vectors.
pub(super) fn mark_words(round: &Round, ask: &mut [bool]) {
    for k in 0..round.taken.len() {
        mark_word(round.all[round.taken[k]].word, ask);
    }
}

pub(super) fn mark_word(word: Option<usize>, ask: &mut [bool]) {
    if let Some(w) = word {
        ask[w] = true;
    }
}

/// The lanes of a vector, where whole values count singly.
pub(super) fn lanes(plan: &Plan, load: &Load) -> usize {
    if let (Carry::Plain(step), true) = (&load.carry, load.ring.whole()) {
        return plan.steps[*step].count;
    }
    load.ask.count
}

/// The place of a vector of whole values.
pub(super) fn whole_at(load: &Load) -> Option<usize> {
    if let (Carry::Plain(at), true) = (&load.carry, load.ring.whole()) { Some(*at) } else { None }
}

pub(super) fn take_levels(levels: &[Place], rest: &mut [Data], out: &mut Vec<Data>) {
    for l in 0..levels.len() {
        out.push(core::mem::replace(&mut rest[levels[l].0], Data::None));
    }
}

pub(super) fn take_lasts(lasts: &[Last], rest: &mut [Data], out: &mut Vec<Data>) {
    for i in 0..lasts.len() {
        out.push(core::mem::replace(&mut rest[lasts[i].place.0], Data::None));
    }
}

impl Left {
    /// What waits for test number t: for each level, each place of Open and the tally.
    pub(super) fn of(&mut self, test: &Test, t: usize) -> Vec<Data> {
        let mut out = Vec::new();
        take_levels(&test.levels, &mut self.rest, &mut out);
        take_lasts(&test.lasts, &mut self.rest, &mut out);
        out.push(core::mem::replace(&mut self.ends[t], Data::None));
        out
    }
}
