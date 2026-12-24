//! Dealing: the numbers that dealers enter for lines. Each dealer has one vector of inputs for each slot, modulus and
//! time, and the words of a set of lines are cut from these.
use crate::gates::Builder;
use crate::gates::Gates;
use crate::profile::Code;
use crate::profile::in_turn;
use seed_engine::Set;
use seed_engine::program::Factors;
use seed_engine::program::Family;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::run::Run;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// A secret vector.
pub type Secret<T> = Zeroizing<Vec<T>>;

/// The groups from which a pool takes a further turn of dealers.
const STRETCH: usize = 64;

/// Who gives the numbers of an entry.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Owner {
    /// A dealer, with its vector of inputs and the first lane there.
    Dealer(usize, usize, usize),
    /// The holders outside a set of leaders.
    Outside(Set),
}

/// A vector of numbers under one word of a run of groups.
pub struct Entry {
    /// The owner.
    pub owner: Owner,
    /// Lanes.
    pub count: usize,
    /// The slots of its bits and of its residues.
    pub slots: (usize, usize),
    /// Whether it lies modulo q.
    pub long: bool,
    /// Whether its numbers read a reply.
    pub late: bool,
    /// Its residues xi, if it has any.
    pub source: Option<Wire>,
    /// The side of its ties, once it is made.
    pub side: Option<Wire>,
    /// The bits of a set's numbers.
    pub bits: Vec<Wire>,
}

/// A dealer's vector of inputs.
pub struct Bin {
    /// The dealer.
    pub owner: usize,
    slot: usize,
    long: bool,
    late: bool,
    count: usize,
    entries: Vec<usize>,
    /// The digits, lowest first.
    pub inputs: Vec<Wire>,
}

/// Which numbers of a set of lines read a reply.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Late {
    /// None.
    No,
    /// Those that absorb a public number: x_1, or the number of the leaders' set.
    First,
    /// All, and they have no residues of their own (leaders only).
    All,
}

/// A pool of lines.
#[derive(Clone, Copy)]
pub struct Pool {
    /// The least number of lines.
    pub lines: usize,
    /// The slot of the residues.
    pub slot: usize,
    /// The turn of the dealers, or None if they take turns.
    pub turn: Option<usize>,
}

/// A set of lines in one slot.
pub struct Lines {
    /// Whether they lie modulo q.
    pub long: bool,
    /// The groups, and the lines of a group.
    pub groups: usize,
    /// See groups.
    pub each: usize,
    /// The first group and the groups of each pool.
    pub pools: Vec<(usize, usize)>,
    /// For each word the runs of lanes (entry, first lane, count).
    pub words: Vec<Vec<(usize, usize, usize)>>,
}

impl Lines {
    /// All lanes.
    pub fn count(&self) -> usize {
        self.groups * self.each
    }

    /// The lane of line number i of a pool, for i under its groups times each.
    pub fn lane(&self, pool: usize, i: usize) -> usize {
        let (first, groups) = self.pools[pool];
        i / groups * self.groups + first + i % groups
    }

    /// Puts the lanes of leaders in another order: the runs (first lane, count) follow each other.
    pub fn reorder(&mut self, runs: &[(usize, usize)]) {
        for w in 0..self.words.len() {
            self.words[w] = reordered(&self.words[w], runs);
        }
    }
}

/// A run of lanes: an entry, its first lane and the count.
type Lanes = (usize, usize, usize);

/// Appends the runs of a word that cover len lanes from lane from on.
fn cover(word: &[Lanes], from: usize, len: usize, out: &mut Vec<Lanes>) {
    let mut at = 0;
    for i in 0..word.len() {
        let here = word[i];
        let (entry, first, count) = here;
        let start = if from > at { from } else { at };
        let end = if from + len < at + count { from + len } else { at + count };
        if start < end {
            out.push((entry, first + start - at, end - start));
        }
        at += count;
    }
}

fn reordered(word: &[Lanes], runs: &[(usize, usize)]) -> Vec<Lanes> {
    let mut out = Vec::new();
    for r in 0..runs.len() {
        cover(word, runs[r].0, runs[r].1, &mut out);
    }
    out
}

/// All entries and vectors of inputs of a program.
pub struct Dealing {
    code: Code,
    preparers: Set,
    turn: usize,
    /// The entries.
    pub entries: Vec<Entry>,
    /// The vectors of inputs.
    pub bins: Vec<Bin>,
}

/// The ring and the digits of a modulus.
fn width(long: bool) -> (Ring, usize) {
    if long { (Ring::Residue, 23) } else { (Ring::Short, 10) }
}

/// The family of dealer or line i under word w, and whether it absorbs. within holds the earlier leaders.
fn family(code: &Code, dealers: &[usize], w: usize, i: usize, within: Set) -> (Family, bool) {
    match code {
        Code::Leaders(f) => {
            if w < *f {
                (Family::Known(dealers[w], within), false)
            } else {
                (Family::One(within), true)
            }
        }
        Code::Circulant(_) => (Family::Known(dealers[i], 0), w == 0),
    }
}

/// The digits with the weights 2^i.
pub fn weighed(digits: &[Wire]) -> Vec<(Wire, u32)> {
    let mut out = Vec::with_capacity(digits.len());
    for d in 0..digits.len() {
        out.push((digits[d], 1 << d));
    }
    out
}

/// The runs of lanes of word w, dealer by dealer and run by run.
fn word_of(runs: &[(Vec<usize>, usize)], each: usize, w: usize) -> Vec<Lanes> {
    let mut out = Vec::new();
    for k in 0..each * runs.len() {
        let (i, r) = (k / runs.len(), k % runs.len());
        out.push((runs[r].0[w * each + i], 0, runs[r].1));
    }
    out
}

/// The points of a wire of residues, or the values that this party knows.
fn read(run: &Run, source: Wire, values: bool) -> &[u32] {
    if values { run.known_residues(source) } else { run.residues(source) }
}

/// Enters numbers digit by digit.
fn enter_digits(run: &mut Run, digits: &[Wire], numbers: &[u32]) {
    let mut planes = planes(numbers, digits.len());
    for d in 0..digits.len() {
        run.enter_bits(digits[d], core::mem::take(&mut planes[d]));
    }
}

impl Dealing {
    /// For a code and its preparers.
    pub fn new(code: Code, preparers: Set) -> Dealing {
        Dealing { code, preparers, turn: 0, entries: Vec::new(), bins: Vec::new() }
    }

    /// The open vector of a dealer for this slot, modulus and time, or the number of all vectors.
    fn bin(&self, owner: usize, slot: usize, long: bool, late: bool) -> usize {
        let mut at = self.bins.len();
        for i in 0..self.bins.len() {
            let b = &self.bins[i];
            if b.owner == owner && b.slot == slot && b.long == long && b.late == late && b.inputs.is_empty() {
                at = i;
            }
        }
        at
    }

    /// Puts the next entry into a vector of its dealer.
    fn file(&mut self, owner: usize, slot: usize, long: bool, late: bool, count: usize) -> Owner {
        let at = self.bin(owner, slot, long, late);
        if at == self.bins.len() {
            let (entries, inputs) = (Vec::new(), Vec::new());
            self.bins.push(Bin { owner, slot, long, late, count: 0, entries, inputs });
        }
        let (first, entry) = (self.bins[at].count, self.entries.len());
        let total = first + count;
        self.bins[at].count = total;
        self.bins[at].entries.push(entry);
        Owner::Dealer(owner, at, first)
    }

    fn entry(&mut self, c: &mut Builder, family: Family, mut e: Entry, drawn: bool) -> usize {
        c.turn_to(e.slots.1);
        if drawn {
            e.source = Some(c.program.source(family, width(e.long).0, e.count));
        }
        if let Family::Known(owner, _) = family {
            e.owner = self.file(owner, e.slots.0, e.long, e.late, e.count);
        }
        self.entries.push(e);
        self.entries.len() - 1
    }

    /// The entries of one run, word by word and dealer by dealer.
    fn run(
        &mut self,
        c: &mut Builder,
        turn: usize,
        like: (usize, (usize, usize), bool),
        late: Late,
    ) -> Vec<usize> {
        let (code, mut out, mut within) = (self.code, Vec::new(), 0);
        let (dealers, each) = (in_turn(self.preparers, turn, code.dealers()), code.lines());
        let (count, slots, long) = like;
        for k in 0..code.words() * each {
            let (family, first) = family(&code, &dealers, k / each, k % each, within);
            let (owner, source, side, bits) = (Owner::Outside(within), None, None, Vec::new());
            let waits = late == Late::All || (late == Late::First && first);
            let e = Entry { owner, count, slots, long, late: waits, source, side, bits };
            out.push(self.entry(c, family, e, late != Late::All));
            if each == 1 && k < dealers.len() {
                within |= 1 << dealers[k];
            }
        }
        out
    }

    /// The turn of the next run of a pool.
    fn next_turn(&mut self, named: Option<usize>) -> usize {
        let m = self.preparers.count_ones() as usize;
        match named {
            Some(turn) => turn,
            None => {
                if self.code.dealers() == m {
                    0
                } else {
                    self.turn += 1;
                    (self.turn - 1) % m
                }
            }
        }
    }

    /// The runs into which a pool with this many groups is cut.
    fn parts(&self, groups: usize, named: bool) -> usize {
        let (m, most) = (self.preparers.count_ones() as usize, groups.div_ceil(STRETCH));
        if groups > 0 && (named || self.code.dealers() == m) {
            1
        } else if most < m {
            most
        } else {
            m
        }
    }

    /// Appends the runs of a pool, and gives its groups.
    fn pool(
        &mut self,
        c: &mut Builder,
        like: (usize, bool, Late),
        pool: Pool,
        runs: &mut Vec<(Vec<usize>, usize)>,
    ) -> usize {
        let ((slot, long, late), here) = (like, pool.lines.div_ceil(self.code.lines()));
        let parts = self.parts(here, pool.turn.is_some());
        for k in 0..parts {
            let count = here * (k + 1) / parts - here * k / parts;
            let turn = self.next_turn(pool.turn);
            let entries = self.run(c, turn, (count, (slot, pool.slot), long), late);
            runs.push((entries, count));
        }
        here
    }

    /// Lines whose bits lie in a slot. It draws their residues.
    pub fn lines(&mut self, c: &mut Builder, slot: usize, long: bool, pools: &[Pool], late: Late) -> Lines {
        let (mut runs, mut spans, mut groups) = (Vec::new(), Vec::new(), 0);
        for i in 0..pools.len() {
            let here = self.pool(c, (slot, long, late), pools[i], &mut runs);
            spans.push((groups, here));
            groups += here;
        }
        let (each, mut words) = (self.code.lines(), Vec::new());
        for w in 0..self.code.words() {
            words.push(word_of(&runs, each, w));
        }
        Lines { long, groups, each, pools: spans, words }
    }

    /// The bits of a set's numbers, or the side of a dealer's ties.
    fn open_entry(&mut self, c: &mut Builder, i: usize, round: usize) {
        let e = &self.entries[i];
        let (owner, count, slots, late, (ring, digits)) = (e.owner, e.count, e.slots, e.late, width(e.long));
        if let Owner::Outside(set) = owner {
            let mut bits = Vec::with_capacity(digits);
            c.turn_to(slots.0);
            for _ in 0..digits {
                bits.push(c.program.of_set(set, count, round - 1));
            }
            self.entries[i].bits = bits;
        } else if late {
            c.turn_to(slots.1);
            self.entries[i].side = Some(c.program.given(ring, count, round - 1, 0));
        } else {
            self.entries[i].side = self.entries[i].source;
        }
    }

    /// The sides of the ties of a vector.
    fn sides(&self, bin: usize) -> Vec<Wire> {
        let (b, mut out) = (&self.bins[bin], Vec::new());
        for k in 0..b.entries.len() {
            if let Some(side) = self.entries[b.entries[k]].side {
                out.push(side);
            }
        }
        out
    }

    /// The inputs, ties and numbers of a vector.
    fn open_bin(&mut self, c: &mut Builder, i: usize, round: usize) {
        let b = &self.bins[i];
        let (owner, count, digits, mut inputs) = (b.owner, b.count, width(b.long).1, Vec::new());
        c.turn_to(b.slot);
        for _ in 0..digits {
            inputs.push(c.program.input(owner, Ring::Bit, count, round));
        }
        let tie = c.program.tie_parts(&self.sides(i));
        c.program.numbers(owner, &weighed(&inputs), Factors::Direct(tie, 1));
        self.bins[i].inputs = inputs;
    }

    /// Makes the inputs, ties and numbers of all early or all late entries so far, with the inputs in this round.
    pub fn open(&mut self, c: &mut Builder, late: bool, round: usize) {
        for i in 0..self.entries.len() {
            let e = &self.entries[i];
            if e.late == late && e.side.is_none() && e.bits.is_empty() {
                self.open_entry(c, i, round);
            }
        }
        for i in 0..self.bins.len() {
            if self.bins[i].late == late && self.bins[i].inputs.is_empty() {
                self.open_bin(c, i, round);
            }
        }
    }

    /// Digit d on a run of lanes.
    fn part(&self, (entry, from, len): Lanes, d: usize) -> (Wire, usize, usize) {
        match self.entries[entry].owner {
            Owner::Dealer(_, bin, at) => (self.bins[bin].inputs[d], at + from, len),
            Owner::Outside(_) => (self.entries[entry].bits[d], from, len),
        }
    }

    /// Digit d of a word.
    fn digit(&self, c: &mut Builder, word: &[Lanes], d: usize) -> Wire {
        let mut parts = Vec::new();
        for i in 0..word.len() {
            parts.push(self.part(word[i], d));
        }
        let whole = parts.len() == 1 && parts[0].2 == c.count(parts[0].0);
        if whole { parts[0].0 } else { c.concat(&parts) }
    }

    /// All digits of a word.
    fn digits(&self, c: &mut Builder, word: &[Lanes], long: bool) -> Vec<Wire> {
        let mut out = Vec::new();
        for d in 0..width(long).1 {
            out.push(self.digit(c, word, d));
        }
        out
    }

    /// The words of lines, digit by digit, in the present slot.
    pub fn words(&self, c: &mut Builder, lines: &Lines) -> Vec<Vec<Wire>> {
        let mut out = Vec::new();
        for w in 0..lines.words.len() {
            out.push(self.digits(c, &lines.words[w], lines.long));
        }
        out
    }

    /// Whether a party knows the numbers of an entry.
    pub fn knows(&self, entry: usize, me: usize) -> bool {
        match self.entries[entry].owner {
            Owner::Dealer(owner, ..) => owner == me,
            Owner::Outside(set) => (set >> me) & 1 == 0,
        }
    }

    /// The points of the residues under a word, or with values the residues that this party knows and zeros elsewhere.
    pub fn word(&self, run: &Run, lines: &Lines, w: usize, values: bool) -> Secret<u32> {
        let (mut out, mut at) = (Secret::new(vec![0; lines.count()]), 0);
        for i in 0..lines.words[w].len() {
            let (entry, from, len) = lines.words[w][i];
            if let Some(source) = self.entries[entry].source {
                let all = read(run, source, values);
                if !all.is_empty() {
                    out[at..at + len].copy_from_slice(&all[from..from + len]);
                }
            }
            at += len;
        }
        out
    }

    /// The points of the sums of all lines.
    pub fn mixed(&self, run: &Run, lines: &Lines) -> Secret<u32> {
        let mut words = Vec::new();
        for w in 0..lines.words.len() {
            words.push(self.word(run, lines, w, false));
        }
        let modulus = if lines.long { mldsa::Q } else { seed_engine::fp::MOD };
        Secret::new(crate::lines::mix(&self.code, &words, modulus))
    }

    /// An empty list of late numbers for each entry.
    pub fn blank(&self) -> Vec<Secret<u32>> {
        let mut out = Vec::new();
        for _ in 0..self.entries.len() {
            out.push(Secret::new(Vec::new()));
        }
        out
    }

    /// The numbers of a vector, entry by entry.
    fn joined(&self, run: &Run, bin: usize, numbers: &[Secret<u32>]) -> Secret<u32> {
        let b = &self.bins[bin];
        let mut all = Secret::new(Vec::with_capacity(b.count));
        for k in 0..b.entries.len() {
            self.append(run, b.entries[k], numbers, &mut all);
        }
        all
    }

    /// Enters the early numbers that this party knows, which are its residues, or the late ones, which numbers lists by
    /// entry.
    pub fn enter(&self, run: &mut Run, me: usize, late: bool, numbers: &[Secret<u32>]) {
        for i in 0..self.bins.len() {
            if self.bins[i].owner == me && self.bins[i].late == late {
                let all = self.joined(run, i, numbers);
                enter_digits(run, &self.bins[i].inputs, &all);
            }
        }
        for i in 0..self.entries.len() {
            let e = &self.entries[i];
            if e.late == late && !e.bits.is_empty() && self.knows(i, me) {
                let mut all = Secret::new(Vec::with_capacity(e.count));
                self.append(run, i, numbers, &mut all);
                enter_digits(run, &e.bits, &all);
            }
        }
    }

    /// One entry absorbs a public residue on each lane.
    fn shift(&self, run: &mut Run, me: usize, entry: usize, here: &[u32], numbers: &mut [Secret<u32>]) {
        if let Some(source) = self.entries[entry].source {
            if self.knows(entry, me) {
                numbers[entry] = Secret::new(moved(run.known_residues(source), here));
            }
            if let Some(side) = self.entries[entry].side {
                let points = moved(run.residues(source), here);
                run.give_residues(side, points);
            }
        }
    }

    /// Lets lines absorb a public residue on each lane: it gives the sides of their late ties, and writes the late
    /// numbers that this party knows.
    pub fn absorb(
        &self,
        run: &mut Run,
        me: usize,
        lines: &Lines,
        shift: &[u32],
        numbers: &mut [Secret<u32>],
    ) {
        let (w, mut at) = (if let Code::Leaders(f) = self.code { f } else { 0 }, 0);
        for i in 0..lines.words[w].len() {
            let (entry, _, len) = lines.words[w][i];
            self.shift(run, me, entry, &shift[at..at + len], numbers);
            at += len;
        }
    }

    /// Appends the numbers of an entry: its residues if it is early, and else those that late lists.
    fn append(&self, run: &Run, entry: usize, late: &[Secret<u32>], out: &mut Vec<u32>) {
        match self.entries[entry].source {
            Some(source) if !self.entries[entry].late => out.extend_from_slice(run.known_residues(source)),
            _ => out.extend_from_slice(&late[entry]),
        }
    }
}

fn moved(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = a.to_vec();
    for i in 0..out.len() {
        out[i] = mldsa::ring::add(out[i], b[i]);
    }
    out
}

/// One step of turn: words at this distance swap the bits under the mask.
#[inline(always)]
fn swap(x: &mut [u64; 32], step: usize, mask: u64) {
    for block in 0..16 / step {
        for i in 2 * step * block..2 * step * block + step {
            let t = ((x[i] >> step) ^ x[i + step]) & mask;
            x[i] ^= t << step;
            x[i + step] ^= t;
        }
    }
}

/// Turns a square of 32 by 32 bits, for two squares side by side: bit j of each half of word i goes to bit i of the
/// same half of word j.
fn turn(x: &mut [u64; 32]) {
    swap(x, 16, 0x0000_ffff_0000_ffff);
    swap(x, 8, 0x00ff_00ff_00ff_00ff);
    swap(x, 4, 0x0f0f_0f0f_0f0f_0f0f);
    swap(x, 2, 0x3333_3333_3333_3333);
    swap(x, 1, 0x5555_5555_5555_5555);
}

/// The bits of the values from 64 w on, turned.
fn square(values: &[u32], w: usize, x: &mut [u64; 32]) {
    let end = if values.len() < 64 * (w + 1) { values.len() } else { 64 * (w + 1) };
    *x = [0; 32];
    for i in 64 * w..end {
        x[i % 32] |= (values[i] as u64) << (i & 32);
    }
    turn(x);
}

/// Bits 0 to count - 1 of each value, as vectors of bits.
pub fn planes(values: &[u32], count: usize) -> Vec<Vec<u64>> {
    let (words, mut x) = (values.len().div_ceil(64), [0u64; 32]);
    let mut out = vec![vec![0u64; words]; count];
    for w in 0..words {
        square(values, w, &mut x);
        for b in 0..count {
            out[b][w] = x[b];
        }
    }
    x.zeroize();
    out
}

/// Adds weight times bit i of half to value i, for up to 32 values.
#[inline(always)]
fn add_half(part: &mut [u32], half: u32, weight: u32) {
    for i in 0..if part.len() < 32 { part.len() } else { 32 } {
        part[i] = part[i].wrapping_add(weight & ((half >> i) & 1).wrapping_neg());
    }
}

/// Adds weight times bit i of the vector to value i.
pub fn add_plane(values: &mut [u32], bits: &[u64], weight: u32) {
    for h in 0..values.len().div_ceil(32) {
        add_half(&mut values[32 * h..], (bits[h / 2] >> (32 * (h % 2))) as u32, weight);
    }
}
