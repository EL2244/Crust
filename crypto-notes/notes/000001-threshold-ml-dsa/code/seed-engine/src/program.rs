//! Programs. A wire here is a vector of values in one ring, and a place sends or opens a whole vector. Each wire has
//! the round after whose reply it stands (0 for the start), and a place runs in the round after its wires stand.
//! In names of the code, short means modulo p.
use crate::Abort;
use crate::Set;
use crate::keys::Terms;
use crate::prime::Six;
use crate::wire;

#[cfg(feature = "firm")]
pub(crate) mod audit;
mod covering;
#[cfg(feature = "firm")]
pub(crate) mod firm;
mod parts;
mod runs;
#[cfg(feature = "sealed")]
mod sealed;
mod spread;
pub(crate) use runs::Checked;
#[cfg(feature = "firm")]
pub(crate) use runs::least;

/// The sums of the link.
pub const SUMS: usize = 9;
/// The bits of a quotient of the link.
pub const QUOTIENT_BITS: usize = 43;
/// The most numbers of one dealer.
pub const MOST_NUMBERS: usize = 1 << 20;

/// The groups of a block of the first level from which the second level in K keeps groups whole.
const SPLIT: usize = 64;

/// The ring of a vector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ring {
    /// Bits, with points in E.
    Bit,
    /// Residues modulo q.
    Residue,
    /// Whole values in K.
    K,
    /// Whole values in F.
    F,
    /// Values modulo 2^n for n from 1 to 41, with points in the Galois ring over E.
    Z(usize),
    /// Whole values in the check ring GR(2^n, 256), for n = 17 or 41 unless the program names another.
    L(usize),
    /// Residues modulo prime::P.
    P,
    /// Whole values in their check ring, prime::Six.
    Six,
    /// Residues modulo p = 1021.
    Short,
    /// Whole values in the field of p^26 elements.
    P26,
    /// Residues modulo large::P, a larger prime of 49 bits.
    Large,
    /// Whole values in their check ring, large::Six.
    Large6,
}

impl Ring {
    /// Bytes of count values.
    pub fn bytes(self, count: usize) -> usize {
        match self {
            Ring::Bit => wire::bytes(count, 1),
            Ring::Residue => wire::bytes(count, 23),
            Ring::K | Ring::F => 32 * count,
            Ring::Z(n) => wire::bytes(count, n),
            Ring::L(n) => 32 * n * count,
            Ring::P => wire::bytes(count, 49),
            Ring::Six => Six::BYTES * count,
            Ring::Short => wire::bytes(count, 10),
            Ring::P26 => wire::bytes(count, 260),
            Ring::Large => wire::bytes(count, 49),
            Ring::Large6 => wire::bytes(6 * count, 49),
        }
    }

    /// Bytes of one element of each of these rings, each in whole bytes.
    pub fn elements(rings: &[Ring]) -> usize {
        let mut sum = 0;
        for i in 0..rings.len() {
            sum += rings[i].bytes(1);
        }
        sum
    }

    /// Whether its values are whole elements of a check ring.
    pub fn whole(self) -> bool {
        matches!(self, Ring::K | Ring::F | Ring::L(_) | Ring::Six | Ring::P26 | Ring::Large6)
    }
}

/// A wire, by its number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wire(pub(crate) usize);
/// A public vector: a reply, or a vector that the caller computes from public values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Public(pub(crate) usize);
/// A place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place(pub(crate) usize);
/// A vector of ties.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tie(pub(crate) usize);

/// A public list of lane numbers, which the caller gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Picks(pub(crate) Public);
/// An open place whose rows wait for a later kept place (Program::early).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Early(pub(crate) usize);
/// A check of a run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Check(pub(crate) usize);

/// The most lanes of an entry, rows and terms of a dot, and the greatest distance in a side.
pub const MOST_DOT: usize = 1 << 20;
/// The lane number that picks a zero.
pub const NONE: u32 = u32::MAX;
/// The sums of the link modulo p.
pub const SHORT_SUMS: usize = 20;
/// The bits of a quotient of these sums.
pub const SHORT_QUOTIENT_BITS: usize = 31;

/// One side of a dot. The wire is cut into entries of outer lanes each. Entry (i, b) of the side is entry
/// start + i row + b step of the wire, or zeros if the wire has no such entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct View {
    /// The wire.
    pub wire: Wire,
    /// The first entry.
    pub start: isize,
    /// The distance between two rows or columns.
    pub row: isize,
    /// The distance between two terms.
    pub step: isize,
}

impl View {
    /// Whether the first entry and both distances lie in their range.
    fn near(&self) -> bool {
        let most = MOST_DOT as isize;
        let low = (-most <= self.start) & (-most <= self.row) & (-most <= self.step);
        low & (self.start <= most) & (self.row <= most) & (self.step <= most)
    }

    /// The entry (i, b) among count entries, if there is one.
    pub(crate) fn entry(&self, i: usize, b: usize, count: usize) -> Option<usize> {
        let at = self.start + i as isize * self.row + b as isize * self.step;
        if 0 <= at && at < count as isize { Some(at as usize) } else { None }
    }
}

/// Sums of products on bits or modulo p. Lane (r cols + c) outer + o is the sum over b under inner of lane o of the
/// left entry (r, b) times lane o of the right entry (c, b). The lanes of one r and o, or of one c and o, form one group
/// of the check, so all of them join into inner times outer products of whole values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dot {
    /// The left side.
    pub left: View,
    /// The right side.
    pub right: View,
    /// Lanes of an entry.
    pub outer: usize,
    /// Rows.
    pub rows: usize,
    /// Columns, up to 256 for bits and 26 modulo p.
    pub cols: usize,
    /// Terms of each sum.
    pub inner: usize,
}

impl Dot {
    /// Whether the sizes lie in their range, for sides in this ring.
    fn sized(&self, ring: Ring) -> bool {
        let most = if ring == Ring::Bit { 256 } else { 26 };
        let some = (0 < self.outer) & (0 < self.rows) & (0 < self.cols) & (0 < self.inner);
        some & (self.outer <= MOST_DOT)
            & (self.rows <= MOST_DOT)
            & (self.cols <= most)
            & (self.inner <= MOST_DOT)
    }

    /// The dot as the check reads it, where the columns lie along the basis, and the side that reads its own lanes. The
    /// sides change places if the rows are more than the columns and fit a group of pack lanes.
    pub(crate) fn checked(&self, pack: usize) -> (Dot, View) {
        let (mut d, cols) = (*self, self.cols as isize);
        if d.cols < d.rows && d.rows <= pack {
            (d.left, d.right, d.rows, d.cols) = (self.right, self.left, self.cols, self.rows);
            return (d, View { wire: d.left.wire, start: 0, row: cols, step: 1 });
        }
        (d, View { wire: d.left.wire, start: 0, row: 1, step: cols })
    }
}

/// The factors of a vector of numbers in the sums of the link.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Factors {
    /// Number l stands in tie l of the vector alone, with this factor.
    Direct(Tie, u32),
    /// The caller gives the sums of weights times factors, under this number (Program::factors).
    Given(usize),
}

/// The sets whose seeds give pieces of a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    /// All sets. Nobody knows the value.
    All,
    /// The sets without the owner that hold the given set. The owner knows the value.
    Known(usize, Set),
    /// One set. All holders outside it know the value.
    One(Set),
}

impl Family {
    /// Whether the set belongs to the family.
    pub fn holds(self, set: Set) -> bool {
        match self {
            Family::All => true,
            Family::Known(owner, within) => (set >> owner) & 1 == 0 && set & within == within,
            Family::One(u) => set == u,
        }
    }
}

/// The long streams of a seed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Use {
    /// Sources.
    Source,
    /// Masks of places, and the last masks.
    Mask,
    /// Blinds.
    Blind,
    /// The sources of a step outside all batches, and the blocks that Pieces reads, also inside a batch.
    Release,
    /// Masks and last masks of runs.
    RunMask,
    /// Blinds of runs.
    RunBlind,
}

/// What a piece reads from a stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unit {
    /// Words of eight bytes, for bits and values of K.
    Word,
    /// Strings of four bytes, for residues modulo q.
    String,
    /// Numbers of 2, 4 or 8 bytes, for values modulo 2^n with n up to 16, up to 32 and above.
    Number(usize),
    /// Numbers of 4 bytes whose low 17 bits r also give the residue next to P r / 2^17.
    Up,
    /// Strings of eight bytes, for residues modulo P.
    Prime,
    /// The same, where a residue r also gives 2^41 r / P, rounded down.
    Down,
    /// Numbers of 4 bytes whose low 26 bits count, modulo 2^17, P and q.
    Small,
    /// Strings of ten bits, three in four bytes, for residues modulo p.
    Short,
    /// Strings of eight bytes, for residues modulo the prime of the module large.
    Large,
}

impl Unit {
    /// The bytes that len units fill.
    pub fn bytes(self, len: usize) -> usize {
        match self {
            Unit::Word | Unit::Prime | Unit::Down | Unit::Large => 8 * len,
            Unit::String | Unit::Up | Unit::Small => 4 * len,
            Unit::Number(bytes) => bytes * len,
            Unit::Short => 4 * len.div_ceil(3),
        }
    }

    /// The blocks of 16 bytes that len units fill.
    pub fn blocks(self, len: usize) -> usize {
        self.bytes(len).div_ceil(16)
    }
}

/// A run of a stream whose pieces come from one family and read one unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Region {
    /// The stream.
    pub stream: Use,
    /// The family.
    pub family: Family,
    /// What its pieces read.
    pub unit: Unit,
    /// The slot of its values.
    pub slot: usize,
    /// The further slots in which its wires are held, one bit for each.
    pub also: u32,
    /// In a run, the number of the name of its stream, and the position in whose range for its class it lies.
    pub name: (usize, usize),
    /// The region whose pieces it holds in another slot.
    pub copy: Option<usize>,
    /// Whether it takes no further wire.
    pub apart: bool,
    /// Its units.
    pub len: usize,
    /// Its first block of 16 bytes in the stream.
    pub start: usize,
}

/// How a wire gets its points.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Op {
    /// From a region, at this word or string.
    Drawn(usize, usize),
    /// The second form of the pieces at this place of a region.
    Second(usize, usize),
    /// A value modulo 2^n, read modulo 2.
    Low(Wire),
    /// A sum of bits and a constant.
    Sum(Vec<Wire>, bool),
    /// From the caller, with the value at the parties that know it.
    Given,
    /// A value that the holders of the set's seed give, times phi of the set.
    OfSet(Set),
    /// The mask of the place plus its reply.
    Shown,
    /// A sum of bits.
    Xor(Wire, Wire),
    /// One plus a bit.
    Not(Wire),
    /// A bit times a public bit.
    And(Wire, Public),
    /// A bit plus a public bit.
    Flip(Wire, Public),
    /// Runs of lanes of other vectors of bits (wire, first lane, count), one after another.
    Concat(Vec<(Wire, usize, usize)>),
    /// Lanes of these vectors of bits, joined, by a public list.
    Pick(Vec<Wire>, Picks),
    /// Zeros.
    Zero,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Node {
    pub ring: Ring,
    pub count: usize,
    pub ready: usize,
    /// The parties that know the values.
    pub known: Set,
    /// Whether the caller reads the points of these bits.
    pub output: bool,
    pub slot: usize,
    /// Whether no form may read it, as the mask of a loose place.
    pub sealed: bool,
    pub op: Op,
}

/// A sum of products of two wires and one wire, lane by lane.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Form {
    /// The products.
    pub products: Vec<(Wire, Wire)>,
    /// The linear part.
    pub linear: Option<Wire>,
    /// For s with whole polynomials of 256 lanes and x with as many lanes for each 256 of the form, the sums over l of
    /// x_l(X) s_l(1 / X) modulo X^256 + 1, for the polynomials of s and of each run of x. Modulo either prime, x and s
    /// have up to 32 polynomials each, and the form takes the first 256 or fewer coefficients of the one sum.
    pub star: Option<(Wire, Wire)>,
}

impl Form {
    /// One product and a linear part.
    pub fn product(a: Wire, b: Wire, linear: Option<Wire>) -> Form {
        Form { products: vec![(a, b)], linear, star: None }
    }

    /// A wire alone.
    pub fn linear(a: Wire) -> Form {
        Form { products: Vec::new(), linear: Some(a), star: None }
    }

    /// Whether its points have the degree 2f.
    fn multiplies(&self) -> bool {
        !self.products.is_empty() || self.star.is_some()
    }

    /// Whether it is x x + x.
    fn squares(&self) -> bool {
        let one = self.products.len() == 1 && self.star.is_none();
        one && self.products[0].0 == self.products[0].1 && self.linear == Some(self.products[0].0)
    }

    /// Whether it reads a marked wire.
    fn reads(&self, marked: &[bool]) -> bool {
        let mut out = false;
        for i in 0..self.products.len() {
            out |= marked[self.products[i].0.0] || marked[self.products[i].1.0];
        }
        if let Some(a) = self.linear {
            out |= marked[a.0];
        }
        if let Some((x, s)) = self.star {
            out |= marked[x.0] || marked[s.0];
        }
        out
    }
}

/// A sum place whose terms are cut to cells of (q - 1) / 2^bits residues.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cut {
    /// The values of one group. A padded term of q - 1 makes its group void at this sender.
    pub group: usize,
    /// Bits of a cell.
    pub bits: usize,
    /// Bits of the reply, the top ones of the sum of the cells.
    pub kept: usize,
    /// What an honest coordinator adds to the sum of the cells before it rounds.
    pub offset: u32,
}

/// The kind of a place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A list of values less masks, by their owner.
    Input(usize),
    /// A list of public values, by their sender.
    Note(usize),
    /// A form less a mask, which gives a wire.
    Kept,
    /// A form, which gives a public vector.
    Open,
    /// A form less a whole mask, unchecked, with a private reply to the target.
    Loose(usize),
    /// Private terms modulo q, sent whole.
    Sum,
    /// Private terms modulo q, cut. Each sender lists one bit for each group (void), and then sends its cells.
    Cut(Cut),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Step {
    pub round: usize,
    pub kind: Kind,
    pub ring: Ring,
    pub count: usize,
    pub senders: Set,
    /// The form, or None where the points of the form or the terms are handed in.
    pub form: Option<Form>,
    pub mask: Option<Wire>,
    pub out: Option<Wire>,
    /// The public reply. For inputs and kept places it is the list or sum that joins the mask.
    pub public: Option<Public>,
    /// The bits for void groups of all senders in turn.
    pub voids: Option<Public>,
    /// The slot of a place that travels in a bundle of its round.
    pub packed: Option<usize>,
    /// Whether the caller reads the reply of a kept place on bits.
    pub read: bool,
    /// The slot of its form and mask, or of the X that it opens, else 0. An input's mask may lie elsewhere.
    pub slot: usize,
    /// A dot that joins the form.
    pub dot: Option<Dot>,
    /// The dot whose points stand for the right side of dot, at an early place.
    pub inner: Option<Dot>,
    /// Further linear parts, each in a slot of its own.
    pub parts: Vec<Wire>,
    /// The mask and the wire in further slots.
    pub also: Vec<(Wire, Wire)>,
    /// The targets that do not see the reply, or none, and the number of their part of the round.
    pub unseen: Set,
    pub part: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Shown {
    pub ring: Ring,
    pub count: usize,
    pub ready: usize,
    pub given: bool,
}

/// A vector of rows: the form less the wire less the public vector is zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Line {
    pub ring: Ring,
    pub count: usize,
    pub form: Form,
    pub wire: Option<Wire>,
    pub public: Option<Public>,
    /// The slot, or None for one row whose linear part has lane s in slot s.
    pub slot: Option<usize>,
    /// The rule under which tests leave the line out.
    pub rule: u64,
    /// A dot that joins the form. The groups of the line are then those of the dot.
    pub dot: Option<Dot>,
    /// Further linear parts, each in a slot of its own.
    pub parts: Vec<Wire>,
    /// In a run, the number of the name under which it was made.
    pub name: usize,
}

impl Line {
    /// A line with no dot and no further part.
    pub fn plain(
        (ring, count): (Ring, usize),
        form: Form,
        (wire, public): (Option<Wire>, Option<Public>),
        slot: Option<usize>,
        rule: u64,
    ) -> Line {
        Line { ring, count, form, wire, public, slot, rule, dot: None, parts: Vec::new(), name: 0 }
    }

    /// Its groups, each with one weight, where other small values go pack to a group.
    pub fn groups(&self, pack: usize) -> usize {
        if let Some(dot) = self.dot {
            dot.checked(pack).0.rows * dot.outer
        } else {
            self.count.div_ceil(pack)
        }
    }

    /// The whole products into which its dot joins.
    pub fn joined(&self) -> usize {
        if let Some(dot) = self.dot { dot.inner * dot.outer } else { 0 }
    }
}

/// A vector of numbers of one dealer: lane l is the sum of weight times bit l over the listed wires.
#[derive(Clone, Debug)]
pub(crate) struct Numbers {
    pub owner: usize,
    pub count: usize,
    pub bits: Vec<(Wire, u32)>,
    pub factors: Factors,
    /// The number of its modulus.
    pub modulus: usize,
}

/// The sums of the link for one modulus.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Modulus {
    /// The ring of the sides, and its check ring.
    pub ring: Ring,
    pub check: Ring,
    pub value: u32,
    pub sums: usize,
    /// Bits of N_t and of k_t.
    pub bits: usize,
    pub quotient: usize,
}

/// q and p.
pub(crate) const MODULI: [Modulus; 2] = [
    Modulus {
        ring: Ring::Residue,
        check: Ring::F,
        value: mldsa::Q,
        sums: SUMS,
        bits: 23,
        quotient: QUOTIENT_BITS,
    },
    Modulus {
        ring: Ring::Short,
        check: Ring::P26,
        value: crate::fp::MOD,
        sums: SHORT_SUMS,
        bits: 10,
        quotient: SHORT_QUOTIENT_BITS,
    },
];

/// A dealer's wires and note for the sums of one modulus.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Sums {
    /// The number of the modulus.
    pub modulus: usize,
    /// The residues nu_t, and the bits of N_t, sum by sum.
    pub nu: Wire,
    pub nu_bits: Wire,
    /// The note of the e_t, and the bits of k_t, sum by sum.
    pub gaps: Place,
    pub quotients: Wire,
}

/// The places and wires of one dealer's link.
#[derive(Clone, Debug)]
pub(crate) struct Dealer {
    pub owner: usize,
    /// Its vectors of numbers, by their places in the list of all.
    pub numbers: Vec<usize>,
    /// Its sums, for each modulus under which it has numbers.
    pub sums: Vec<Sums>,
    /// The depth d of the tree, and the list of d (d + 1) whole inputs.
    pub depth: usize,
    pub list: Place,
    /// Given wires of the rows: d left factors, d right factors and d claims, and the last claim.
    pub left: Wire,
    pub right: Wire,
    pub claims: Wire,
    pub last: Wire,
}

#[derive(Clone, Debug)]
pub(crate) struct Link {
    /// The last round that a tie reads.
    pub after: usize,
    /// The places of the two opened coins.
    pub coins: [Place; 2],
    pub dealers: Vec<Dealer>,
}

/// The check in one ring.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Folds {
    /// K, F, L, Six, P26 or Large6.
    pub ring: Ring,
    /// Its lines of bits or residues, then its lines of whole values, by their places in the list of all.
    pub small: Vec<usize>,
    pub whole: Vec<usize>,
    /// The round whose coins give the weights of its rows.
    pub weighed: usize,
    /// The block counts, and the place of each level. Empty if the ring has no product or the plan has no folds.
    pub blocks: Vec<usize>,
    pub levels: Vec<Place>,
    /// Whether the second level, too, cuts the lanes of groups and the whole entries apart.
    pub split: bool,
    /// The mask x_0 and the place that opens X, if there are levels and by_slot is empty.
    pub last: Option<(Wire, Place)>,
    /// Tested wires, gap included, and blinds at tested * t + i for the target of rank t (holder t in a run).
    pub tested: usize,
    pub blinds: Wire,
    /// The same blinds in slots from 1 on, if rows or ties may lie there. A run repeats slot 0 where none do.
    pub further: Vec<Wire>,
    /// With folds on slots, the claims of slot 0 and slots with rows. Then tested is 1 and further is empty.
    pub by_slot: Vec<Alone>,
    /// Whether it is such a claim. If so, it tests two wires with tested 1, and further holds its common.
    pub alone: bool,
}

/// The claim of one slot. Its blinds test X - x, and common, which all slots hold from the same pieces, tests its term
/// of the sum.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Alone {
    pub small: Vec<usize>,
    pub whole: Vec<usize>,
    pub mask: Wire,
    pub opens: Place,
    pub blinds: Wire,
    pub common: Wire,
}

/// The parties of a batch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Parties {
    /// The preparers.
    pub preparers: Set,
    /// The targets that do not prepare.
    pub outsiders: Set,
    /// The panel of 2f + 1 or more preparers for the levels of the check.
    pub wide: Set,
    /// The panel of f + 1 or more preparers for the opened coins and for X.
    pub narrow: Set,
    /// Whether the check folds. Without folds it needs 3f + 1 preparers.
    pub folds: bool,
}

/// A program under construction. A call that breaks a rule on sets or counts marks it as refused, which finish reports.
pub struct Program {
    plan: Plan,
    slot: usize,
    /// Whether residues modulo q and places that are not packed follow the slot.
    follows: bool,
    /// Whether places that all preparers send travel in bundles.
    packs: bool,
    /// In a run, the present name and position.
    name: (usize, usize),
    growth: runs::Growth,
    /// The bits of the check ring over 2^n, if the program names them.
    wide: Option<usize>,
    /// Whether gates lie in parts.
    hides: bool,
    refused: bool,
}

/// A finished program, with the places of the link and of the check.
#[derive(Clone, Debug)]
pub struct Plan {
    pub(crate) terms: Terms,
    pub(crate) parties: Parties,
    pub(crate) nodes: Vec<Node>,
    pub(crate) steps: Vec<Step>,
    pub(crate) publics: Vec<Shown>,
    pub(crate) lines: Vec<Line>,
    pub(crate) regions: Vec<Region>,
    /// The sides of each vector of ties, in runs that may lie in different slots.
    pub(crate) ties: Vec<Vec<Wire>>,
    pub(crate) numbers: Vec<Numbers>,
    /// The count of each vector of given factors.
    pub(crate) factors: Vec<usize>,
    /// The last round whose reply given factors read.
    pub(crate) factors_ready: usize,
    /// The first wire of the link and the check, which no caller can name.
    pub(crate) own_wires: usize,
    pub(crate) link: Option<Link>,
    /// The round whose coins give the weights of the rows.
    pub(crate) weighed: usize,
    pub(crate) folds: Vec<Folds>,
    /// Whether it is a run, with its checks.
    pub(crate) run: bool,
    pub(crate) checks: Vec<Checked>,
    /// Whether it runs on a covering.
    pub(crate) covered: bool,
    /// The places of each round, from round 1 at index 0.
    pub(crate) rounds: Vec<Vec<usize>>,
    /// What a firm program adds.
    #[cfg(feature = "firm")]
    pub(crate) firm: Option<firm::Firm>,
    #[cfg(feature = "sealed")]
    pub(crate) seals: Option<sealed::Seals>,
}

/// The members of a set, rising.
pub fn members(set: Set) -> Vec<usize> {
    let mut out = Vec::new();
    for j in 0..32 {
        if (set >> j) & 1 == 1 {
            out.push(j);
        }
    }
    out
}

fn number_bytes(n: usize) -> usize {
    if n <= 16 {
        2
    } else if n <= 32 {
        4
    } else {
        8
    }
}

/// What the pieces of count values read, and how many of these units.
fn pieces(ring: Ring, count: usize) -> (Unit, usize) {
    match ring {
        Ring::Bit => (Unit::Word, count.div_ceil(64)),
        Ring::K => (Unit::Word, 4 * count),
        Ring::Residue => (Unit::String, count),
        Ring::F => (Unit::String, 11 * count),
        Ring::Z(n) => (Unit::Number(number_bytes(n)), count),
        Ring::L(n) => (Unit::Number(number_bytes(n)), 256 * count),
        Ring::P => (Unit::Prime, count),
        Ring::Six => (Unit::Prime, 6 * count),
        Ring::Short => (Unit::Short, count),
        Ring::P26 => (Unit::Short, 26 * count),
        Ring::Large => (Unit::Large, count),
        Ring::Large6 => (Unit::Large, 6 * count),
    }
}

/// Whether two rings of small values have one check ring.
fn alike(a: Ring, b: Ring) -> bool {
    a == b || matches!((a, b), (Ring::Z(_), Ring::Z(_)))
}

/// Whether the ring holds values modulo 2^n.
fn binary(ring: Ring) -> bool {
    matches!(ring, Ring::Z(_))
}

/// Whether the ring serves checks alone.
fn checks(ring: Ring) -> bool {
    matches!(ring, Ring::L(_) | Ring::Six | Ring::Large6)
}

/// Whether the ring has a width that the engine serves.
fn served(ring: Ring) -> bool {
    !matches!(ring, Ring::Z(0 | 42..))
}

/// The count of blocks for len entries, where left levels remain.
fn cut_in(len: usize, left: usize) -> usize {
    let mut b = if len > 8 { 8 } else { len };
    while b > 2 && (b - 1).saturating_pow(left as u32) >= len {
        b -= 1;
    }
    b
}

fn larger(a: usize, b: usize) -> usize {
    if a < b { b } else { a }
}

/// The lines of small and of whole values of a check ring, its block counts, and whether groups stay whole.
type Lines = (Vec<usize>, Vec<usize>, Vec<usize>, bool);

/// The number of these lines.
fn size(lines: &Lines) -> usize {
    lines.0.len() + lines.1.len()
}

impl Program {
    /// An empty program.
    pub fn new(terms: &Terms, parties: Parties) -> Program {
        let (p, f) = (parties, terms.f as u32);
        let good = terms.valid()
            && (p.preparers | p.outsiders) >> terms.n == 0
            && p.preparers & p.outsiders == 0
            && (p.wide | p.narrow) & !p.preparers == 0
            && p.wide.count_ones() > 2 * f
            && p.narrow.count_ones() > f
            && (p.folds || p.preparers.count_ones() > 3 * f)
            && (terms.slots == 1 || p.preparers.count_ones() as usize == terms.n);
        let plan = Plan {
            terms: *terms,
            parties,
            nodes: Vec::new(),
            steps: Vec::new(),
            publics: Vec::new(),
            lines: Vec::new(),
            regions: Vec::new(),
            ties: Vec::new(),
            numbers: Vec::new(),
            factors: Vec::new(),
            factors_ready: 0,
            own_wires: 0,
            link: None,
            weighed: 0,
            folds: Vec::new(),
            run: false,
            checks: Vec::new(),
            covered: false,
            rounds: Vec::new(),
            #[cfg(feature = "firm")]
            firm: None,
            #[cfg(feature = "sealed")]
            seals: None,
        };
        let growth = runs::Growth::default();
        Program {
            plan,
            slot: 0,
            follows: false,
            packs: true,
            name: (0, 0),
            growth,
            wide: None,
            hides: false,
            refused: !good,
        }
    }

    /// All holders, or none if the terms are refused.
    fn holders(&self) -> Set {
        if self.plan.terms.valid() { (1 << self.plan.terms.n) - 1 } else { 0 }
    }

    fn need(&mut self, holds: bool) {
        self.refused |= !holds;
    }

    fn node(&mut self, ring: Ring, count: usize, ready: usize, known: Set, op: Op) -> Wire {
        self.need((count > 0) & served(ring));
        let slot = self.slot_of(ring);
        self.plan.nodes.push(Node { ring, count, ready, known, output: false, sealed: false, slot, op });
        Wire(self.plan.nodes.len() - 1)
    }

    /// Turns to a slot. New wires lie in it, those modulo q and over F only after follow, and those modulo a prime of 49
    /// bits never. Sums and forms read wires of this slot alone.
    pub fn turn_to(&mut self, slot: usize) {
        self.need(slot < self.plan.terms.slots);
        self.slot = slot;
    }

    /// New wires modulo q or over F now lie in the present slot, as may unpacked places on bits or residues.
    pub fn follow(&mut self) {
        self.follows = true;
    }

    /// Names the bits n' of the check ring over 2^n, from 1 to 41. Each row modulo 2^n must have n <= n'.
    pub fn check_ring(&mut self, bits: usize) {
        self.need((1..=41).contains(&bits));
        self.wide = Some(bits);
    }

    /// Whether later places that all preparers send are packed. A batch starts with true, and a run with false.
    pub fn pack(&mut self, on: bool) {
        self.packs = on;
    }

    fn slot_of(&self, ring: Ring) -> usize {
        let first =
            matches!(ring, Ring::Residue | Ring::F | Ring::P | Ring::Six | Ring::Large | Ring::Large6);
        if self.follows || !first { self.slot } else { 0 }
    }

    fn here(&mut self, w: Wire) {
        let (slot, ring) = (self.plan.nodes[w.0].slot, self.plan.nodes[w.0].ring);
        let fits = (slot == self.slot_of(ring)) | (slot == self.slot);
        self.need(fits);
    }

    fn shown(&mut self, ring: Ring, count: usize, ready: usize, given: bool) -> Public {
        self.plan.publics.push(Shown { ring, count, ready, given });
        Public(self.plan.publics.len() - 1)
    }

    /// The round after whose reply a wire stands.
    pub fn ready(&self, w: Wire) -> usize {
        self.plan.ready(w)
    }

    /// The round after whose reply a public vector stands.
    pub fn ready_public(&self, p: Public) -> usize {
        self.plan.ready_public(p)
    }

    /// The values of a wire.
    pub fn count(&self, w: Wire) -> usize {
        self.plan.nodes[w.0].count
    }

    fn drawn(&mut self, stream: Use, family: Family, ring: Ring, count: usize) -> Wire {
        self.drawn_in(stream, family, ring, count, 0)[0]
    }

    /// A drawn wire, and the wires from the same pieces in the further slots of also. Their regions follow the first.
    fn drawn_in(&mut self, stream: Use, family: Family, ring: Ring, count: usize, also: u32) -> Vec<Wire> {
        let (out, at) =
            self.drawn_as(stream, family, (ring, count), pieces(ring, count), (self.slot_of(ring), also));
        for i in 0..out.len() {
            self.plan.nodes[out[i].0].slot = self.plan.regions[at + i].slot;
        }
        out
    }

    /// The parties that know the values of a family.
    fn knows(&mut self, family: Family) -> Set {
        let all = self.holders();
        match family {
            Family::All => 0,
            Family::Known(owner, within) => {
                let fits = (within & !all == 0) & (within.count_ones() as usize <= self.plan.terms.f);
                self.need((owner < 32) & ((self.plan.parties.preparers >> (owner % 32)) & 1 == 1) & fits);
                self.need((within >> (owner % 32)) & 1 == 0);
                1 << (owner % 32)
            }
            Family::One(u) => {
                self.need((u & !all == 0) & (u.count_ones() as usize == self.plan.terms.f));
                all & !u
            }
        }
    }

    /// The wires, and the number of the first region.
    fn drawn_as(
        &mut self,
        stream: Use,
        family: Family,
        (ring, count): (Ring, usize),
        (unit, len): (Unit, usize),
        (slot, also): (usize, u32),
    ) -> (Vec<Wire>, usize) {
        self.need((family == Family::All) | !binary(ring));
        self.need((unit != Unit::Large) | (family == Family::All));
        let known = self.knows(family);
        let mut at = self.plan.regions.len();
        for i in 0..self.plan.regions.len() {
            let r = &self.plan.regions[i];
            if r.stream == stream
                && r.family == family
                && r.unit == unit
                && r.also == also
                && r.copy.is_none()
                && r.name == self.name
                && r.slot == slot
                && !r.apart
            {
                at = i;
            }
        }
        let further = members(also);
        if at == self.plan.regions.len() {
            let (copy, apart, name, len, start) = (None, false, self.name, 0, 0);
            let first = Region { stream, family, unit, slot, also, name, copy, apart, len, start };
            self.plan.regions.push(first);
            for i in 0..further.len() {
                self.plan.regions.push(Region { slot: further[i], copy: Some(at), ..first });
            }
        }
        let (from, mut out) = (self.plan.regions[at].len, Vec::with_capacity(1 + further.len()));
        for i in 0..1 + further.len() {
            self.plan.regions[at + i].len += len;
            out.push(self.node(ring, count, 0, known, Op::Drawn(at + i, from)));
        }
        (out, at)
    }

    /// A wire in a region of its own in this slot, with new pieces or with those of the region named by copy.
    fn apart(&mut self, stream: Use, ring: Ring, count: usize, slot: usize, copy: Option<usize>) -> Wire {
        let (family, (unit, len), apart, also, name) = (Family::All, pieces(ring, count), true, 0, self.name);
        self.plan.regions.push(Region { stream, family, unit, slot, also, name, copy, apart, len, start: 0 });
        let out = self.node(ring, count, 0, 0, Op::Drawn(self.plan.regions.len() - 1, 0));
        self.plan.nodes[out.0].slot = slot;
        out
    }

    /// A source of residues over all sets that is held in slot 0 and in the present slot. Above slot 0 and
    /// before follow, only packed open places and tie_parts read the second wire.
    pub fn paired(&mut self, count: usize) -> (Wire, Wire) {
        let first = self.apart(Use::Source, Ring::Residue, count, 0, None);
        if self.slot == 0 {
            return (first, first);
        }
        (first, self.apart(Use::Source, Ring::Residue, count, self.slot, Some(self.plan.regions.len() - 1)))
    }

    /// Marks a vector of bits whose points the caller reads. A batch drops the points of other bits once it has no more
    /// use for them.
    pub fn output(&mut self, w: Wire) {
        self.plan.nodes[w.0].output = true;
    }

    /// A source from the seeds. Values modulo 2^n take all sets, and the check rings over 2^n and P have no sources.
    pub fn source(&mut self, family: Family, ring: Ring, count: usize) -> Wire {
        self.need(!checks(ring));
        self.drawn(Use::Source, family, ring, count)
    }

    /// Values modulo 2^17 over all sets, and the sum of the residues modulo P next to P / 2^17 times their pieces.
    pub fn source_up(&mut self, count: usize) -> (Wire, Wire) {
        let (ring, slot) = ((Ring::Z(17), count), (self.slot, 0));
        let first = self.drawn_as(Use::Source, Family::All, ring, (Unit::Up, count), slot).0[0];
        let up = self.second(first, Ring::P);
        self.plan.nodes[up.0].sealed = true;
        (first, up)
    }

    /// Residues modulo P over all sets, and the sum modulo 2^41 of 2^41 / P times their pieces, each rounded down.
    pub fn source_down(&mut self, count: usize) -> (Wire, Wire) {
        let (ring, slot) = ((Ring::P, count), (self.slot, 0));
        let first = self.drawn_as(Use::Source, Family::All, ring, (Unit::Down, count), slot).0[0];
        self.plan.nodes[first.0].sealed = true;
        (first, self.second(first, Ring::Z(41)))
    }

    /// Sums over all sets of pieces under 2^26: modulo P, modulo q, and modulo 2^17 in each slot, where no form reads them.
    pub fn source_small(&mut self, count: usize) -> (Wire, Wire, Vec<Wire>) {
        let (first, all) = (self.plan.regions.len(), self.everywhere(Use::Source, Ring::Z(17), count));
        for s in 0..all.len() {
            self.plan.regions[first + s].unit = Unit::Small;
            self.plan.nodes[all[s].0].sealed = true;
        }
        (self.second(all[0], Ring::P), self.second(all[0], Ring::Residue), all)
    }

    fn second(&mut self, first: Wire, ring: Ring) -> Wire {
        let Op::Drawn(region, at) = self.plan.nodes[first.0].op else { return first };
        self.node(ring, self.count(first), 0, 0, Op::Second(region, at))
    }

    /// Values over all sets that are held in each slot from the same pieces, in regions of their own.
    pub(crate) fn everywhere(&mut self, stream: Use, ring: Ring, count: usize) -> Vec<Wire> {
        let (first, mut out) = (self.plan.regions.len(), Vec::new());
        for slot in 0..self.plan.terms.slots {
            out.push(self.apart(stream, ring, count, slot, if slot > 0 { Some(first) } else { None }));
        }
        out
    }

    /// A source over K that is held in each slot.
    pub fn source_in_all_slots(&mut self, count: usize) -> Vec<Wire> {
        self.everywhere(Use::Source, Ring::K, count)
    }

    /// Values modulo 2^n, read modulo 2.
    pub fn low(&mut self, w: Wire) -> Wire {
        self.need(matches!(self.plan.nodes[w.0].ring, Ring::Z(_)) && !self.plan.nodes[w.0].sealed);
        self.here(w);
        self.node(Ring::Bit, self.count(w), self.ready(w), 0, Op::Low(w))
    }

    /// The sum of one or more vectors of bits, plus a constant.
    pub fn sum_of(&mut self, parts: &[Wire], one: bool) -> Wire {
        let (count, mut ready, mut known) = (self.count(parts[0]), 0, Set::MAX);
        for i in 0..parts.len() {
            self.bits(parts[i], count);
            self.here(parts[i]);
            ready = larger(ready, self.ready(parts[i]));
            known &= self.plan.nodes[parts[i].0].known;
        }
        self.node(Ring::Bit, count, ready, known, Op::Sum(parts.to_vec(), one))
    }

    /// A wire whose points the caller gives once the reply of round ready is in: a carried wire, or a linear
    /// function of wires with public coefficients. For bits, the parties in known also give its values.
    pub fn given(&mut self, ring: Ring, count: usize, ready: usize, known: Set) -> Wire {
        self.need(((known == 0) | (ring == Ring::Bit)) & !checks(ring));
        self.node(ring, count, ready, known, Op::Given)
    }

    /// Bits that the holders of the set's seed compute, and enter once the reply of round ready is in.
    pub fn of_set(&mut self, set: Set, count: usize, ready: usize) -> Wire {
        let known = self.knows(Family::One(set));
        self.node(Ring::Bit, count, ready, known, Op::OfSet(set))
    }

    /// A public vector of bits that the caller gives once the reply of round ready is in.
    pub fn given_public(&mut self, count: usize, ready: usize) -> Public {
        self.shown(Ring::Bit, count, ready, true)
    }

    fn bits(&mut self, w: Wire, count: usize) {
        self.need((self.plan.nodes[w.0].ring == Ring::Bit) & (self.plan.nodes[w.0].count == count));
    }

    /// a + b, on bits.
    pub fn xor(&mut self, a: Wire, b: Wire) -> Wire {
        let (count, known) = (self.count(a), self.plan.nodes[a.0].known & self.plan.nodes[b.0].known);
        self.bits(a, count);
        self.bits(b, count);
        self.here(a);
        self.here(b);
        self.node(Ring::Bit, count, larger(self.ready(a), self.ready(b)), known, Op::Xor(a, b))
    }

    /// 1 + a, on bits.
    pub fn not(&mut self, a: Wire) -> Wire {
        self.bits(a, self.count(a));
        self.here(a);
        self.node(Ring::Bit, self.count(a), self.ready(a), self.plan.nodes[a.0].known, Op::Not(a))
    }

    fn with_public(&mut self, a: Wire, p: Public, op: Op) -> Wire {
        let count = self.plan.publics[p.0].count;
        self.bits(a, count);
        self.here(a);
        self.need(self.plan.publics[p.0].ring == Ring::Bit);
        let ready = larger(self.ready(a), self.ready_public(p));
        self.node(Ring::Bit, count, ready, self.plan.nodes[a.0].known, op)
    }

    /// a times public bits.
    pub fn and(&mut self, a: Wire, p: Public) -> Wire {
        self.with_public(a, p, Op::And(a, p))
    }

    /// a plus public bits.
    pub fn flip(&mut self, a: Wire, p: Public) -> Wire {
        self.with_public(a, p, Op::Flip(a, p))
    }

    /// Runs of lanes (wire, first lane, count) of vectors of bits, one after another.
    pub fn concat(&mut self, parts: &[(Wire, usize, usize)]) -> Wire {
        let (mut count, mut ready, mut known) = (0, 0, Set::MAX);
        for i in 0..parts.len() {
            let (w, from, len) = parts[i];
            self.need((self.plan.nodes[w.0].ring == Ring::Bit) & (from + len <= self.count(w)));
            self.here(w);
            count += len;
            ready = larger(ready, self.ready(w));
            known &= self.plan.nodes[w.0].known;
        }
        self.node(Ring::Bit, count, ready, known, Op::Concat(parts.to_vec()))
    }

    /// Zero bits.
    pub fn zeros(&mut self, count: usize) -> Wire {
        self.node(Ring::Bit, count, 0, Set::MAX, Op::Zero)
    }

    /// A public list of count lane numbers that the caller gives once the reply of round ready is in.
    pub fn picks(&mut self, count: usize, ready: usize) -> Picks {
        Picks(self.shown(Ring::Residue, count, ready, true))
    }

    /// Lane i is lane by[i] of these vectors of bits, joined, or zero if there is no such lane. Nobody knows its values.
    pub fn pick(&mut self, from: &[Wire], by: Picks) -> Wire {
        let mut ready = self.ready_public(by.0);
        for i in 0..from.len() {
            self.bits(from[i], self.count(from[i]));
            self.here(from[i]);
            ready = larger(ready, self.ready(from[i]));
        }
        self.node(Ring::Bit, self.plan.publics[by.0.0].count, ready, 0, Op::Pick(from.to_vec(), by))
    }

    fn step(&mut self, round: usize, kind: Kind, ring: Ring, count: usize, senders: Set) -> usize {
        self.need((round > 0) & (count > 0) & (senders != 0) & (senders & !self.plan.parties.preparers == 0));
        let (form, mask, out, public, voids, packed) = (None, None, None, None, None, None);
        #[cfg(feature = "sealed")]
        self.enrol();
        self.plan.steps.push(Step {
            round,
            kind,
            ring,
            count,
            senders,
            form,
            mask,
            out,
            public,
            voids,
            packed,
            read: false,
            slot: 0,
            dot: None,
            inner: None,
            parts: Vec::new(),
            also: Vec::new(),
            unseen: 0,
            part: 0,
        });
        self.plan.steps.len() - 1
    }

    /// With two or more slots and packing on, a form on bits, modulo p or 2^n, or open modulo q travels in a
    /// bundle if all preparers send it and, in a firm batch, spans holds. After follow, kept forms modulo q
    /// do so too, and forms on small values may lie in any slot. All else lies in slot 0. It gives the slot.
    fn send(&mut self, at: usize, form: &Form) -> Option<usize> {
        let mut slot = self.slot_of(self.plan.steps[at].ring);
        if let Some(w) = form.linear {
            slot = self.plan.nodes[w.0].slot;
        }
        if !form.products.is_empty() {
            slot = self.plan.nodes[form.products[0].0.0].slot;
        }
        if let Some(dot) = self.plan.steps[at].dot {
            slot = self.plan.nodes[dot.left.wire.0].slot;
        }
        let (step, all) = (&mut self.plan.steps[at], self.plan.parties.preparers);
        let small = !step.ring.whole() && step.ring != Ring::P;
        let fits = small && (step.ring != Ring::Residue || step.kind == Kind::Open || self.follows);
        (step.form, step.slot) = (Some(form.clone()), slot);
        if self.plan.terms.slots > 1 && self.packs && fits && step.senders == all && step.ring != Ring::Large
        {
            step.packed = Some(slot);
        }
        #[cfg(feature = "firm")]
        if !self.spans(slot) {
            self.plan.steps[at].packed = None;
        }
        #[cfg(feature = "firm")]
        let step = &self.plan.steps[at];
        let (packed, whole, mask) = (step.packed.is_some(), step.ring.whole(), step.mask);
        self.need(packed | (slot == 0) | (self.follows & !whole));
        if let Some(mask) = mask {
            self.need(self.plan.nodes[mask.0].slot == slot);
        }
        Some(slot)
    }

    /// Gives a place its mask, its public reply and the wire that they form.
    fn masked(&mut self, at: usize, family: Family, known: Set) -> Wire {
        self.masked_in(at, family, known, 0)[0]
    }

    /// The same, with the mask and the wire in further slots too.
    fn masked_in(&mut self, at: usize, family: Family, known: Set, also: u32) -> Vec<Wire> {
        let (ring, count, round) =
            (self.plan.steps[at].ring, self.plan.steps[at].count, self.plan.steps[at].round);
        let (masks, mut out) = (self.drawn_in(Use::Mask, family, ring, count, also), Vec::new());
        self.plan.steps[at].mask = Some(masks[0]);
        self.plan.steps[at].public = Some(self.shown(ring, count, round, false));
        for i in 0..masks.len() {
            out.push(self.node(ring, count, round, known, Op::Shown));
            self.plan.nodes[out[i].0].slot = self.plan.nodes[masks[i].0].slot;
            if i > 0 {
                self.plan.steps[at].also.push((masks[i], out[i]));
            }
        }
        self.plan.steps[at].out = Some(out[0]);
        out
    }

    /// An input of bits or residues in this round. The owner enters the values of the wire before it sends.
    pub fn input(&mut self, owner: usize, ring: Ring, count: usize, round: usize) -> Wire {
        self.need((ring == Ring::Bit) | (ring == Ring::Residue));
        self.listed(owner, ring, count, round)
    }

    fn listed(&mut self, owner: usize, ring: Ring, count: usize, round: usize) -> Wire {
        let at = self.step(round, Kind::Input(owner), ring, count, 1 << (owner % 32));
        self.masked(at, Family::Known(owner, 0), 1 << (owner % 32))
    }

    /// A note of residues in this round. The sender hands them in before it sends.
    pub fn note(&mut self, sender: usize, count: usize, round: usize) -> (Place, Public) {
        self.noted(sender, Ring::Residue, count, round)
    }

    fn noted(&mut self, sender: usize, ring: Ring, count: usize, round: usize) -> (Place, Public) {
        self.need(sender < 32);
        let at = self.step(round, Kind::Note(sender), ring, count, 1 << (sender % 32));
        let public = self.shown(ring, count, round, false);
        self.plan.steps[at].public = Some(public);
        (Place(at), public)
    }

    /// The ring, count and round of readiness of a form, after a test that its wires agree.
    fn shape(&mut self, form: &Form) -> (Ring, usize, usize) {
        let mut all = Vec::new();
        for i in 0..form.products.len() {
            all.push(form.products[i].0);
            all.push(form.products[i].1);
        }
        if let Some(w) = form.linear {
            all.push(w);
        }
        if all.is_empty() {
            self.refused = true;
            return (Ring::Bit, 0, 0);
        }
        let (ring, count, mut ready) = (self.plan.nodes[all[0].0].ring, self.count(all[0]), 0);
        self.need(!checks(ring));
        if let Some((x, s)) = form.star {
            ready = self.starred(x, s, ring, count);
        }
        for i in 0..all.len() {
            self.need((self.plan.nodes[all[i].0].ring == ring) & (self.count(all[i]) == count));
            self.here(all[i]);
            self.need(self.plan.nodes[all[i].0].slot == self.plan.nodes[all[0].0].slot);
            self.need(!self.plan.nodes[all[i].0].sealed);
            ready = larger(ready, self.ready(all[i]));
        }
        (ring, count, ready)
    }

    /// The rules on the product of polynomials in a form, and the round after which its wires stand.
    fn starred(&mut self, x: Wire, s: Wire, ring: Ring, count: usize) -> usize {
        let same = self.plan.nodes[x.0].ring == ring && self.plan.nodes[s.0].ring == ring;
        let whole = count.is_multiple_of(256) && self.count(s).is_multiple_of(256);
        let sizes = whole && 256 * self.count(x) == self.count(s) * count;
        let (lanes, most) = (self.count(s), 32 * 256);
        let one = count <= 256 && self.count(x) == lanes && lanes.is_multiple_of(256) && lanes <= most;
        let prime = (ring == Ring::P) | (ring == Ring::Large);
        self.need(same && if prime { one } else { sizes && binary(ring) });
        self.need(!self.plan.nodes[x.0].sealed && !self.plan.nodes[s.0].sealed);
        self.here(x);
        self.here(s);
        larger(self.ready(x), self.ready(s))
    }

    fn panel(&mut self, panel: Set, products: bool) {
        let f = self.plan.terms.f as u32;
        self.need(panel.count_ones() > if products { 2 * f } else { f });
    }

    /// A kept place in the first round after its wires and after round after.
    pub fn keep(&mut self, form: Form, panel: Set, after: usize) -> Wire {
        self.keep_in(form, panel, after, 0)[0]
    }

    /// A kept place on bits whose mask is the low bit of a source modulo 2^n with no second form. The source masks this
    /// place alone, and no form reads it but its opened square. The caller reads the reply.
    pub fn keep_under(&mut self, form: Form, panel: Set, after: usize, drawn: Wire) -> (Wire, Public) {
        let ((ring, count, ready), mask) = (self.shape(&form), self.low(drawn));
        let plain = match self.plan.nodes[drawn.0].op {
            Op::Drawn(region, _) => matches!(self.plan.regions[region].unit, Unit::Number(_)),
            _ => false,
        };
        self.need(ring == Ring::Bit && plain);
        self.bits(mask, count);
        self.panel(panel, form.multiplies());
        let round = larger(ready, after) + 1;
        let (at, public) =
            (self.step(round, Kind::Kept, ring, count, panel), self.shown(ring, count, round, false));
        let out = self.node(ring, count, round, 0, Op::Shown);
        let step = &mut self.plan.steps[at];
        (step.mask, step.public, step.out, step.read) = (Some(mask), Some(public), Some(out), true);
        let (slot, rule) = (self.send(at, &form), crate::rule::KEPT_ROWS);
        self.plan.lines.push(Line::plain((ring, count), form, (Some(out), None), slot, rule));
        (out, public)
    }

    fn opened(&mut self, form: Form, panel: Set, after: usize, rule: u64) -> (Place, Public) {
        let (ring, count, ready) = self.shape(&form);
        self.panel(panel, form.multiplies());
        let round = larger(ready, after) + 1;
        let at = self.step(round, Kind::Open, ring, count, panel);
        let public = self.shown(ring, count, round, false);
        self.plan.steps[at].public = Some(public);
        let slot = self.send(at, &form);
        self.plan.lines.push(Line::plain((ring, count), form, (None, Some(public)), slot, rule));
        (Place(at), public)
    }

    /// An open place in the first round after its wires and after round after.
    pub fn open(&mut self, form: Form, panel: Set, after: usize) -> Public {
        self.opened(form, panel, after, crate::rule::OPEN_ROWS).1
    }

    /// A kept place whose wire is also held in other slots (one bit each), from one mask and reply. It gives
    /// the wire in the present slot (slot 0 for values modulo q before follow), then in the others, rising.
    pub fn keep_in(&mut self, form: Form, panel: Set, after: usize, slots: u32) -> Vec<Wire> {
        let (ring, count, ready) = self.shape(&form);
        self.panel(panel, form.multiplies());
        let fits = (slots >> self.plan.terms.slots == 0) & ((slots >> self.slot_of(ring)) & 1 == 0);
        self.need((slots == 0) | (fits & !ring.whole()));
        let at = self.step(larger(ready, after) + 1, Kind::Kept, ring, count, panel);
        let out = self.masked_in(at, Family::All, 0, slots);
        let (slot, rule) = (self.send(at, &form), crate::rule::KEPT_ROWS);
        self.plan.lines.push(Line::plain((ring, count), form, (Some(out[0]), None), slot, rule));
        out
    }

    /// An open place on the sum of some wires of bits or residues, of one ring and count, each in a slot of its own. It
    /// is never packed.
    pub fn open_parts(&mut self, parts: &[Wire], panel: Set, after: usize) -> Public {
        let (before, packs, mut used, mut ready) = (self.slot, self.packs, 0u32, after);
        if parts.is_empty() {
            self.refused = true;
            return self.shown(Ring::Bit, 0, 0, false);
        }
        let (ring, count) = (self.plan.nodes[parts[0].0].ring, self.count(parts[0]));
        let small = matches!(ring, Ring::Bit | Ring::Residue | Ring::Short);
        for i in 0..parts.len() {
            let node = &self.plan.nodes[parts[i].0];
            let fits = (node.ring == ring) & (node.count == count) & !node.sealed;
            let fresh = (used >> node.slot) & 1 == 0;
            (used, ready) = (used | 1 << node.slot, larger(ready, node.ready));
            self.need(fits & fresh & small & (self.follows | (used == 1)));
        }
        (self.slot, self.packs) = (self.plan.nodes[parts[0].0].slot, false);
        let (place, public) = self.opened(Form::linear(parts[0]), panel, ready, crate::rule::OPEN_ROWS);
        (self.slot, self.packs) = (before, packs);
        let line = self.plan.lines.len() - 1;
        self.plan.steps[place.0].parts = parts[1..].to_vec();
        self.plan.lines[line].parts = parts[1..].to_vec();
        public
    }

    /// A kept place on a dot.
    pub fn keep_dot(&mut self, dot: Dot, panel: Set, after: usize) -> Wire {
        let (ring, count, ready) = self.dotted(&dot, None);
        self.panel(panel, true);
        let at = self.step(larger(ready, after) + 1, Kind::Kept, ring, count, panel);
        let out = self.masked(at, Family::All, 0);
        self.dot_line(at, dot, None, crate::rule::KEPT_ROWS);
        out
    }

    /// An open place on a dot and a linear part.
    pub fn open_dot(&mut self, dot: Dot, linear: Option<Wire>, panel: Set, after: usize) -> Public {
        let (ring, count, ready) = self.dotted(&dot, linear);
        self.panel(panel, true);
        let round = larger(ready, after) + 1;
        let at = self.step(round, Kind::Open, ring, count, panel);
        let public = self.shown(ring, count, round, false);
        self.plan.steps[at].public = Some(public);
        self.dot_line(at, dot, linear, crate::rule::OPEN_ROWS);
        public
    }

    /// The ring, count and round of readiness of a dot with a linear part, after a test of its shape.
    fn dotted(&mut self, dot: &Dot, linear: Option<Wire>) -> (Ring, usize, usize) {
        let (left, right) = (dot.left.wire, dot.right.wire);
        let (ring, slot) = (self.plan.nodes[left.0].ring, self.plan.nodes[left.0].slot);
        let fits = dot.sized(ring);
        self.need(fits & ((ring == Ring::Bit) | (ring == Ring::Short)));
        if !fits {
            return (ring, 1, 0);
        }
        let count = dot.rows * dot.cols * dot.outer;
        let first = self.read(left, ring, slot, self.count(left).is_multiple_of(dot.outer));
        let second = self.read(right, ring, slot, self.count(right).is_multiple_of(dot.outer));
        let third = self.read_if(linear, ring, slot, count);
        self.need(dot.left.near() & dot.right.near());
        (ring, count, larger(larger(first, second), third))
    }

    /// The round after which a wire of a dot stands, after a test of its ring and slot. whole says that its count fits.
    fn read(&mut self, w: Wire, ring: Ring, slot: usize, whole: bool) -> usize {
        let node = &self.plan.nodes[w.0];
        let fits = (node.ring == ring) & (node.slot == slot) & !node.sealed & whole;
        self.need(fits);
        self.here(w);
        self.ready(w)
    }

    /// The same for a linear part of count lanes, or 0 if there is none.
    fn read_if(&mut self, linear: Option<Wire>, ring: Ring, slot: usize, count: usize) -> usize {
        if let Some(w) = linear { self.read(w, ring, slot, self.count(w) == count) } else { 0 }
    }

    /// Gives a place its dot, and adds its line.
    fn dot_line(&mut self, at: usize, dot: Dot, linear: Option<Wire>, rule: u64) {
        let form = Form { products: Vec::new(), linear, star: None };
        self.plan.steps[at].dot = Some(dot);
        let (slot, step) = (self.send(at, &form), &self.plan.steps[at]);
        let mut line = Line::plain((step.ring, step.count), form, step.less(), slot, rule);
        (line.dot, line.name) = (Some(dot), self.name.0);
        self.plan.lines.push(line);
    }

    /// A loose place of whole values in this round. Each sender hands in its points of the form, of degree 2f at most.
    /// The wire is the mask, which no form may read.
    pub fn loose(
        &mut self,
        ring: Ring,
        count: usize,
        target: usize,
        panel: Set,
        round: usize,
    ) -> (Place, Wire) {
        let targets = self.plan.parties.preparers | self.plan.parties.outsiders;
        self.need(
            ((ring == Ring::K) | (ring == Ring::F)) & (target < 32) & ((targets >> (target % 32)) & 1 == 1),
        );
        self.panel(panel, true);
        self.need(self.slot == 0);
        let at = self.step(round, Kind::Loose(target), ring, count, panel);
        let mask = self.drawn(Use::Mask, Family::All, ring, count);
        self.plan.nodes[mask.0].sealed = true;
        self.plan.steps[at].mask = Some(mask);
        (Place(at), mask)
    }

    /// A sum place modulo q in this round. Each sender hands in its term, with its weighted point of a wire if the
    /// program has one.
    pub fn sum(&mut self, senders: Set, count: usize, round: usize) -> (Place, Public) {
        let at = self.step(round, Kind::Sum, Ring::Residue, count, senders);
        let public = self.shown(Ring::Residue, count, round, false);
        self.plan.steps[at].public = Some(public);
        (Place(at), public)
    }

    /// A sum place whose terms are cut. It gives the reply, with values of cut.kept bits, and the bits for void groups,
    /// sender by sender.
    pub fn cut(&mut self, senders: Set, count: usize, cut: Cut, round: usize) -> (Place, Public, Public) {
        let fits =
            (cut.group > 0) & count.is_multiple_of(cut.group) & (0 < cut.kept) & (cut.kept <= cut.bits);
        self.need(fits & (cut.bits <= 13) & (cut.offset < 1 << 13));
        let at = self.step(round, Kind::Cut(cut), Ring::Residue, count, senders);
        let groups = count / larger(cut.group, 1) * senders.count_ones() as usize;
        let (public, voids) =
            (self.shown(Ring::Residue, count, round, false), self.shown(Ring::Bit, groups, round, false));
        self.plan.steps[at].public = Some(public);
        self.plan.steps[at].voids = Some(voids);
        (Place(at), public, voids)
    }

    /// An own claim: the form on bits that one party knows is zero.
    pub fn claim(&mut self, form: Form) {
        let ((ring, count, _), mut known) = (self.shape(&form), Set::MAX);
        for i in 0..form.products.len() {
            let (a, b) = form.products[i];
            known &= self.plan.nodes[a.0].known & self.plan.nodes[b.0].known;
        }
        if let Some(w) = form.linear {
            known &= self.plan.nodes[w.0].known;
        }
        self.need((ring == Ring::Bit) & (known != 0));
        let (slot, rule) = (Some(self.slot), crate::rule::CLAIMS);
        self.plan.lines.push(Line::plain((ring, count), form, (None, None), slot, rule));
    }

    /// A vector of ties, whose sides modulo q are the residues of the wire.
    pub fn tie(&mut self, side: Wire) -> Tie {
        self.need((self.plan.nodes[side.0].ring == Ring::Residue) & (self.plan.nodes[side.0].slot == 0));
        self.plan.ties.push(vec![side]);
        Tie(self.plan.ties.len() - 1)
    }

    /// A vector of ties modulo q or modulo p, whose sides are the residues of these wires in turn. They are of one ring,
    /// and may lie in any slots. Numbers in ties modulo p take Factors::Direct, with a factor under p and weights that
    /// total less than 2^10.
    pub fn tie_parts(&mut self, sides: &[Wire]) -> Tie {
        self.need(!sides.is_empty());
        for i in 0..sides.len() {
            let ring = self.plan.nodes[sides[i].0].ring;
            let small = (ring == Ring::Residue) | (ring == Ring::Short);
            self.need((ring == self.plan.nodes[sides[0].0].ring) & small);
        }
        self.plan.ties.push(sides.to_vec());
        Tie(self.plan.ties.len() - 1)
    }

    /// Room for factors that the caller gives once the weights of the ties stand. Beside these weights they read no
    /// reply after round ready, so that the weights come later.
    pub fn factors(&mut self, count: usize, ready: usize) -> Factors {
        self.plan.factors_ready = larger(self.plan.factors_ready, ready);
        self.plan.factors.push(count);
        Factors::Given(self.plan.factors.len() - 1)
    }

    /// A vector of numbers of a dealer, from bits that it knows and weights that total less than 2^23, or 2^10 in a tie
    /// modulo p.
    pub fn numbers(&mut self, owner: usize, bits: &[(Wire, u32)], factors: Factors) {
        let (count, modulus) = match factors {
            Factors::Direct(tie, a) => {
                self.need(a < MODULI[self.plan.modulus(tie.0)].value);
                (self.plan.tied(tie.0), self.plan.modulus(tie.0))
            }
            Factors::Given(slot) => (self.plan.factors[slot], 0),
        };
        let mut total = 0u64;
        for i in 0..bits.len() {
            self.bits(bits[i].0, count);
            self.need((self.plan.nodes[bits[i].0.0].known >> (owner % 32)) & 1 == 1);
            total += bits[i].1 as u64;
        }
        let short = total < 1 << MODULI[modulus].bits;
        self.need((owner < 32) & short & ((self.plan.parties.preparers >> (owner % 32)) & 1 == 1));
        self.plan.numbers.push(Numbers { owner, count, bits: bits.to_vec(), factors, modulus });
    }

    /// The places of the link: for each dealer in rising order nu and N, then the first coin, for each dealer its
    /// note and quotients, the second coin, and for each dealer its list.
    fn add_link(&mut self) {
        let (mut after, mut owners, slots) =
            (larger(1, self.plan.factors_ready), 0 as Set, self.plan.terms.slots);
        for i in 0..self.plan.ties.len() {
            for k in 0..self.plan.ties[i].len() {
                after = larger(after, self.ready(self.plan.ties[i][k]));
            }
        }
        for i in 0..self.plan.numbers.len() {
            owners |= 1 << (self.plan.numbers[i].owner % 32);
            for b in 0..self.plan.numbers[i].bits.len() {
                after = larger(after, self.ready(self.plan.numbers[i].bits[b].0));
            }
        }
        let (owners, narrow, rule) = (members(owners), self.plan.parties.narrow, crate::rule::COIN_ROWS);
        let (mut nu, mut gaps, mut dealers) = (Vec::new(), Vec::new(), Vec::new());
        for i in 0..2 * owners.len() {
            let (owner, m) = (owners[i / 2], MODULI[i % 2]);
            if self.plan.deals(1 << owner, i % 2) {
                let value = self.source(Family::Known(owner, 0), m.ring, m.sums);
                nu.push((owner, i % 2, value, self.input(owner, Ring::Bit, m.bits * m.sums, 1)));
            }
        }
        let coin = self.source(Family::All, Ring::K, 1);
        let first = self.opened(Form::linear(coin), narrow, after, rule).0;
        for i in 0..nu.len() {
            let ((owner, modulus, nu, nu_bits), m) = (nu[i], MODULI[nu[i].1]);
            let note = self.noted(owner, m.ring, m.sums, after + 2).0;
            let quotients = self.input(owner, Ring::Bit, m.quotient * m.sums, after + 2);
            gaps.push(Sums { modulus, nu, nu_bits, gaps: note, quotients });
        }
        let coin = self.source(Family::All, Ring::K, 1);
        let second = self.opened(Form::linear(coin), narrow, after + 2, rule).0;
        for i in 0..owners.len() {
            let (mut numbers, mut count, mut sums, mut leaves) = (Vec::new(), 0, Vec::new(), 0);
            for k in 0..gaps.len() {
                if nu[k].0 == owners[i] {
                    sums.push(gaps[k]);
                    leaves += 64 * self.count(gaps[k].nu_bits).div_ceil(64);
                    leaves += 64 * self.count(gaps[k].quotients).div_ceil(64);
                }
            }
            for l in 0..self.plan.numbers.len() {
                let n = &self.plan.numbers[l];
                if n.owner == owners[i] {
                    numbers.push(l);
                    count += n.count;
                    leaves += 64 * n.count.div_ceil(64) * n.bits.len();
                }
            }
            self.need(count <= MOST_NUMBERS);
            let (depth, ready) = (leaves.next_power_of_two().trailing_zeros() as usize, after + 4);
            self.listed(owners[i], Ring::K, depth * (depth + 1), ready);
            let list = Place(self.plan.steps.len() - 1);
            let (left, right) = (self.given(Ring::K, depth, ready, 0), self.given(Ring::K, depth, ready, 0));
            let (claims, last) = (self.given(Ring::K, depth, ready, 0), self.given(Ring::K, slots, ready, 0));
            let (ring, form, rule) = (Ring::K, Form::product(left, right, None), crate::rule::TREE_PRODUCTS);
            let wire = Some(claims);
            self.plan.lines.push(Line::plain((ring, depth), form, (wire, None), Some(0), rule));
            let (form, rule) = (Form::linear(last), crate::rule::TREE_LAST);
            self.plan.lines.push(Line::plain((ring, 1), form, (None, None), None, rule));
            let owner = owners[i];
            dealers.push(Dealer { owner, numbers, sums, depth, list, left, right, claims, last });
        }
        self.plan.link = Some(Link { after, coins: [first, second], dealers });
    }

    /// The lines and block counts of one check ring, whose small values go pack to a row. After the first level it takes
    /// the least counts that need no more than this many levels in all, or at levels 0 the greatest, up to 8.
    fn lines_of(&self, (small, ring): (Ring, Ring), pack: usize, levels: usize) -> Lines {
        let mut all = Vec::with_capacity(self.plan.lines.len());
        for i in 0..self.plan.lines.len() {
            all.push(i);
        }
        let (of_small, of_whole, groups, single) = self.sorted(&all, small, ring, pack);
        let counts = if self.plan.terms.slots > 1 {
            self.most_in_slots(&all, (small, ring), pack)
        } else {
            (groups, single)
        };
        let (blocks, split) = self.eights(ring, pack, counts, levels);
        (of_small, of_whole, blocks, split)
    }

    /// Those of these lines that lie in one check ring, with their groups of products and their whole products.
    fn sorted(
        &self,
        among: &[usize],
        small: Ring,
        ring: Ring,
        pack: usize,
    ) -> (Vec<usize>, Vec<usize>, usize, usize) {
        let (mut of_small, mut of_whole, mut groups, mut single) = (Vec::new(), Vec::new(), 0, 0);
        for k in 0..among.len() {
            let (i, line) = (among[k], &self.plan.lines[among[k]]);
            if alike(line.ring, small) {
                of_small.push(i);
                if small == Ring::Large {
                    single += line.count * line.form.products.len();
                } else {
                    groups += line.count.div_ceil(pack) * line.form.products.len();
                }
                single += line.joined();
                if let Some((_, s)) = line.form.star {
                    single += self.count(s);
                }
            } else if line.ring == ring {
                of_whole.push(i);
                single += line.count * line.form.products.len();
            }
        }
        (of_small, of_whole, groups, single)
    }

    /// The block counts of a batch, and whether the second level keeps groups whole.
    fn eights(
        &self,
        ring: Ring,
        pack: usize,
        (groups, single): (usize, usize),
        levels: usize,
    ) -> (Vec<usize>, bool) {
        let mut blocks = Vec::new();
        let split = self.plan.parties.folds & (ring == Ring::K) & (groups.div_ceil(8) >= SPLIT);
        if self.plan.parties.folds && groups + single > 0 {
            let first = if groups > 0 || single >= 8 { 8 } else { single + 1 };
            let (mut s, mut rest) = (groups.div_ceil(first), (single + 1).div_ceil(first));
            blocks.push(first);
            if split {
                (s, rest) = (s.div_ceil(8), rest.div_ceil(8));
                blocks.push(8);
            }
            let mut len = pack * s + rest;
            while len > 1 {
                let b = cut_in(len, levels.saturating_sub(blocks.len()));
                blocks.push(b);
                len = len.div_ceil(b);
            }
        }
        (blocks, split)
    }

    /// Whether the program is a run, or has residues modulo p, follow, zeros, a pick, dots, places or ties in two or more
    /// parts, ties above slot 0 or masks in further slots.
    fn later(&self) -> bool {
        let mut later = self.plan.run | self.follows;
        for i in 0..self.plan.nodes.len() {
            let node = &self.plan.nodes[i];
            later |= matches!(node.ring, Ring::Short | Ring::P26);
            later |= matches!(node.op, Op::Pick(..) | Op::Zero);
        }
        for i in 0..self.plan.steps.len() {
            let step = &self.plan.steps[i];
            later |= step.dot.is_some() | !step.parts.is_empty() | !step.also.is_empty();
        }
        for i in 0..self.plan.ties.len() {
            later |= self.plan.ties[i].len() > 1;
        }
        later | self.plan.linked(Ring::F).1
    }

    /// Refuses such a program with values modulo 2^n or P (but see widens under firm).
    fn unmixed(&mut self) {
        let (mut rings, later) = (false, self.later());
        for i in 0..self.plan.nodes.len() {
            let ring = self.plan.nodes[i].ring;
            rings |=
                matches!(ring, Ring::Z(_) | Ring::L(_) | Ring::P | Ring::Six | Ring::Large | Ring::Large6);
        }
        #[cfg(feature = "firm")]
        let rings = rings && !self.widens();
        self.need(!(rings && later));
    }

    /// Whether the program has a list of picks, or a form that only pack or open_parts keeps out of a bundle.
    fn unpacked(&self) -> bool {
        let mut out = false;
        for i in 0..self.plan.publics.len() {
            out |= self.plan.publics[i].given & (self.plan.publics[i].ring == Ring::Residue);
        }
        for i in 0..self.plan.steps.len() {
            let step = &self.plan.steps[i];
            let small = matches!(step.ring, Ring::Bit | Ring::Z(_))
                | ((step.ring == Ring::Residue) & (step.kind == Kind::Open));
            let all = step.senders == self.plan.parties.preparers;
            out |= step.form.is_some() & step.packed.is_none() & small & all;
        }
        out
    }

    /// Refuses both kinds of programs on slots with a loose place.
    fn fit_loose(&mut self) {
        let (mut loose, later) = (false, self.later() | self.unpacked());
        for i in 0..self.plan.steps.len() {
            loose |= matches!(self.plan.steps[i].kind, Kind::Loose(_));
        }
        self.need(!(loose & later & (self.plan.terms.slots > 1)));
    }

    fn place_regions(&mut self) {
        let mut ends = [0; 6];
        for i in 0..self.plan.regions.len() {
            if let Some(first) = self.plan.regions[i].copy {
                self.plan.regions[i].start = self.plan.regions[first].start;
            } else {
                let r = &mut self.plan.regions[i];
                r.start = ends[r.stream as usize];
                ends[r.stream as usize] += r.unit.blocks(r.len);
            }
        }
    }

    /// A program of sources alone, for draw::outside. Its sources read the stream release.
    pub fn outside(mut self) -> Result<Plan, Abort> {
        self.need(self.plan.steps.is_empty() && self.plan.lines.is_empty() && self.plan.ties.is_empty());
        self.need(self.plan.numbers.is_empty() & self.plan.factors.is_empty() & self.plan.publics.is_empty());
        self.need(!self.plan.run);
        self.unmixed();
        self.fit_covering();
        for i in 0..self.plan.nodes.len() {
            self.need(matches!(self.plan.nodes[i].op, Op::Drawn(..) | Op::Second(..)));
        }
        for i in 0..self.plan.regions.len() {
            self.plan.regions[i].stream = Use::Release;
        }
        self.place_regions();
        #[cfg(feature = "whitened")]
        self.fit_numbers();
        if self.refused { Err(Abort::Order) } else { Ok(self.plan) }
    }

    /// With whitening a stream reads under 2^31 numbers, spares among them: 2^23 blocks in a batch, and in a run 2^14
    /// blocks from each of the first 2^9 multiples of 2^32, four of them to a position.
    #[cfg(feature = "whitened")]
    fn fit_numbers(&mut self) {
        let (ranges, blocks) = if self.plan.run { (1 << 9, 1 << 14) } else { (1, 1 << 23) };
        for i in 0..self.plan.regions.len() {
            let r = self.plan.regions[i];
            let fits = r.start >> 32 < ranges && r.start % (1 << 32) + r.unit.blocks(r.len) <= blocks;
            self.need(fits || self.plan.terms.long != crate::keys::Long::Whitened);
        }
    }

    /// Whether each source under a place of keep_under is read modulo 2 once, and by no form but its opened square.
    fn masks_serve_once(&self) -> bool {
        let (nodes, steps, lines) = (&self.plan.nodes, &self.plan.steps, &self.plan.lines);
        let (mut lows, mut masks, mut good) = (vec![0; nodes.len()], vec![false; nodes.len()], true);
        for i in 0..nodes.len() {
            if let Op::Low(w) = nodes[i].op {
                lows[w.0] += 1;
            }
        }
        for i in 0..steps.len() {
            if let Some(mask) = steps[i].mask
                && let Op::Low(w) = nodes[mask.0].op
            {
                masks[w.0] = true;
                good &= lows[w.0] == 1;
            }
        }
        for i in 0..lines.len() {
            good &= (lines[i].public.is_some() & lines[i].form.squares()) | !lines[i].form.reads(&masks);
        }
        good
    }

    /// The places and wires of the check in one ring, where the longest check has most levels.
    fn add_check(&mut self, ring: Ring, (small, whole, blocks, split): Lines, most: usize) {
        let (p, weighed) = (self.plan.parties, self.plan.weighed);
        let targets = (p.preparers | p.outsiders).count_ones() as usize;
        let (mut levels, mut last) = (Vec::new(), None);
        for l in 0..blocks.len() {
            let at = self.step(weighed + 1 + l, Kind::Kept, ring, 2 * blocks[l] - 2, p.wide);
            self.masked(at, Family::All, 0);
            levels.push(Place(at));
        }
        let here = self.in_slot(&small, 0).len() + self.in_slot(&whole, 0).len();
        if !blocks.is_empty() & (here < small.len() + whole.len()) {
            let rounds = (weighed, weighed + most + 1);
            return self.spread(ring, (small, whole, blocks, split), levels, rounds, targets);
        }
        if !blocks.is_empty() {
            let mask = self.drawn(Use::Mask, Family::All, ring, 1);
            let at = self.step(weighed + most + 1, Kind::Open, ring, 1, p.narrow);
            self.plan.steps[at].public = Some(self.shown(ring, 1, weighed + most + 1, false));
            last = Some((mask, Place(at)));
        }
        let rows = if !blocks.is_empty() { 2 } else { (small.len() + whole.len() > 0) as usize };
        let (tied, spread) = self.plan.linked(ring);
        let tested = rows + tied as usize;
        if tested > 0 {
            let blinds = self.drawn(Use::Blind, Family::All, ring, tested * targets);
            let (first, mut further) = (self.plan.regions.len() - 1, Vec::new());
            let far = (rows == 1 && ring != Ring::Six && ring != Ring::Large6) || spread;
            for slot in 1..if far { self.plan.terms.slots } else { 1 } {
                further.push(self.apart(Use::Blind, ring, tested * targets, slot, Some(first)));
            }
            self.plan.folds.push(Folds {
                ring,
                small,
                whole,
                weighed,
                blocks,
                levels,
                split,
                last,
                tested,
                blinds,
                further,
                by_slot: Vec::new(),
                alone: false,
            });
        }
    }

    /// Refuses a place past round 65,534, so that Verdict too has a number of two bytes.
    fn fit_rounds(&mut self) {
        for i in 0..self.plan.steps.len() {
            self.need(self.plan.steps[i].round < 65535);
        }
    }

    /// Refuses a row modulo a higher power than that of the check ring.
    fn fit_ring(&mut self, named: usize) {
        for i in 0..self.plan.lines.len() {
            let bits = if let Ring::Z(n) = self.plan.lines[i].ring { n } else { 0 };
            self.need(bits <= named);
        }
    }

    /// Adds the link and the check, and fixes rounds and positions. Order if a rule was broken.
    pub fn finish(mut self) -> Result<Plan, Abort> {
        for m in 0..2 {
            self.need(self.plan.linked(MODULI[m].check).0 == self.plan.deals(Set::MAX, m));
        }
        self.need(!self.plan.run & self.masks_serve_once());
        self.unmixed();
        self.fit_loose();
        self.fit_slots();
        if self.refused {
            return Err(Abort::Order);
        }
        self.slot = 0;
        self.plan.own_wires = self.plan.nodes.len();
        if !self.plan.ties.is_empty() {
            self.add_link();
        }
        let mut weighed = 1;
        for i in 0..self.plan.steps.len() {
            if !matches!(self.plan.steps[i].kind, Kind::Loose(_)) {
                weighed = larger(weighed, self.plan.steps[i].round);
            }
        }
        for i in 0..self.plan.lines.len() {
            let form = self.plan.lines[i].form.clone();
            self.slot = self.plan.lines[i].slot.unwrap_or(0);
            if self.plan.lines[i].dot.is_none() {
                weighed = larger(weighed, self.shape(&form).2);
            }
        }
        self.slot = 0;
        self.fit_rounds();
        self.need(weighed < 65535);
        if self.refused {
            return Err(Abort::Order);
        }
        self.plan.weighed = weighed;
        #[cfg(feature = "firm")]
        if self.plan.firm.is_some() {
            return self.finish_firm(weighed);
        }
        let mut wide = 17;
        for i in 0..self.plan.lines.len() {
            if let Ring::Z(n) = self.plan.lines[i].ring
                && n > 17
            {
                wide = 41;
            }
        }
        if let Some(named) = self.wide {
            wide = named;
        }
        self.fit_ring(wide);
        if self.refused {
            return Err(Abort::Order);
        }
        let bits = self.lines_of((Ring::Bit, Ring::K), 256, 0);
        let residues = self.lines_of((Ring::Residue, Ring::F), 11, 0);
        let numbers = self.lines_of((Ring::Z(wide), Ring::L(wide)), 256, 0);
        let primes = self.lines_of((Ring::P, Ring::Six), 6, 0);
        let short = self.lines_of((Ring::Short, Ring::P26), 26, 0);
        let most = larger(larger(bits.2.len(), residues.2.len()), larger(numbers.2.len(), primes.2.len()));
        let large = self.lines_of((Ring::Large, Ring::Large6), 1, 0);
        let most = larger(most, larger(short.2.len(), large.2.len()));
        let numbers = self.lines_of((Ring::Z(wide), Ring::L(wide)), 256, most);
        let checked =
            size(&bits) + size(&residues) + size(&numbers) + size(&primes) + size(&short) + size(&large);
        self.need(checked == self.plan.lines.len());
        self.add_check(Ring::K, bits, most);
        self.add_check(Ring::F, residues, most);
        self.add_check(Ring::L(wide), numbers, most);
        self.add_check(Ring::Six, primes, most);
        self.add_check(Ring::P26, short, most);
        self.add_check(Ring::Large6, large, most);
        self.place_regions();
        self.plan.rounds = vec![Vec::new(); weighed];
        for i in 0..self.plan.steps.len() {
            let round = self.plan.steps[i].round;
            while self.plan.rounds.len() < round {
                self.plan.rounds.push(Vec::new());
            }
            self.plan.rounds[round - 1].push(i);
        }
        self.cut_rounds(weighed);
        self.fit_covering();
        #[cfg(feature = "whitened")]
        self.fit_numbers();
        self.need((self.plan.terms.slots == 1) | (self.plan.rounds.len() < 256));
        self.need(self.plan.rounds.len() < 65535);
        if self.refused || self.plan.folds.is_empty() { Err(Abort::Order) } else { Ok(self.plan) }
    }
}

impl Step {
    /// What its line takes off: the wire, or the reply if it gives none.
    fn less(&self) -> (Option<Wire>, Option<Public>) {
        if self.out.is_some() { (self.out, None) } else { (None, self.public) }
    }

    /// Bytes that one sender sends for this place alone.
    pub fn sent(&self) -> usize {
        if self.packed.is_some() { 0 } else { self.size() }
    }

    /// Bytes of its values, or of one sender's list and cells.
    pub fn size(&self) -> usize {
        match self.kind {
            Kind::Cut(cut) => wire::bytes(self.count / cut.group, 1) + wire::bytes(self.count, cut.bits),
            _ => self.ring.bytes(self.count),
        }
    }

    /// Bytes of the place in the reply to target v. A sender's own lists are left out.
    pub fn replied(&self, v: usize) -> usize {
        match self.kind {
            Kind::Input(p) | Kind::Note(p) => (p != v) as usize * self.sent(),
            Kind::Loose(target) => (target == v) as usize * self.sent(),
            Kind::Cut(cut) => {
                let others = (self.senders & !(1 << v)).count_ones() as usize;
                others * wire::bytes(self.count / cut.group, 1) + wire::bytes(self.count, cut.kept)
            }
            _ => (((self.unseen >> v) & 1) ^ 1) as usize * self.size(),
        }
    }
}

impl Plan {
    pub(crate) const JOIN: bool = true;
    pub(crate) const VERDICT: bool = false;

    /// The ties of a vector.
    pub(crate) fn tied(&self, tie: usize) -> usize {
        let mut sum = 0;
        for k in 0..self.ties[tie].len() {
            sum += self.count(self.ties[tie][k]);
        }
        sum
    }

    /// The number of the modulus of a vector of ties.
    pub(crate) fn modulus(&self, tie: usize) -> usize {
        (!self.ties[tie].is_empty() && self.nodes[self.ties[tie][0].0].ring == Ring::Short) as usize
    }

    /// Whether a check ring tests the gap of some ties, and whether a side of them lies above slot 0.
    pub(crate) fn linked(&self, check: Ring) -> (bool, bool) {
        let mut out = (false, false);
        for i in 0..self.ties.len() {
            if MODULI[self.modulus(i)].check == check {
                out.0 = true;
                for k in 0..self.ties[i].len() {
                    out.1 |= self.nodes[self.ties[i][k].0].slot > 0;
                }
            }
        }
        out
    }

    /// Whether one of these parties has numbers under a modulus.
    fn deals(&self, owners: Set, modulus: usize) -> bool {
        let mut out = false;
        for i in 0..self.numbers.len() {
            out |= (owners >> (self.numbers[i].owner % 32)) & 1 == 1 && self.numbers[i].modulus == modulus;
        }
        out
    }

    /// The check rings that have a tested wire.
    pub fn rings(&self) -> Vec<Ring> {
        let mut out = Vec::with_capacity(2);
        for i in 0..self.folds.len() {
            out.push(self.folds[i].ring);
        }
        out
    }

    /// The bits in which points of values modulo 2^n are held. Folds mix the points of all rows, so they need those of
    /// the check ring.
    pub fn held(&self, n: usize) -> usize {
        let mut out = n;
        #[cfg(feature = "firm")]
        {
            out = larger(out, self.folded_bits());
        }
        for i in 0..self.folds.len() {
            if let (Ring::L(wide), true) = (self.folds[i].ring, self.parties.folds) {
                out = larger(n, wide);
            }
        }
        out
    }

    /// Bytes of one element of each check ring.
    pub fn verdict_bytes(&self) -> usize {
        let mut sum = 0;
        for i in 0..self.folds.len() {
            sum += self.folds[i].ring.bytes(1);
        }
        sum
    }

    /// Bytes of the message of party j in round r, from 1 to rounds.
    pub fn sent(&self, r: usize, j: usize) -> usize {
        #[cfg(feature = "firm")]
        if self.firm.is_some() {
            return self.sent_firm(r, j);
        }
        let others = self.parties.preparers.count_ones() as usize - 1;
        let mut sum =
            ((self.parties.preparers >> j) & 1) as usize * (self.bundled(r) + others * self.tail(r));
        for i in 0..self.rounds[r - 1].len() {
            let step = &self.steps[self.rounds[r - 1][i]];
            sum += ((step.senders >> j) & 1) as usize * step.sent();
        }
        #[cfg(feature = "sealed")]
        let sum = sum + self.tags_sent(r, j);
        sum
    }

    /// The points of a bundle of round r. The lanes of the packed places of a slot follow each other. For bits the
    /// points are a multiple of 8, and lane i is coordinate i / points of point i mod points.
    pub(crate) fn bundle(&self, r: usize, ring: Ring) -> usize {
        let (mut lanes, mut most) = (vec![0; self.terms.slots], 0);
        for i in 0..self.rounds[r - 1].len() {
            let step = &self.steps[self.rounds[r - 1][i]];
            if let (Some(s), true) = (step.packed, step.ring == ring) {
                lanes[s] += step.count;
                most = larger(most, lanes[s]);
            }
        }
        if ring == Ring::Bit { 8 * most.div_ceil(8 * self.terms.small().m) } else { most }
    }

    /// Bytes of all bundles of round r, which open the message of each preparer.
    pub(crate) fn bundled(&self, r: usize) -> usize {
        let bits = self.terms.small().m * self.bundle(r, Ring::Bit) / 8;
        let residues = Ring::Residue.bytes(self.bundle(r, Ring::Residue));
        bits + residues + Ring::Short.bytes(self.bundle(r, Ring::Short)) + self.ring_bundled(r)
    }

    /// The bundles of values modulo 2^n in round r, by falling n: n and the points. Lanes lie as in bundle.
    pub fn ring_bundles(&self, r: usize) -> Vec<(usize, usize)> {
        let (mut lanes, mut out) = (vec![vec![0; self.terms.slots]; 42], Vec::new());
        for i in 0..self.rounds[r - 1].len() {
            let step = &self.steps[self.rounds[r - 1][i]];
            if let (Some(s), Ring::Z(n)) = (step.packed, step.ring) {
                lanes[n][s] += step.count;
            }
        }
        for i in 0..42 {
            let mut most = 0;
            for s in 0..self.terms.slots {
                most = larger(most, lanes[41 - i][s]);
            }
            if most > 0 {
                out.push((41 - i, most.div_ceil(self.terms.small().m)));
            }
        }
        out
    }

    /// Bytes of the bundles of values modulo 2^n, with m values to a point.
    pub(crate) fn ring_bundled(&self, r: usize) -> usize {
        let (m, rings) = (self.terms.small().m, self.ring_bundles(r));
        let mut sum = 0;
        for i in 0..rings.len() {
            sum += wire::bytes(m * rings[i].1, rings[i].0);
        }
        sum
    }

    /// The terms of the set-up.
    pub fn terms(&self) -> &Terms {
        &self.terms
    }

    /// Bytes of the reply to target v in round r.
    pub fn replied(&self, r: usize, v: usize) -> usize {
        let (mut sum, parts) = (self.tail(r), self.parts_in(r));
        #[cfg(feature = "firm")]
        if self.firm.is_some() {
            sum = self.tails(r).1 + self.appended(r);
        }
        for i in 0..parts.len() {
            sum += 64 * ((parts[i] >> v) & 1) as usize;
        }
        for i in 0..self.rounds[r - 1].len() {
            sum += self.steps[self.rounds[r - 1][i]].replied(v);
        }
        #[cfg(feature = "sealed")]
        let sum = sum + self.sum_replied(r, v);
        sum
    }

    /// The rounds between Join and Verdict, or all rounds of a run so far.
    pub fn rounds(&self) -> usize {
        self.rounds.len()
    }

    /// The parties.
    pub fn parties(&self) -> Parties {
        self.parties
    }

    /// The targets, rising.
    pub fn targets(&self) -> Vec<usize> {
        members(self.parties.preparers | self.parties.outsiders)
    }

    /// The round after whose reply a wire stands.
    pub fn ready(&self, w: Wire) -> usize {
        self.nodes[w.0].ready
    }

    /// The round after whose reply a public vector stands.
    pub fn ready_public(&self, p: Public) -> usize {
        self.publics[p.0].ready
    }

    /// The values of a wire.
    pub fn count(&self, w: Wire) -> usize {
        self.nodes[w.0].count
    }

    /// The round of a place.
    pub fn round(&self, p: Place) -> usize {
        self.steps[p.0].round
    }

    /// The round after whose reply the weights of the ties stand, so that the caller gives its factors.
    pub fn weights_ready(&self) -> Option<usize> {
        match &self.link {
            Some(link) => Some(link.after + 1),
            None => None,
        }
    }

    /// The rows of bits, and the rows of all other rings.
    pub fn rows(&self) -> (usize, usize) {
        let mut out = (0, 0);
        for i in 0..self.lines.len() {
            if self.lines[i].ring == Ring::Bit {
                out.0 += self.lines[i].count;
            } else {
                out.1 += self.lines[i].count;
            }
        }
        out
    }
}
