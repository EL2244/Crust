//! The steps of Section 4. A circuit is a choice of steps from one table, laid on a shared bank of hash calls.

mod frame;
mod funds;
mod history;
mod index;
mod pay;
mod read;
mod shortcuts;
mod trees;

use crate::gadgets::*;
use crate::mux::{self, Mask, Mux};
use crate::names::*;
pub use funds::{Walk, LINKS};
pub use pay::{Slot, Use, SLOTS};
pub use read::{Epoch, Read};
pub use trees::four;

/// What a step asks of an input.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Input {
    No,
    Is(u64),
    /// A Routed, or one side of a Halves (Choose is fused in).
    Routed,
    /// The same, or a Flat.
    RoutedOrFlat,
    Any,
}
use Input::*;

/// Every step and fused step, with its inputs.
pub const STEPS: &[(S, [Input; 3])] = &[
    ("HeapStart", [No, No, No]),
    ("HeapAdd", [Is(HEAP), No, No]),
    ("HeapRoute", [Is(HEAP), No, No]),
    ("StampRoute", [No, No, No]),
    ("EmptyRoute", [No, No, No]),
    ("RoutedJoin", [Routed, Routed, No]),
    ("Choose", [Routed, No, No]),
    ("Halve", [RoutedOrFlat, No, No]),
    ("JoinHalve", [RoutedOrFlat, RoutedOrFlat, No]),
    ("StampsHalve", [No, No, No]),
    ("Flatten", [RoutedOrFlat, No, No]),
    ("JoinFlatten", [RoutedOrFlat, RoutedOrFlat, No]),
    ("StampsFlatten", [No, No, No]),
    ("Store", [RoutedOrFlat, No, No]),
    ("JoinStore", [RoutedOrFlat, RoutedOrFlat, No]),
    ("BankPair", [Is(BANK), Is(BANK), No]),
    ("PairJoin", [Is(TREE), Is(TREE), No]),
    ("TreeJoin", [Is(PAIR), Is(PAIR), No]),
    ("Raise", [Is(TREE), No, No]),
    ("TreeDown", [Is(TREE), No, No]),
    ("TreeOpen", [Is(TREE), No, No]),
    ("RangeStartTree", [Is(TREE), No, No]),
    ("RangeStartSeg", [Is(SEG), No, No]),
    ("RangeStartStretch", [Is(STRETCH), No, No]),
    ("RangeJoin", [Is(RANGE), Is(RANGE), No]),
    ("RangeEmpty", [No, No, No]),
    ("RangeSub", [Is(RANGE), No, No]),
    ("RangeOpenTree", [Is(RANGE), No, No]),
    ("RangeOpenSeg", [Is(RANGE), No, No]),
    ("RangeOpenStretch", [Is(RANGE), No, No]),
    ("ClearOpen", [Is(BANK), No, No]),
    ("ClearExtend", [Is(SEG), Is(BANK), No]),
    ("ClearJoin", [Is(SEG), Is(SEG), No]),
    ("NoteStart", [No, No, No]),
    ("Bind", [Is(SEG), Is(SECRET), No]),
    ("LiveOpen", [Is(SECRET), No, No]),
    ("OldLiveOpen", [Is(CLEAR), Is(BANK), No]),
    ("LiveExtend", [Is(LIVE), Is(CLEAR), No]),
    ("LiveCross", [Is(LIVE), Is(CLEAR), No]),
    ("StretchStart", [No, No, No]),
    ("StretchJoin", [Is(STRETCH), Is(STRETCH), No]),
    ("LiveShift", [Is(LIVE), Is(STRETCH), No]),
    ("ActExtend", [Is(ACTS), Is(STRETCH), No]),
    ("BunExtend", [Is(BUN), Is(STRETCH), No]),
    ("StampExtend", [Is(STAMP), Is(STRETCH), No]),
    ("SpendAttach", [Is(LIVE), Is(SECRET), No]),
    ("SpendRoot", [Is(SPH), No, No]),
    ("OutputAttach", [No, No, No]),
    ("OutputRoot", [Is(OUH), No, No]),
    ("ActSum", [Is(ACTS), Is(ACTS), No]),
    ("FeeJoin", [Is(ACTS), No, No]),
    ("FeeStart", [No, No, No]),
    ("AuthWalk", [No, Is(AUTHS), No]),
    ("AuthJoin", [Is(BUN), Is(AUTHS), No]),
    ("Close", [Is(BUN), No, No]),
    ("Gather", [Is(STAMP), Is(STAMP), No]),
    ("Gather1", [Is(STAMP), No, No]),
    ("IdStamp", [Is(STAMP), No, No]),
    ("IdBun", [Is(BUN), No, No]),
    ("IdAct", [Is(ACTS), No, No]),
    ("IdAuths", [Is(AUTHS), No, No]),
    ("IdRange", [Is(RANGE), No, No]),
    ("WalkJoin", [Is(BUN), Is(AUTHS), No]),
    ("WalkJoinClose", [Is(BUN), Is(AUTHS), No]),
    ("JoinClose", [Is(BUN), Is(AUTHS), No]),
    ("LiftGather", [Is(STAMP), Is(STAMP), Is(STRETCH)]),
    ("StackAct", [Is(ACTS), Is(ACTS), No]),
    ("StackStamp", [Is(STAMP), Is(STAMP), No]),
    ("TickLive", [Is(LIVE), No, No]),
    ("TickAct", [Is(ACTS), No, No]),
    ("TickBun", [Is(BUN), No, No]),
    ("TickStamp", [Is(STAMP), No, No]),
    ("Pay", [No, No, No]),
    ("PayL", [Is(LIVE), No, No]),
    ("PayLL", [Is(LIVE), Is(LIVE), No]),
    ("PayA", [Is(ACTS), No, No]),
    ("PayAL", [Is(ACTS), Is(LIVE), No]),
    ("PayS", [No, No, Is(STRETCH)]),
    ("PayLS", [Is(LIVE), No, Is(STRETCH)]),
    ("PayLLS", [Is(LIVE), Is(LIVE), Is(STRETCH)]),
    ("PayAS", [Is(ACTS), No, Is(STRETCH)]),
    ("PayALS", [Is(ACTS), Is(LIVE), Is(STRETCH)]),
    ("Bag1", [Any, No, No]),
    ("Bag2", [Any, Any, No]),
    ("BindStart", [Is(SECRET), No, No]),
    ("BindMove", [Is(BINDCUR), No, No]),
    ("BindEnd", [Is(SEG), Is(BINDCUR), No]),
    ("JoinStart", [No, No, No]),
    ("JoinMove", [Is(JOINCUR), No, No]),
    ("JoinEnd", [Is(SEG), Is(SEG), Is(JOINCUR)]),
    ("ReadOpen", [Is(RANGE), No, No]),
    ("ReadExtend", [Is(RANGE), Is(SEG), No]),
    ("SyncOpen", [Is(RANGE), No, No]),
    ("SyncExtend", [Is(RANGE), Is(LIVE), No]),
];

/// The steps that test a multiset equation.
const SUMS: S = "Halve JoinHalve StampsHalve Flatten JoinFlatten StampsFlatten Store JoinStore ActSum FeeJoin AuthWalk AuthJoin \
    WalkJoin WalkJoinClose JoinClose Gather Gather1 LiftGather";

/// The witness of a recursive step. Each step reads the fields that it needs.
#[derive(Clone, Default)]
pub struct Step {
    pub name: S,
    /// Headers of the inputs, and of the first child if inputs are taken from it as a Bag.
    pub inputs: [Hd; 3],
    pub bag: Option<Hd>,
    pub anchor: Dg,
    pub epoch: u64,
    /// A list's name, a routing word, or a word to show absent.
    pub word: Dg,
    pub r0: Dg,
    /// The sides that Choose takes, or RangeSub's side.
    pub sides: [bool; 2],
    /// How many stamps a step on stamps takes.
    pub stamps: usize,
    /// The lists on the two sides of an equation, and the bank of Store.
    pub left: [List; 2],
    pub right: [List; 2],
    pub cells: Cells,
    /// A header that a step opens.
    pub header: Hd,
    pub words: Vec<Dg>,
    pub moves: usize,
    pub up: Up,
    pub levels: Vec<([Dg; 4], usize)>,
    pub member: Mem,
    pub cell: Cell,
    pub note: Note,
    pub output: Output,
    pub fee: Fee,
    pub walk: Walk,
    pub slots: [Slot; SLOTS],
    /// Whether a payment ends with the fee.
    pub with_fee: bool,
    pub read: Read,
    /// For each word of a new Bag, where it comes from.
    pub picks: [usize; 5],
}

/// A circuit's steps and sizes.
#[derive(Clone)]
pub struct Program {
    /// Tells the circuits apart in the challenges.
    pub id: u64,
    pub steps: Vec<S>,
    pub kids: usize,
    pub adders: bool,
    /// Whether inputs can be taken from a Bag in the first slot.
    pub bags: bool,
    pub left: Room,
    pub right: Room,
    /// Epochs that ClearJoin, Bind and the moves of cursors cover.
    pub moves: usize,
    /// Epochs, levels of the Range and TreeDowns of a read.
    pub reads: [usize; 3],
}

/// The lists of an equation: names on the left and right, and the name of the empty list of their kind.
struct Sums {
    left: Opened,
    right: Opened,
    empty: Vec<Kv>,
}

/// The state of one pass over a program.
struct Lay<'a, 'b> {
    m: &'a mut Mux<'b>,
    p: &'a Program,
    w: &'a Step,
    input: [Head; 3],
    roots: [Dv; 3],
    bag: Head,
    /// First place after the headers, after the lists, and after all steps with lists.
    start: usize,
    after_lists: usize,
    end_of_sums: usize,
    sums: Option<Sums>,
    /// Bits that pick instances, for the challenges.
    modes: Vec<Kv>,
    added: Vec<(Mask, Vec<Kv>)>,
    outputs: Vec<(Mask, u64, Head)>,
}

const NONE: &[Kv] = &[];

impl Program {
    /// The steps among these names that the circuit has.
    fn mask(&self, names: &str) -> Mask {
        let has = |n: &str| {
            assert!(STEPS.iter().any(|s| s.0 == n), "no step {n}");
            self.steps.iter().position(|s| *s == n).map_or(0, |k| 1 << k)
        };
        names.split_whitespace().fold(0, |m, n| m | has(n))
    }
    /// The steps whose input i meets the test.
    fn asking(&self, i: usize, test: impl Fn(Input) -> bool) -> Mask {
        let input = |n: S| STEPS.iter().find(|s| s.0 == n).unwrap().1[i];
        self.steps.iter().enumerate().filter(|(_, n)| test(input(n))).fold(0, |m, (k, _)| m | 1 << k)
    }
    fn number(&self, w: &Step) -> usize {
        self.steps.iter().position(|s| *s == w.name).unwrap_or(0)
    }
    /// The relation: roots of the children in, root out. Also the calls that each step uses.
    pub fn lay(&self, c: &mut Cx, kids: &[Dv], w: &Step) -> (Dv, Vec<usize>) {
        self.lay_under(c, prime_rows::registry::proof_key(), kids, w)
    }
    /// The same, with the wires of the proof key given.
    pub fn lay_under(&self, c: &mut Cx, key: Dv, kids: &[Dv], w: &Step) -> (Dv, Vec<usize>) {
        let mut inputs = kids.to_vec();
        inputs.resize(self.kids, Dv::default());
        inputs.push(key);
        mux::run(c, self.steps.len(), self.number(w), &inputs, &|m, k| self.pass(m, k, w).1)
    }
    /// The header that the step outputs.
    pub fn output(&self, w: &Step) -> Hd {
        let out = std::cell::Cell::new([0; 24]);
        let zeros = vec![Dv::default(); self.kids + 1];
        mux::plan(self.steps.len(), self.number(w), &zeros, &|m, k| {
            let (header, root) = self.pass(m, k, w);
            out.set(header);
            root
        });
        out.get()
    }

    fn pass(&self, m: &mut Mux, kids: &[Dv], w: &Step) -> (Hd, Dv) {
        m.adders = self.adders;
        let mut lay = Lay::open(m, self, w, &kids[..self.kids]);
        lay.open_sums();
        lay.index();
        lay.trees();
        lay.history();
        lay.funds();
        lay.shortcuts();
        lay.pay();
        lay.read();
        lay.test_sums(kids);
        lay.close()
    }
}
