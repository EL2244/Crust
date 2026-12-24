//! Commits C1 (tree 1) and C2 (tree 2), opens them, and computes the round errors of the opening.
//! The opening follows moraine-flat.md, section 6, and moraine-flat-registered.md, section 3, step 13.
use crate::SlotOracle;
use crate::writer::Writer;
use crate::writer::level;
use crate::writer::to_engine;
use aggregate_hash::frame;
use engine::boolean::commit::ProverOracle;
use engine::boolean::commit::Salted;
use engine::boolean::commit::commit_banded;
use engine::boolean::opening;
use engine::boolean::opening::errors::Code;
use engine::boolean::opening::errors::code_at;
use engine::boolean::opening::errors::fold_numerator;
use engine::boolean::transcript::Challenger;
use engine::outer::hash::NO_SALT;
use flat_verify::claims::BitWeights;
use flat_verify::claims::Claim;
use flat_verify::e::E;
use flat_verify::opening::columns;
use flat_verify::opening::index_words;
use flat_verify::opening::positions_of_sets;
use flat_verify::pins::Folds;
#[cfg(not(feature = "gf192"))]
use flat_verify::pins::LIST_PARAMETER;
use flat_verify::pins::Layout;
use flat_verify::pins::Pin;
#[cfg(feature = "gf192")]
use flat_verify::pins::lists;
use flat_verify::transcript::DIGEST;
use rayon::prelude::*;

/// A committed C1 or C2: the words of its listed columns, one column after the other, and its tree.
pub struct Committed {
    /// The words of the listed columns, each column's rows in turn.
    pub words: Vec<u64>,
    /// The tree over the encoded rows.
    pub oracle: ProverOracle,
    layout: Layout,
    group: opening::Group,
}
impl Committed {
    /// Commits the words and writes the root to the proof.
    pub(crate) fn new(tr: &mut Writer, layout: Layout, group: opening::Group, words: Vec<u64>) -> Self {
        let slices: Vec<&[u64]> = words.chunks(1 << group.log_msg).collect();
        let oracle = commit_banded(&slices, Salted(group.shape(0), NO_SALT, tr.sponge().tree_start()));
        tr.write_words(&oracle.root[..DIGEST]);
        Self { words, oracle, layout, group }
    }
    /// Splits each claim into its row point and column point and puts it in the engine's form.
    fn claims(&self, claims: &[Claim]) -> Vec<opening::Claim> {
        let list = |v: &[E]| v.iter().map(|x| to_engine(*x)).collect::<Vec<_>>();
        let each = |c: &Claim| {
            let split = c.split(&self.layout);
            let (row, column) = split.expect("a claim has its class's shape");
            opening::Claim {
                w_col: opening::Weights::Eq(list(&column)),
                w_bit: match &c.bits {
                    BitWeights::Eq(p) => opening::Weights::Eq(list(p)),
                    BitWeights::Word => opening::Weights::Table(list(&c.bits.table())),
                },
                p_row: list(&row),
                value: to_engine(c.value),
            }
        };
        claims.iter().map(each).collect()
    }
    /// The group and its data, with the given claims, as the engine's opening takes them.
    fn data<'a>(&'a self, claims: &'a [opening::Claim]) -> (&'a opening::Group, opening::GroupData<'a>) {
        let data = opening::GroupData {
            oracles: vec![&self.oracle],
            cols: vec![self.words.chunks(1 << self.group.log_msg).collect()],
            claims,
            tables: vec![None; claims.len()],
        };
        (&self.group, data)
    }
}
/// The engine's group for a tree. `code` holds log2 of the inverse rate and the count of queries.
pub(crate) fn group(pin: &Pin, tree: u8, layout: &Layout, slots: usize, code: [usize; 2]) -> opening::Group {
    opening::Group {
        kappa: layout.log_columns(),
        log_msg: layout.log_rows(),
        log_inv_rate: code[0],
        queries: code[1],
        level: frame::tree_level(level(pin), tree),
        oracles: vec![columns(layout, slots)],
    }
}
/// Commits the first `slots` slots of C1 as tree 1 and writes the root. The slots past them must be zero.
pub fn commit(tr: &mut Writer, pin: &Pin, slots: usize, c1: &SlotOracle) -> Committed {
    let (n, low, high) = (pin.n, pin.opening.row_slot_bits, pin.opening.column_word_bits);
    let log_words = pin.form.log_words();
    assert!((c1.words.n, c1.words.log_words) == (n, log_words) && slots >= 1 && slots <= 1 << n);
    let code = [pin.opening.log_inv_rate, pin.opening.queries];
    let g = group(pin, frame::C1, &pin.layout(), slots, code);
    let mut words = vec![0; g.oracles[0].len() << g.log_msg];
    let each = words.par_chunks_mut(1 << g.log_msg).zip(&g.oracles[0]);
    each.for_each(|(column, number)| {
        // Column i1 + 2^kw j1 holds word i0 + 2^(lj - kw) i1 of slots j1 2^lo to j1 2^lo + 2^lo - 1,
        // in row j0 + 2^lo i0. The slot oracle lists each word for all 2^n slots in turn.
        let (block, slot) = (number & ((1 << high) - 1), number >> high << low);
        let from = &c1.words.data[block << (log_words - high + n)..];
        for (to, word) in column.chunks_mut(1 << low).zip(from.chunks(1 << n)) {
            to.copy_from_slice(&word[slot..slot + (1 << low)])
        }
    });
    Committed::new(tr, pin.layout(), g, words)
}
/// Proves the claims on C1, in the order in which the verifier's opening takes them.
#[cfg(not(feature = "gf192"))]
pub fn prove(tr: &mut Writer, pin: &Pin, c1: &Committed, claims: &[Claim]) {
    open(tr, pin, (c1, claims), None)
}
/// Proves the claims on C1, and those on C2 if the class has it, as in moraine-flat.md, section 6.
pub(crate) fn open(
    tr: &mut Writer,
    pin: &Pin,
    (c1, on_c1): (&Committed, &[Claim]),
    c2: Option<(&Committed, &[Claim])>,
) {
    let on_c1 = c1.claims(on_c1);
    let c2 = c2.map(|(c2, claims)| (c2, c2.claims(claims)));
    let (c1, c2) = (c1.data(&on_c1), c2.as_ref().map(|x| x.0.data(&x.1)));
    let levels: Vec<opening::Level> = pin
        .opening
        .levels
        .iter()
        .map(|v| opening::Level { fold: v.fold, log_inv_rate: v.log_inv_rate, queries: v.queries })
        .collect();
    // The query positions come from ceil(t / 2) drawn words, split across the sets as the verifier splits them.
    let draw = |tr: &mut Writer, sets: &[(usize, usize)]| {
        let words: Vec<u64> =
            (0..index_words(sets.iter().map(|s| s.0).sum())).map(|_| tr.sponge().squeeze()).collect();
        let wide = |at: Vec<u32>| at.into_iter().map(|x| x as usize).collect();
        let at = positions_of_sets(&words, sets);
        at.into_iter().map(wide).collect()
    };
    opening::open_joined(c1, c2, &levels, &pin.opening.grinding, draw, tr)
}

/// The round errors of the opening, in bits, and log2 of C1's list.
pub struct Errors {
    /// Each line's name and its bits.
    pub lines: Vec<(String, f64)>,
    /// log2 of C1's list, which the lines of other rounds over E take as their charge.
    pub log_list: f64,
}
/// The bits of an element of E.
const FIELD_BITS: f64 = E::BITS as f64;
/// The charge of a point outside the code, for a list of the given size and a point of the given degree.
pub(crate) fn outside_charge(list: f64, degree: f64) -> f64 {
    list * list / 2.0 * degree
}
/// A level's code at the least list parameter, from 3 to 1,024, that makes its weakest line strongest.
/// `degree` is the degree of its outside point.
fn analysed(shape: (usize, usize), queries: usize, grinding: u32, degree: f64) -> Code {
    let weakest = |c: &Code| {
        let over_e = FIELD_BITS - fold_numerator(c).max(outside_charge(c.list, degree).log2());
        over_e.min(grinding as f64 - queries as f64 * c.alpha.log2())
    };
    let codes = (3..=1024).map(|m| code_at(shape.0, shape.1, m));
    let best = codes.reduce(|a, c| if weakest(&c) > weakest(&a) { c } else { a });
    best.expect("the range of list parameters is not empty")
}
/// The opening's round errors for a class with C1 alone.
#[cfg(not(feature = "gf192"))]
pub fn errors(pin: &Pin) -> Errors {
    errors_with(pin, None).0
}
/// The list parameters at which the errors read C1's code and C2's in a class of 2^n slots. The registered form
/// at category 1 fixes them by class in `pins::lists`. The other builds read C1 at `LIST_PARAMETER` and C2 at 64.
#[cfg(not(feature = "gf192"))]
const fn lists(_: usize) -> (u64, u64) {
    (LIST_PARAMETER, 64)
}
/// The opening's round errors, with C2's lines if `folds` is given, and log2 of C2's list (0 without C2).
pub(crate) fn errors_with(pin: &Pin, folds: Option<Folds>) -> (Errors, f64) {
    let s = &pin.opening;
    let switch = 2f64.powi(32) + 2f64.powi(31);
    let (mut size, mut queries) = (pin.log_rows(), s.queries);
    let parameters = lists(pin.n);
    let c1 = code_at(size, s.log_inv_rate, parameters.0);
    let over_e = |name: &str, numerator: f64| (name.to_string(), FIELD_BITS - numerator.log2());
    let mut lines = vec![
        over_e("batching and alignment", 2.0 * c1.list),
        over_e("ring switch", switch * c1.list),
        over_e("a column round", fold_numerator(&c1).exp2()),
    ];
    let (mut passes, mut short_list) = (c1.alpha.powi(queries as i32), 1.0);
    if let Some(short) = folds {
        let c2 = code_at(short.log_rows, short.log_inv_rate, parameters.1);
        let (fold_1, fold_2) = (fold_numerator(&c1).exp2(), fold_numerator(&c2).exp2());
        // C2's three claims take the powers 1, u and u^2 of its batching challenge u, so u's charge is twice C2's list.
        lines.extend([
            over_e("C1's last column round, with C2's batching", fold_1 + 2.0 * c2.list),
            over_e("C2's alignment", 2.0 * c2.list),
            over_e("C2's ring switch", switch * c2.list),
            over_e("C2's last column round, with the join", fold_2 + c1.list * c2.list),
        ]);
        // A false pair has one commitment outside its list, and that commitment's queries alone must catch it.
        passes = passes.max(c2.alpha.powi(short.queries as i32));
        (size, queries, short_list) = (size + 1, queries + short.queries, c2.list)
    }
    for (l, bits) in s.grinding.iter().enumerate() {
        let degree = 2f64.powi(size as i32);
        let next = s.levels.get(l).map(|v| {
            let shape = (size - v.fold, v.log_inv_rate);
            (v, analysed(shape, v.queries, s.grinding[l + 1], degree))
        });
        // The grinding at a boundary gates the queries and the batching challenge gq together.
        let batching = next.map_or(1.0, |x| x.1.list) * (queries + 1) as f64;
        let miss = passes + batching / FIELD_BITS.exp2();
        lines.push((format!("boundary {l}: queries"), *bits as f64 - miss.log2()));
        let Some((v, c)) = next else {
            lines.push(over_e("a last round", 2.0));
            break;
        };
        lines.push(over_e(&format!("level {l}: outside point"), outside_charge(c.list, degree)));
        lines.push(over_e(&format!("level {l}: a fold round"), fold_numerator(&c).exp2()));
        (size, queries) = (size - v.fold, v.queries);
        passes = c.alpha.powi(queries as i32)
    }
    let log_list = c1.list.log2();
    (Errors { lines, log_list }, short_list.log2())
}

#[cfg(test)]
mod tests;
