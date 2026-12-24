//! The parameters of a proof: its format, its layout and the levels of its opening.
use super::layout::Layout;

/// How a proof is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofFormat {
    /// The inner format, which circuits verify (moraine-tree.md, section 2).
    Inner,
    /// The outer proof (aggregate-proof-system.md, section 7).
    Outer(Frame),
    /// The outer proof near category 3, with its system byte (two-layer-variants.md, section 2).
    Level3(u8),
}
/// What an outer proof pins beside its levels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    /// The system byte.
    pub class: u8,
    /// The grinding value of step 6.
    pub gm: usize,
}
/// The most levels of an outer proof.
pub const OUTER_LEVELS: usize = 4;
/// Points at which both halves are sampled before a fold.
pub const OUTER_SAMPLES: usize = 5;
/// Words of an element of the outer proof's field.
pub const OUTER_ED: usize = 2;
/// The bits that each round of an outer proof reaches.
pub const OUTER_TARGET: usize = 142;
/// Words of a digest of an outer proof.
pub const OUTER_DIGEST_WORDS: usize = super::sha_lanes::frame::OUTER_DIGEST;
/// The most folds of a level.
pub const OUTER_FOLDS: usize = 8;
/// The most queries of a level.
pub const OUTER_QUERIES: usize = 256;
/// The most columns of level 0.
pub const OUTER_COLS: usize = 64;
/// The greatest depth of level 0.
pub const OUTER_DEPTH_0: usize = 26;
/// The greatest depth of a later level.
pub const OUTER_DEPTH: usize = 27;
/// The bits that each round reaches near category 3.
pub const LEVEL3_TARGET: usize = 206;
/// The bits that each round of the inner format must reach.
pub const INNER_TARGET: usize = 218;
/// Words of a digest near category 3.
pub const LEVEL3_DIGEST_WORDS: usize = super::sha_lanes::frame::LEVEL3_DIGEST;
/// The most queries of a level near category 3.
pub const LEVEL3_QUERIES: usize = 256;
/// The most columns of level 0 near category 3.
pub const LEVEL3_COLS: usize = 64;
/// The greatest depth of level 0 near category 3.
pub const LEVEL3_DEPTH_0: usize = 26;
/// The greatest depth of a later level near category 3: an index takes 32 bits.
pub const LEVEL3_DEPTH: usize = 32;

/// One level of an opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Level {
    /// Variables folded: the level has `2^k` columns.
    pub k: usize,
    /// The code has rate `2^-rate`.
    pub rate: usize,
    /// Families of queries: family `f` makes `2^f` queries, one for each value of their top `f` bits. Under
    /// the outer hash each query is a family 0.
    pub fam: Vec<usize>,
    /// The grinding value before the queries.
    pub grind: usize,
    /// The height of the cap above the largest family; zero under the outer hash.
    pub ecap: usize,
}
impl Level {
    /// The number of queries.
    pub fn queries(&self) -> usize {
        self.fam.iter().map(|f| 1 << f).sum()
    }
}
/// Levels of the inner format from text: `k rate queries grind ecap`, with commas between levels. The
/// families are the set bits of `queries`.
pub fn levels(s: &str) -> Vec<Level> {
    s.split(',')
        .map(|l| {
            let v: Vec<usize> = l.split_whitespace().map(|x| x.parse().expect("a number")).collect();
            Level {
                k: v[0],
                rate: v[1],
                fam: (0..16).rev().filter(|b| v[2] >> b & 1 == 1).collect(),
                grind: v[3],
                ecap: v.get(4).copied().unwrap_or(0),
            }
        })
        .collect()
}
/// Bits of an index in the inner format.
pub const FIELD: usize = 21;
/// Indices in one drawn word.
pub const FIELDS: usize = 3;
/// Drawn words for `t` queries in the inner format.
pub fn index_width(t: usize) -> usize {
    t.div_ceil(FIELDS)
}
/// The most index words of a level, so that its draws stay within 32 buffers.
pub const INDEX_WORDS_MAX: usize = 128;
/// The largest list parameter that the analysis of level 0 tries.
pub const M0_MAX: u64 = 64;

/// The parameters of a proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    /// The layout of the witness.
    pub lay: Layout,
    /// The levels of the opening.
    pub levels: Vec<Level>,
    /// The format.
    pub format: ProofFormat,
}
impl Params {
    /// Whether the proof runs under the outer hash, and so ends a chain of proofs.
    pub fn last(&self) -> bool {
        self.format != ProofFormat::Inner
    }
    /// The system byte and digest width of an outer proof.
    pub fn outer_class(&self) -> Option<super::sha_lanes::Class> {
        match self.format {
            ProofFormat::Outer(f) => {
                Some(super::sha_lanes::Class { number: f.class, digest_words: OUTER_DIGEST_WORDS as u8 })
            }
            _ => None,
        }
    }
    /// The system byte near category 3.
    pub fn level3_class(&self) -> Option<u8> {
        match self.format {
            ProofFormat::Level3(class) => Some(class),
            _ => None,
        }
    }
    /// The system byte and digest width of either format under the outer hash.
    pub fn keyed_class(&self) -> Option<super::sha_lanes::Class> {
        self.outer_class().or(self
            .level3_class()
            .map(|number| super::sha_lanes::Class { number, digest_words: LEVEL3_DIGEST_WORDS as u8 }))
    }
    /// What an outer proof pins beside its levels.
    pub fn frame(&self) -> Option<Frame> {
        match self.format {
            ProofFormat::Outer(f) => Some(f),
            _ => None,
        }
    }
    /// Words of an element of the opening's field.
    pub fn element_words(&self) -> usize {
        if self.outer_class().is_some() { OUTER_ED } else { crate::outer::field::ED }
    }
    /// The bits that each round must reach.
    pub fn target(&self) -> usize {
        if self.outer_class().is_some() {
            OUTER_TARGET
        } else if self.level3_class().is_some() {
            LEVEL3_TARGET
        } else {
            INNER_TARGET
        }
    }
    /// Words of a digest of the proof's trees.
    pub fn digest_words(&self) -> usize {
        if self.outer_class().is_some() {
            OUTER_DIGEST_WORDS
        } else if self.level3_class().is_some() {
            LEVEL3_DIGEST_WORDS
        } else {
            crate::outer::keccak::HW
        }
    }
    /// The cap of level `i` has `2^capb` digests.
    pub fn capb(&self, i: usize) -> usize {
        if self.last() { 0 } else { self.levels[i].fam[0].saturating_add(self.levels[i].ecap) }
    }
    /// `n_i`: variables left after level `i`.
    pub fn n_after(&self, i: usize) -> usize {
        self.lay.mu - self.levels[..=i].iter().map(|l| l.k).sum::<usize>()
    }
    /// `depth_i`: the tree of level `i` has `2^depth` rows.
    pub fn depth(&self, i: usize) -> usize {
        self.n_after(i) + self.levels[i].rate
    }
    /// Words of a row of level `i`.
    pub fn leaf_words(&self, i: usize) -> usize {
        if i == 0 { self.cols() } else { self.element_words() << self.levels[i].k }
    }
    /// Whether the rows of level `i` are checked against the last table, and so come without their first
    /// element.
    pub fn direct(&self, i: usize) -> bool {
        self.last() && i > 0 && i + 1 == self.levels.len()
    }
    /// Words sent for an opened row of level `i`.
    pub fn sent_words(&self, i: usize) -> usize {
        self.leaf_words(i) - if self.direct(i) { self.element_words() } else { 0 }
    }
    /// Words that level `i` draws for its queries.
    pub fn index_words(&self, i: usize) -> usize {
        let t = self.levels[i].queries();
        if self.keyed_class().is_some() { t.div_ceil(2) } else { index_width(t) }
    }
    /// Committed columns of level 0.
    pub fn cols(&self) -> usize {
        let n = self.lay.mu - self.levels[0].k;
        assert!(self.lay.cut.is_multiple_of(1 << n), "the cut keeps whole columns");
        self.lay.top() >> n
    }
    /// Variables of the last table, which is sent whole.
    pub fn final_vars(&self) -> usize {
        self.n_after(self.levels.len() - 1)
    }
    /// The words that enter a system's key (aggregate-proof-system.md, section 6). The system byte is in the
    /// label.
    pub fn words(&self) -> Vec<u64> {
        let mut w: Vec<u64> = self.lay.words().to_vec();
        w.push(match self.format {
            ProofFormat::Inner => 0,
            ProofFormat::Level3(_) => 3,
            ProofFormat::Outer(_) => 5,
        });
        w.extend(self.frame().map(|f| f.gm as u64));
        w.push(self.levels.len() as u64);
        for l in &self.levels {
            if self.keyed_class().is_some() {
                w.extend([l.k, l.rate, l.grind, l.queries()].map(|x| x as u64));
                continue;
            }
            w.extend([l.k, l.rate, l.grind, l.ecap, l.fam.len()].map(|x| x as u64));
            w.extend(l.fam.iter().map(|&f| f as u64));
        }
        w
    }
    /// Whether no rule refuses the parameters.
    pub fn valid(&self) -> bool {
        self.refusal().is_none()
    }
    /// The first rule that the parameters break. No rule sees parameters that an earlier one refuses.
    pub fn refusal(&self) -> Option<&'static str> {
        macro_rules! rule {
            ($name:expr, $ok:expr) => {
                if !($ok) {
                    return Some($name);
                }
            };
        }
        rule!("levels", !self.levels.is_empty());
        rule!("layout", self.lay.valid());
        let outer = self.outer_class().is_some();
        let level3 = self.level3_class().is_some();
        rule!("outer levels", !outer || (2..=OUTER_LEVELS).contains(&self.levels.len()));
        rule!("level3 levels", !level3 || (2..64).contains(&self.levels.len()));
        if let Some(f) = self.frame() {
            let mut values = [&f.gm].into_iter().chain(self.levels.iter().map(|l| &l.grind));
            rule!("outer grind", values.all(|g| (1..=56).contains(&(g & 63)) && g >> 6 < 8));
        }
        let mut n = self.lay.mu;
        for (i, l) in self.levels.iter().enumerate() {
            rule!("k", l.k >= 1 && l.k.saturating_add(3) <= n);
            n = n.saturating_sub(l.k);
            let depth = n.saturating_add(l.rate);
            rule!("grind", l.grind & 63 <= 56);
            rule!("eighths", l.grind >> 6 < if self.last() { 8 } else { 1 });
            rule!("rate", l.rate >= 1);
            if outer {
                let most = if i == 0 { OUTER_DEPTH_0 } else { OUTER_DEPTH };
                rule!("outer form", l.ecap == 0 && l.fam.iter().all(|&f| f == 0));
                rule!("outer folds", l.k <= OUTER_FOLDS);
                rule!("outer queries", (1..=OUTER_QUERIES).contains(&l.fam.len()));
                rule!("outer depth", depth <= most);
                continue;
            }
            if level3 {
                let most = if i == 0 { LEVEL3_DEPTH_0 } else { LEVEL3_DEPTH };
                rule!("level3 form", l.ecap == 0 && l.fam.iter().all(|&f| f == 0));
                rule!("level3 queries", (1..=LEVEL3_QUERIES).contains(&l.fam.len()));
                rule!("level3 depth", depth <= most);
                continue;
            }
            rule!("families", !l.fam.is_empty() && l.fam.windows(2).all(|f| f[0] > f[1]));
            rule!("family count", l.fam.len() <= 3 * INDEX_WORDS_MAX);
            rule!("field", l.fam.iter().all(|&f| f < depth && depth - f <= FIELD));
            rule!("depth", depth <= 36);
            rule!("cap", l.fam.is_empty() || self.capb(i) <= depth);
            rule!("index words", index_width(l.queries()) <= INDEX_WORDS_MAX);
        }
        let n0 = self.lay.mu.saturating_sub(self.levels[0].k);
        rule!("cut", n0 < 64 && self.lay.cut.is_multiple_of(1 << n0));
        rule!("columns", self.lay.top() >> n0 >= 1 && self.lay.top() >> n0 <= 1 << 16);
        rule!("outer columns", !outer || self.lay.top() >> n0 <= OUTER_COLS);
        rule!("level3 columns", !level3 || self.lay.top() >> n0 <= LEVEL3_COLS);
        None
    }
    /// Panics unless the parameters are valid.
    pub fn check(&self) {
        assert!(self.valid(), "commitment parameters {self:?}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_pinned_set_passes_and_each_change_is_named() {
        let lay = Layout { mu: 20, lu: 6, nb: 157, na: 1, mi: 14, sl: 8, cut: 262144 };
        let level = |k, rate, grind, t| Level { k, rate, grind, fam: vec![0; t], ecap: 0 };
        let format = ProofFormat::Outer(Frame { class: 24, gm: 401 });
        let p = Params { lay, levels: vec![level(6, 11, 411, 21), level(5, 15, 86, 16)], format };
        assert_eq!((p.refusal(), p.cols(), p.depth(1), p.sent_words(1)), (None, 48, 24, 62));
        let with = |f: fn(&mut Params)| {
            let mut q = p.clone();
            f(&mut q);
            q.refusal()
        };
        assert_eq!(with(|q| q.levels[0].rate = 13), Some("outer depth"));
        assert_eq!(with(|q| q.levels[1].grind = 64), Some("outer grind"));
        assert_eq!(with(|q| q.levels.truncate(1)), Some("outer levels"));
        assert_eq!(with(|q| q.levels[0].k = 1), Some("outer depth"));
    }
    #[test]
    fn a_cap_above_the_tree_is_refused() {
        let lay = Layout { mu: 14, lu: 4, nb: 2, na: 1, mi: 3, sl: 6, cut: 1 << 12 };
        // The largest family is 3 and the depth is 10.
        let with = |ecap: usize| {
            let levels = levels(&format!("6 2 12 10 {ecap}"));
            Params { lay, levels, format: ProofFormat::Inner }.refusal()
        };
        assert_eq!([0, 7].map(with), [None; 2]);
        let top = usize::MAX;
        assert_eq!([8, 64, top - 63, top - 3, top - 2, top].map(with), [Some("cap"); 6])
    }
}
