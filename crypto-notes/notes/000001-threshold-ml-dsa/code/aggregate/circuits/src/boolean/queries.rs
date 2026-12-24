//! Query positions for the query rounds of the opening, as in specs/aggregate-inner-proof.md, section 9.
//! A set of queries splits into families by the set bits of its count.
//! Drawn index words then give each query its position.
/// A set of queries on one committed table, with positions below `2^depth`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuerySpec {
    /// The number of queries in the set.
    pub count: usize,
    /// The number of bits in a position, that is, log2 of the table's row count.
    pub depth: usize,
}
impl QuerySpec {
    /// Returns, for each query in order, its count `f` of fixed top bits and their value.
    /// Families follow the set bits `c` of `count`, largest first, with `f` the lesser of `c` and `depth`.
    /// Member `j` of a family takes its low `f` bits, reversed, as its top bits.
    pub fn strata(&self) -> Vec<(usize, usize)> {
        (0..usize::BITS as usize)
            .rev()
            .filter(|c| (self.count >> c) & 1 == 1)
            .flat_map(|c| {
                let f = c.min(self.depth);
                (0..1usize << c).map(move |j| (f, crate::outer::opening::rev(j & ((1 << f) - 1), f)))
            })
            .collect()
    }
}
/// Returns the number of index words that a query round draws for these sets, from their total query count.
pub fn index_words(specs: &[QuerySpec]) -> usize {
    crate::outer::params::index_width(specs.iter().map(|s| s.count).sum())
}
/// Returns the query positions of each set from the round's index words.
/// Queries are numbered across the sets in order, and query `q` reads field `q / w` of word `q % w`.
/// Each field is `FIELD` bits wide. The query keeps its low `depth - f` bits and puts the family bits on top.
pub fn query_positions(specs: &[QuerySpec], words: &[u64]) -> Vec<Vec<usize>> {
    let w = index_words(specs);
    assert_eq!(words.len(), w);
    let mut q = 0;
    specs
        .iter()
        .map(|s| {
            s.strata()
                .into_iter()
                .map(|(f, top)| {
                    // The free low bits must fit in one field of an index word.
                    let n = s.depth - f;
                    assert!(n <= crate::outer::params::FIELD, "an index field holds at most 21 bits");
                    let x =
                        (words[q % w] >> (crate::outer::params::FIELD * (q / w))) as usize & ((1 << n) - 1);
                    q += 1;
                    x | top << n
                })
                .collect()
        })
        .collect()
}
