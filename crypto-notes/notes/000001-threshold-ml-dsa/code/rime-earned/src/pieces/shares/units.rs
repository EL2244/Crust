//! The stored secrets of a party, for the tests of what is left in memory.
use super::*;

impl Shares {
    pub(crate) fn reseal(&mut self, g: &Group) {
        self.seal = self.held(g, &self.kept.0);
        self.short = self.brief(g);
    }
    /// A fault in all pair keys, the last or the next of them, the party or the short digest.
    pub(crate) fn spoil(&mut self, which: usize) -> bool {
        let (last, next) = (self.pairs.0.len() - 1, 32 * usize::from(self.i));
        match which {
            0 => self.pairs.0.fill(0),
            1 => self.pairs.0[last] ^= 1,
            2 => self.pairs.0[next] ^= 1,
            3 => self.i += 1,
            4 => self.short.0[31] ^= 1,
            _ => return false,
        }
        true
    }
    /// A seed, a group key, a pair key and, on a row with a check, a piece.
    pub(crate) fn stored(&self) -> Vec<(&'static str, Vec<u8>)> {
        let (seeds, pairs) = (&self.seeds.0, &self.pairs.0);
        let mut out = vec![("seed", seeds[..32].to_vec()), ("group key", seeds[seeds.len() - 32..].to_vec())];
        out.push(("last pair key", pairs[pairs.len() - 32..].to_vec()));
        out.extend(
            self.kept.0.first().map(|x| ("piece", x[..16].iter().flat_map(|v| v.to_ne_bytes()).collect())),
        );
        out
    }
}
