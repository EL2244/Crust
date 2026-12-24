//! Cuts a stream of sorted words into overlapping runs, and finds the gaps that a wallet asks for.

use crate::arena::Arena;
use crate::sort::{Numeric, Order};
use crate::Word;

/// The leaves around a word that was asked for: those under one node of a fixed height.
pub struct Group {
    /// The number of the group, counted from the left.
    pub number: usize,
    /// The words under the group's leaves, with the word after them.
    pub words: Vec<Word>,
    /// The place in `words` of the last word that is not above the one asked for.
    pub gap: usize,
}

/// The stream starts with 0. A full run has `run + 1` words, and the last is also the first of the
/// next run. It splits in the same way into groups of `group + 1` words.
pub struct Runs {
    run: usize,
    group: usize,
    stage: Arena<Word>,
    len: usize,
    groups_done: usize,
    asked: Vec<(Word, usize)>,
    found: Vec<Option<Group>>,
}

impl Runs {
    pub fn new(run: usize, group: usize, asked: &[Word]) -> Runs {
        let mut sorted: Vec<(Word, usize)> = asked.iter().copied().zip(0..).collect();
        sorted.sort_by(|a, b| Numeric::compare(&b.0, &a.0));
        Runs {
            run,
            group,
            stage: Arena::new(run + 8),
            len: 1,
            groups_done: 0,
            asked: sorted,
            found: asked.iter().map(|_| None).collect(),
        }
    }

    /// Takes the next words, and calls `full` on each run that they complete. The slice that
    /// `full` gets has a few more words of no meaning, so that it can be read in wide loads.
    pub fn absorb(&mut self, mut words: &[Word], mut full: impl FnMut(&[Word])) {
        while !words.is_empty() {
            let take = words.len().min(self.run + 1 - self.len);
            self.stage[self.len..self.len + take].copy_from_slice(&words[..take]);
            self.len += take;
            words = &words[take..];
            if self.len == self.run + 1 {
                full(&self.stage);
                self.look(false);
                self.groups_done += self.run / self.group;
                self.stage[0] = self.stage[self.run];
                self.len = 1;
            }
        }
    }

    /// Ends the stream with `pad(k)` all-ones words, where k words are left over. Gives the last
    /// run, which is short, and the group of each word that was asked for.
    pub fn finish(mut self, pad: impl Fn(usize) -> usize) -> (Vec<Word>, Vec<Group>) {
        let end = self.len + pad(self.len);
        self.stage[self.len..end].fill([u64::MAX; 4]);
        self.len = end;
        self.look(true);
        (self.stage[..end].to_vec(), self.found.into_iter().map(Option::unwrap).collect())
    }

    fn look(&mut self, last_run: bool) {
        let words = &self.stage[..self.len];
        while let Some(&(x, index)) = self.asked.last() {
            if !last_run && Numeric::compare(&x, &words[self.len - 1]).is_ge() {
                return;
            }
            let below = words[..self.len - 1].partition_point(|w| Numeric::compare(w, &x).is_le()) - 1;
            let start = below / self.group * self.group;
            self.found[index] = Some(Group {
                number: self.groups_done + below / self.group,
                words: words[start..self.len.min(start + self.group + 1)].to_vec(),
                gap: below - start,
            });
            self.asked.pop();
        }
    }
}
