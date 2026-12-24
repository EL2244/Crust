//! The registered form's prover: it writes the steps of a proof in the order that the verifier reads them.
//! It follows moraine-flat.md, section 8, with steps 1 to 3 of section 5, and
//! moraine-flat-registered.md, section 3, steps 4 to 13.
use crate::Error;
use crate::Pool;
use crate::Signature;
use crate::SlotOracle;
use crate::bitmap;
use crate::boolean::Slot;
use crate::writer;
use flat_verify::Refused;
use flat_verify::mldsa::KEY_BYTES;
use flat_verify::mldsa::Shake256;
use flat_verify::object;
use flat_verify::pins;
use flat_verify::pins::RegisteredPin;
use flat_verify::registered::Entry;
use flat_verify::registered::Header;
use flat_verify::registered::KeyTable;
use flat_verify::registered::Statement;
use flat_verify::registered::derive::Listed;
use flat_verify::registered::statement::public_words;
use rayon::prelude::*;

pub mod link;
pub mod opening;
pub mod powers;
pub mod rounds;

/// The signatures to aggregate, with the list of keys, its key table, the message and the set indices.
#[derive(Clone, Copy)]
pub struct Votes<'a> {
    /// The keys, in index order.
    pub keys: &'a [[u8; KEY_BYTES]],
    /// The key table (tree 0) that `Derive` built on these keys.
    pub key_table: &'a KeyTable,
    /// The set indices, rising.
    pub indices: &'a [usize],
    /// The formatted message M', one for all indices.
    pub message: &'a [u8],
    /// One signature for each set index, in the same order.
    pub signatures: &'a [&'a Signature],
}

/// The points at which a caller's hook may change the values that an honest prover made.
#[doc(hidden)]
pub enum Stage<'a> {
    /// The slot oracle (C1), before the digest is computed.
    Built(&'a mut SlotOracle),
    /// C1 with its error digits, and the bytes of `ct`.
    Digested(&'a mut SlotOracle, &'a mut [u8]),
    /// C1 after its commitment, as the later steps read it.
    Committed(&'a mut SlotOracle),
    /// The values of step 4, before they are written.
    Valued(&'a mut rounds::Values),
    /// C2's entries, with the records in their last words, before their commitment.
    Folded(&'a mut [Entry]),
    /// C2's entries after their commitment.
    FoldsCommitted(&'a mut [Entry]),
}

/// The data that a prover makes once and uses for every proof.
pub struct Prover {
    /// The slot circuit of the registered form.
    pub slot: Slot,
}

impl Default for Prover {
    fn default() -> Self {
        Self { slot: Slot::registered() }
    }
}

/// The refusals on keys, indices and addresses, against what `Derive` kept of the list.
fn admit(
    keys: &[[u8; KEY_BYTES]],
    held: &[Listed],
    header: &Header,
    indices: &[usize],
) -> Result<(), Refused> {
    let fits = keys.len() == held.len()
        && indices.is_sorted_by(|a, b| a < b)
        && indices.last().is_some_and(|i| *i < keys.len());
    // The key at each set index must have the tr that the key table holds for that index.
    let other = |i: &usize| Shake256::new(&[&keys[*i]]).bytes() != held[*i].tr;
    if !fits || indices.par_iter().any(other) {
        return Err(Refused::Unsupported);
    }
    header.require_apart(indices)?;
    if indices.iter().any(|i| held[*i].absent) { Err(Refused::Address) } else { Ok(()) }
}

impl Prover {
    /// Returns the bytes of an object that the verifier accepts under the key table's own identifier.
    ///
    /// The caller compares that identifier with the trusted one. The salt's first word counts the attempts, since
    /// a proof can fail on a rare draw. The object does
    /// not hide the signatures, so a vote counts as released once an aggregator holds it. The proof's buffers go back
    /// to a shared pool without a wipe.
    pub fn aggregate(&self, votes: Votes) -> Result<Vec<u8>, Error> {
        let header = votes.key_table.header();
        let (id, bytes) = (header.id(), header.bytes());
        let pin = pins::registered(votes.keys.len(), votes.indices.len()).ok_or(Refused::Unsupported)?;
        let checked = |i: u64| {
            let object = self.attempt(&pin, votes, votes, i, &|_| ())?;
            let verdict = flat_verify::registered::verify(&id, &bytes, votes.message, &object, &Pool);
            verdict.map(|_| object).map_err(Error::Attempts)
        };
        crate::attempts(checked)
    }

    /// Makes one attempt with salt word `counter` and does not check it, as the forms on held keys do.
    ///
    /// `claimed` gives the statement's message and the proof's key table. `tamper` sees each `Stage` in turn.
    #[doc(hidden)]
    pub fn attempt(
        &self,
        pin: &RegisteredPin,
        votes: Votes,
        claimed: Votes,
        counter: u64,
        tamper: &dyn Fn(Stage),
    ) -> Result<Vec<u8>, Error> {
        let Votes { keys, key_table, indices, message, signatures } = votes;
        let base = &pin.base;
        let public = public_words(message).ok_or(Refused::Unsupported)?;
        if indices.len() != signatures.len() || base.slots(indices.len()) > 1 << base.n {
            return Err(Refused::Unsupported.into());
        }
        admit(keys, key_table.indices(), key_table.header(), indices)?;
        let bytes: Vec<_> = indices.iter().map(|i| &keys[*i]).collect();
        let slot = self.slot.with_public(&public);
        let mut c1 =
            slot.witness_registered(base.n, &bytes, message, signatures).map_err(Error::Signature)?;
        tamper(Stage::Built(&mut c1));
        // The key table is now the claimed one. The claimed message, if it fits, enters only the statement.
        let key_table = claimed.key_table;
        let public = public_words(claimed.message).unwrap_or(public);
        let columns = key_table.columns();
        let mut digested = rounds::digest(base, columns, indices, &mut c1);
        tamper(Stage::Digested(&mut c1, &mut digested.ct));
        let bitmap = bitmap(keys.len(), indices);
        let st = Statement::new(pin, key_table.header(), &bitmap, indices, public, &digested.ct)?;
        let mut tr = writer::keyed(base, &st.words());
        tr.write_words(&[counter, 0, 0, 0]);
        let committed = crate::opening::commit(&mut tr, base, st.slots(), &c1);
        tamper(Stage::Committed(&mut c1));
        let tail = slot.tail(&c1);
        let sample = slot.sample(&mut tr, &c1, &tail);
        let mut values = rounds::values(&mut tr, &st, columns, &c1, &digested);
        tamper(Stage::Valued(&mut values));
        values.write(&mut tr);
        let tree = flat_verify::registered::link::Tree::new(pin, st.slots());
        // The plane block's true rows read no draw after step 4, so they are summed beside step 5.
        let (block, (places, mut entries)) = rayon::join(
            || link::Block::new(tree, c1.block(), &values.ends),
            || rounds::places(&mut tr, columns, &values),
        );
        rounds::put_records(&block.rows, &mut entries);
        tamper(Stage::Folded(&mut entries));
        let (folded, second_sample) = opening::commit(&mut tr, pin, &entries);
        tamper(Stage::FoldsCommitted(&mut entries));
        let open = |positions: &[u32]| key_table.open(positions, &Pool);
        let (ring, digest, weights) = rounds::folds(&mut tr, &st, open, &values, places, &entries);
        let [bits, on_entries, on_records] =
            link::prove(&mut tr, base.grind_roots, block, &entries, &ring, &digest, &weights);
        let claim = slot.prove_registered(&mut tr, &c1, &tail, indices.len(), &bits, sample);
        let second = flat_verify::registered::opening::claims(&second_sample, &on_entries, &on_records);
        opening::prove(&mut tr, pin, &committed, &claim, &folded, &second);
        Ok(object::join(&bitmap, &[], &digested.ct, &tr.proof))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// No known key has a short matrix, so the test marks an index as absent itself.
    #[test]
    fn refusals_come_in_order() {
        let keys = [0, 1, 2].map(|i| [i; KEY_BYTES]);
        let bytes = |words: &[u64]| object::join(&[], &[], &[], words);
        let header = |labels: &[u64]| {
            let first = 3 | (labels.len() as u64) << 32;
            let words = [&[first][..], &[0; 8 + flat_verify::transcript::DIGEST], labels].concat();
            Header::parse(&bytes(&flat_verify::oracle::flat_id(&words)), &bytes(&words)).unwrap()
        };
        // In the second header, indices 0 and 1 have one label.
        let (apart, shared) = (header(&[]), header(&[2 << 12]));
        let under = |list: &[[u8; KEY_BYTES]], header: &Header, absent: usize, indices: &[usize]| {
            let listed = |i: usize| Listed { tr: Shake256::new(&[&keys[i]]).bytes(), absent: i == absent };
            admit(list, &[0, 1, 2].map(listed), header, indices)
        };
        let verdict = |absent: usize, indices: &[usize]| under(&keys, &apart, absent, indices);
        assert_eq!([verdict(1, &[0, 2]), verdict(3, &[0, 1, 2])], [Ok(()); 2]);
        for absent in 0..3 {
            assert_eq!([verdict(absent, &[0, 1, 2]), verdict(absent, &[absent])], [Err(Refused::Address); 2])
        }
        assert_eq!([[0, 1], [1, 2]].map(|x| under(&keys, &shared, 3, &x)), [Err(Refused::Address), Ok(())]);
        for indices in [&[1, 0][..], &[1, 1], &[], &[3]] {
            assert_eq!(verdict(1, indices), Err(Refused::Unsupported))
        }
        // Another list is refused first, also at an absent index or a shared label.
        let [a, b, c] = keys;
        for list in [&[a, b][..], &[a, b, c, a], &[a, a, c], &[b, b, c]] {
            let verdicts = [(&apart, 3), (&apart, 1), (&shared, 3)].map(|(h, x)| under(list, h, x, &[0, 1]));
            assert_eq!(verdicts, [Err(Refused::Unsupported); 3])
        }
    }
}
