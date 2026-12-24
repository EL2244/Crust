//! A signer that can break one rule while all hashes of its signature stay consistent.

use mqom::challenge::Challenge;
use mqom::equations::{self, Vectors, interleave};
use mqom::field::embed_all;
use mqom::line::{self, Line};
use mqom::{KEY_BYTES, Params, Public, PublicKey, SecretKey, hash, tree};
use tf_core::Gf128;

/// A value in one repetition to which the signer adds an error before it is hashed.
#[derive(Clone, Copy, PartialEq)]
pub enum Part {
    /// The first half of the commitment of this leaf.
    Leaf(usize),
    Correction,
    /// `alpha_0` or `alpha_1`.
    Answer(usize),
    /// The entry of the table at this depth, counted from 0. It is not hashed.
    Level(usize),
}

#[derive(Clone)]
pub struct Signer {
    pub key: PublicKey,
    pub x: [u8; KEY_BYTES],
    pub roots: Vec<Gf128>,
    pub salt: Gf128,
    /// A repetition, one value in it, and the element added to that value.
    pub error: Option<(usize, Part, Gf128)>,
    /// If set, the signer takes a counter with exactly this many zero bits, which should be `w - 1` or more.
    pub zero_bits: Option<u32>,
    /// A repetition, and the leaf in it that the signer grinds to hide.
    pub hide: Option<(usize, usize)>,
    /// Where the search for a counter starts.
    pub first_counter: u32,
}

impl Signer {
    pub fn honest(key: &SecretKey, roots: Vec<Gf128>, salt: Gf128) -> Self {
        let (x, key) = (*key.solution(), *key.public_key());
        Self { key, x, roots, salt, error: None, zero_bits: None, hide: None, first_counter: 0 }
    }

    fn error(&self, e: usize, part: Part) -> Gf128 {
        self.error.filter(|error| (error.0, error.1) == (e, part)).map_or(Gf128::ZERO, |error| error.2)
    }

    pub fn sign(&self, message: &[u8]) -> Vec<u8> {
        let (params, field, salt) = (&self.key.params, self.key.params.field, self.salt);
        let [delta, second_half] = [0, 1].map(|half| Gf128::from_bytes(self.x.as_chunks().0[half]));
        let (mut table, mut leaves, mut lines, mut corrections) = (vec![], vec![], vec![], vec![]);
        for e in 0..params.tau {
            let (seeds, sums) = tree::expand(params, salt, e, self.roots[e], delta);
            table.extend((0..params.depth).map(|level| sums[level] ^ self.error(e, Part::Level(level))));
            for (i, [first, second]) in tree::commit(salt, e, &seeds).into_iter().enumerate() {
                leaves.extend(
                    [first ^ self.error(e, Part::Leaf(i)), second].map(Gf128::to_bytes).as_flattened(),
                );
            }
            let line = Line::new(params, &line::fold(params, &tree::streams(salt, e, &seeds)));
            corrections.push(line.key_sum[1] ^ second_half ^ self.error(e, Part::Correction));
            lines.push(line);
        }
        table.push(delta);
        let commitments = hash::commitments(params, salt, &leaves, &corrections);

        let x = embed_all(&self.x);
        let vectors = Vectors::new(field, &interleave(&lines.iter().map(|line| line.x0).collect::<Vec<_>>()));
        let mut z = vec![[vec![], vec![]]; params.tau];
        for equation in &equations::expand(params, &self.key.seed) {
            let (left, right) = (vectors.times(equation), vectors.times_transpose(equation));
            for (e, linear) in vectors.dot_b(equation).into_iter().enumerate() {
                let [left, right] = [&left, &right]
                    .map(|all| all.iter().skip(e).step_by(params.tau).copied().collect::<Vec<_>>());
                z[e][0].push(field.dot(&left, &lines[e].x0));
                z[e][1].push(field.dot(&left, &x) ^ field.dot(&right, &x) ^ linear);
            }
        }
        let answer = |e: usize, i: usize| {
            let matrix = hash::batching_matrix(params, &commitments[e]);
            lines[e].u[i] ^ line::batch(params, &matrix, &z[e][i]) ^ self.error(e, Part::Answer(i))
        };
        let answers: Vec<_> = (0..2 * params.tau).map(|k| answer(k / 2, k % 2)).collect();
        let (answers, hidden) = answers.split_last_chunk().unwrap();
        let public = Public::new(&self.key, salt, &leaves, corrections, &commitments, answers);

        let id = public.states().signature_id(hidden, &hash::message(message));
        let with = |zero_bits: u32| Params { grinding: zero_bits + 1, ..*params };
        let least = with(self.zero_bits.unwrap_or(params.grinding - 1));
        let more = self.zero_bits.map(|bits| with(bits + 1));
        let wanted = |nonce| {
            let challenge = Challenge::derive(&least, id, nonce)?;
            (more.as_ref().is_none_or(|more| Challenge::derive(more, id, nonce).is_none())
                && self.hide.is_none_or(|(e, i)| challenge.hidden[e] == i))
            .then_some(challenge)
        };
        let challenge = (self.first_counter..=u32::MAX).find_map(wanted).unwrap();
        public.encode(hidden, &challenge, &tree::select(params, &challenge.hidden, &table))
    }
}
