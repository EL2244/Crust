//! The three parties as a ring, and the messages that go round it.

use crate::{NEXT, PREV};
use tf_check::Vector;
use tf_core::prg::{Seed, os_random};
use tf_core::{BitMatrix, Gf128, Prg, bits, ct};
use tf_net::{Error, Net, Result, cheat, ensure};

/// One party's channels, and the random streams it has in common with its two neighbours.
pub struct Ring {
    pub net: Net,
    pub with_prev: Prg,
    pub with_next: Prg,
    /// Hashes of everything published so far, under keys from each of the two streams.
    published: [Gf128; 2],
}

/// Space for one party's two replicated shares of a sliced value, reused from round to round.
#[derive(Default)]
pub struct Buffers([Vec<Vector>; 2]);

impl Ring {
    /// Each seed is the sum of a fresh part from each of its two holders, so one good random number
    /// generator between them is enough.
    pub fn new(mut net: Net) -> Result<Self> {
        if net.parties() != 3 {
            return Err(Error::Refused("replicated sharing needs exactly three parties"));
        }
        let neighbours = [(net.me() + 2) % 3, (net.me() + 1) % 3];
        let [mut own, mut theirs]: [[Seed; 2]; 2] = [[os_random(), os_random()], Default::default()];
        neighbours.iter().zip(&own).try_for_each(|(&peer, part)| net.send(peer, part))?;
        neighbours.iter().zip(&mut theirs).try_for_each(|(&peer, part)| net.recv_into(peer, part))?;
        let [with_prev, with_next] =
            [PREV, NEXT].map(|side| Prg::new(std::array::from_fn(|i| own[side][i] ^ theirs[side][i])));
        ct::wipe(&mut own);
        ct::wipe(&mut theirs);
        Ok(Self { net, with_prev, with_next, published: [Gf128::ZERO; 2] })
    }

    pub fn prev(&self) -> usize {
        (self.net.me() + 2) % 3
    }

    pub fn next(&self) -> usize {
        (self.net.me() + 1) % 3
    }

    /// Marks bytes from the stream on `side` as a [`cheat::pad`]. A test removes them only from the stream
    /// of parties 2 and 0, so a sum of two streams still looks random, although party 1 knows it.
    #[inline(always)]
    pub fn pad(&self, side: usize, value: &mut [u8], name: &'static str) {
        if (self.net.me() + side).is_multiple_of(3) {
            cheat::pad(value, name);
        }
    }

    /// A matrix from the stream on `side`.
    pub fn pad_matrix(&mut self, side: usize, rows: usize, lanes: usize, name: &'static str) -> BitMatrix {
        let mut matrix = [&mut self.with_prev, &mut self.with_next][side].matrix(rows, lanes);
        self.pad(side, bits::bytes_mut(matrix.words_mut()), name);
        matrix
    }

    /// Sends the words of `matrix` to the previous party.
    pub fn send_matrix(&mut self, matrix: &BitMatrix) -> Result<()> {
        self.net.send(self.prev(), bits::bytes(matrix.words()))
    }

    /// Receives a matrix, ignoring whatever the sender put in the padding.
    pub fn recv_matrix(&mut self, from: usize, rows: usize, lanes: usize) -> Result<BitMatrix> {
        let mut matrix = BitMatrix::zero(rows, lanes);
        self.net.recv_into(from, bits::bytes_mut(matrix.words_mut()))?;
        matrix.clear_padding();
        Ok(matrix)
    }

    /// Sends `own` to both peers. Returns the sum of the three messages, and the next party's.
    ///
    /// A cheater can give the honest parties different sums, both of which it knows. If `checked`,
    /// one of them then aborts in the next toss, and the other cannot finish the toss after that.
    pub fn publish(&mut self, own: BitMatrix, checked: bool) -> Result<[BitMatrix; 2]> {
        self.net.peers().try_for_each(|peer| self.net.send(peer, bits::bytes(own.words())))?;
        let from_next = self.recv_matrix(self.next(), own.rows(), own.lanes())?;
        let sum = self.recv_matrix(self.prev(), own.rows(), own.lanes())? ^ &own ^ &from_next;
        if checked {
            self.published[PREV] ^= one_time_hash(&mut self.with_prev, bits::bytes(sum.words()));
            self.published[NEXT] ^= one_time_hash(&mut self.with_next, bits::bytes(sum.words()));
        }
        Ok([sum, from_next])
    }

    pub fn send_elements(&mut self, to: usize, elements: &[Gf128]) -> Result<()> {
        self.net.send(to, element_bytes(elements))
    }

    pub fn recv_elements(&mut self, from: usize, count: usize) -> Result<Vec<Gf128>> {
        let mut elements = vec![Gf128::ZERO; count];
        self.net.recv_into(from, element_bytes_mut(&mut elements))?;
        Ok(elements)
    }

    /// Replicated shares of `count` uniform elements.
    pub fn random_elements(&mut self, count: usize) -> [Vec<Gf128>; 2] {
        let mut shares: [Vec<_>; 2] = [&mut self.with_prev, &mut self.with_next]
            .map(|stream| (0..count).map(|_| stream.gf128()).collect());
        for side in [PREV, NEXT] {
            self.pad(side, element_bytes_mut(&mut shares[side]), "rep3: a share of random elements");
        }
        shares
    }

    /// Adds an additive share of zero.
    #[inline(always)]
    fn mask<const N: usize>(&mut self, share: &mut [Gf128; N]) {
        let (mut prev, mut next) = (self.with_prev.blocks::<N>(), self.with_next.blocks::<N>());
        self.pad(PREV, element_bytes_mut(&mut prev), "rep3: the pad of a reshare");
        self.pad(NEXT, element_bytes_mut(&mut next), "rep3: the pad of a reshare");
        for i in 0..N {
            share[i] ^= prev[i] ^ next[i];
        }
    }

    /// Turns additive shares into replicated ones, in one round. A cheater can add any error.
    pub fn reshare_elements(&mut self, site: &'static str, mut own: Vec<Gf128>) -> Result<[Vec<Gf128>; 2]> {
        own.as_chunks_mut::<1>().0.iter_mut().for_each(|share| self.mask(share));
        cheat::point_elements(site, &mut own);
        self.send_elements(self.prev(), &own)?;
        let received = self.recv_elements(self.next(), own.len())?;
        Ok([own, received])
    }

    /// The same for `N` rows of `lanes` lanes, where `additive(i)` gives the `i`-th 512 lanes.
    /// Messages are whole bytes per row; the lanes beyond those become zero.
    #[inline(always)]
    pub fn reshare<'a, const N: usize>(
        &mut self,
        buffers: &'a mut Buffers,
        lanes: usize,
        mut additive: impl FnMut(usize) -> [Vector; N],
    ) -> Result<[&'a [[Vector; N]]; 2]> {
        let length = N * lanes.div_ceil(Vector::LANES);
        let [own, received] = buffers.0.each_mut().map(|buffer| {
            if buffer.len() < length {
                *buffer = Vector::zeros(length);
            }
            &mut buffer[..length]
        });
        // Masking in the same loop lets AES run while `additive` waits for memory.
        for (index, share) in own.as_chunks_mut().0.iter_mut().enumerate() {
            *share = additive(index);
            for row in Vector::elements_mut(std::hint::black_box(share)).as_chunks_mut::<4>().0 {
                self.mask(row);
            }
        }
        self.pass_on(own, received, N, lanes)?;
        Ok([own.as_chunks().0, received.as_chunks().0])
    }

    /// Sends `own` and fills `received`, leaving out the unused bytes of the last `rows` vectors.
    fn pass_on(
        &mut self,
        own: &mut [Vector],
        received: &mut [Vector],
        rows: usize,
        lanes: usize,
    ) -> Result<()> {
        const WIDTH: usize = size_of::<Vector>();
        let [own, received] = [own, received].map(|vectors| element_bytes_mut(Vector::elements_mut(vectors)));
        let (length, used) = (rows * lanes.div_ceil(8), lanes.div_ceil(8) % WIDTH);
        let tail = length - rows * used;
        let short_rows = 0..(own.len() - tail) / WIDTH;
        for row in short_rows.clone() {
            own[tail..].copy_within(row * WIDTH..row * WIDTH + used, row * used);
        }
        cheat::point("product share", &mut own[..length]);
        self.net.send(self.prev(), &own[..length])?;
        self.net.recv_into(self.next(), &mut received[..length])?;
        for tail in [&mut own[tail..], &mut received[tail..]] {
            for row in short_rows.clone().rev() {
                tail.copy_within(row * used..(row + 1) * used, row * WIDTH);
                tail[row * WIDTH..][used..WIDTH].fill(0);
            }
        }
        Ok(())
    }

    /// Reveals a replicated value in one round, to the parties for which `receives` holds.
    ///
    /// A receiver gets its missing share from the previous party, so it learns nothing until that
    /// party has all that it was sent. If `checked`, the next party vouches for the share with a
    /// one-time MAC, under a key that the previous party lacks and a pad that travels with the share.
    /// The same tag confirms that the receiver and the next party saw the same published values.
    pub fn reveal(
        &mut self,
        [prev_share, next_share]: [Vec<Gf128>; 2],
        checked: bool,
        receives: impl Fn(usize) -> bool,
    ) -> Result<Option<Vec<Gf128>>> {
        let (count, mut value) = (prev_share.len(), prev_share);
        if receives(self.next()) {
            value.extend(checked.then(|| self.with_prev.gf128()));
            self.pad(PREV, element_bytes_mut(&mut value[count..]), "rep3: the pad of a tag");
            self.send_elements(self.next(), &value)?;
            value.truncate(count);
        }
        if receives(self.prev()) && checked {
            let mut pad = [self.with_next.gf128()];
            self.pad(NEXT, element_bytes_mut(&mut pad), "rep3: the pad of a tag");
            let tag = pad[0] ^ one_time_hash(&mut self.with_prev, element_bytes(&next_share));
            self.send_elements(self.prev(), &[tag ^ self.published[PREV]])?;
        }
        if !receives(self.net.me()) {
            return Ok(None);
        }
        let missing = self.recv_elements(self.prev(), count + usize::from(checked))?;
        if checked {
            let tag = missing[count] ^ one_time_hash(&mut self.with_next, element_bytes(&missing[..count]));
            ensure(self.recv_elements(self.next(), 1)? == [tag ^ self.published[NEXT]], "opened shares")?;
        }
        for i in 0..count {
            value[i] ^= next_share[i] ^ missing[i];
        }
        Ok(Some(value))
    }

    /// Common coins. No party can predict them until its predecessor has its earlier messages.
    pub fn toss(&mut self, count: usize) -> Result<Vec<Gf128>> {
        let shares = self.random_elements(count);
        Ok(self.reveal(shares, true, |_| true)?.expect("everyone receives"))
    }
}

/// A linear hash under fresh elements of `stream`. Two messages of one length collide with
/// probability at most 2 / 2^128.
fn one_time_hash(stream: &mut Prg, message: &[u8]) -> Gf128 {
    let key = [stream.blocks::<8>(), stream.blocks()];
    let key: &[Gf128; 16] = key.as_flattened().try_into().expect("twice eight");
    let (groups, rest) = message.as_chunks::<256>();
    let mut last = [0; 256];
    last[..rest.len()].copy_from_slice(rest);
    groups.iter().chain([&last]).fold(Gf128::ZERO, |sum, group| {
        let elements = std::array::from_fn(|i| Gf128::from_bytes(group.as_chunks().0[i]));
        sum ^ (stream.gf128() * Gf128::dot(key, &elements))
    })
}

pub fn element_bytes(elements: &[Gf128]) -> &[u8] {
    // SAFETY: same memory, weaker alignment, and every bit pattern is valid for both types.
    unsafe { std::slice::from_raw_parts(elements.as_ptr().cast(), size_of_val(elements)) }
}

pub fn element_bytes_mut(elements: &mut [Gf128]) -> &mut [u8] {
    // SAFETY: same memory, weaker alignment, and every bit pattern is valid for both types.
    unsafe { std::slice::from_raw_parts_mut(elements.as_mut_ptr().cast(), size_of_val(elements)) }
}
