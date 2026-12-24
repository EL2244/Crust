//! Roots, pieces and noises from the seeds that a party holds. A draw belongs to a set of a party and its other
//! members, and its level is the number of these others.
use crate::Abort;
use crate::Digest;
use crate::class::Class;
use crate::hash;
use crate::named;
use crate::room;
use crate::secret;
use crate::sets;
use crate::sets::choose;
use mldsa::keccak::Xof;
use pingo::stream::Four;
use pingo::stream::LANES;
use pingo::stream::Label;
use pingo::stream::Lanes;
use pingo::stream::WORDS;
use zeroize::Zeroizing;

/// The root of the group of party i and these others on the run sid: the hash of all seeds that its members hold, in
/// order. The party holds 32 bytes for each set of shape.1 among the shape.0 other parties.
pub fn root(sid: &Digest, i: usize, shape: (usize, usize), seeds: &[u8], others: u32) -> Zeroizing<Digest> {
    let mut x = hash("glaze/key-root", &[sid, &named(sets::with(i, others))]);
    feed(&mut x, seeds, shape.0, 0, shape.1, others, 0);
    secret(x)
}

/// Absorbs the seeds from place at on whose sets take left more members from p on, those of must among them.
fn feed(x: &mut Xof, seeds: &[u8], n: usize, p: usize, left: usize, must: u32, at: usize) {
    let after = n - p;
    if must == 0 {
        x.absorb(&seeds[32 * at..32 * (at + choose(after, left))]);
    } else if must >> p & 1 == 1 {
        feed(x, seeds, n, p + 1, left - 1, must ^ 1 << p, at);
    } else if left > sets::size(must) {
        feed(x, seeds, n, p + 1, left - 1, must, at);
        skip(x, seeds, n, p, left, must, at);
    } else {
        skip(x, seeds, n, p, left, must, at);
    }
}

/// The same for the sets without p.
fn skip(x: &mut Xof, seeds: &[u8], n: usize, p: usize, left: usize, must: u32, at: usize) {
    if n - p > left {
        feed(x, seeds, n, p + 1, left, must, at + choose(n - p - 1, left - 1));
    }
}

/// The samplers of a class for one party, under the name of a run and a salt.
pub struct Source {
    /// The class.
    pub class: Class,
    /// The party.
    pub i: usize,
    sid: Digest,
    salt: Digest,
    shapes: Vec<gauss::Shape>,
    labels: [Label; 2],
}

/// Memory for four streams.
pub struct Room {
    blocks: Zeroizing<Vec<gauss::Block>>,
    input: Zeroizing<[[u64; LANES]; WORDS]>,
}

fn word(b: &[u8], at: usize) -> u64 {
    let mut w = 0;
    for x in 0..8 {
        w |= (b[8 * at + x] as u64) << (8 * x);
    }
    w
}

impl Source {
    /// For party i.
    pub fn new(class: &Class, sid: &Digest, salt: &Digest, i: usize) -> Source {
        let mut shapes = Vec::with_capacity(class.m());
        for a in 0..class.m() {
            shapes.push(class.shape(class.levels[a]));
        }
        let labels = [Label::new("glaze/key-noise"), Label::new("glaze/key-piece")];
        Source { class: class.clone(), i, sid: *sid, salt: *salt, shapes, labels }
    }

    /// Room for draw.
    pub fn scratch(&self) -> Result<Room, Abort> {
        let blocks = room(LANES * self.shapes[0].blocks(), [0; 136])?;
        Ok(Room { blocks, input: Zeroizing::new([[0; LANES]; WORDS]) })
    }

    /// Writes the draws of some sets of one level, four streams at a time, and says whether all are good. The verdicts
    /// are opened.
    #[must_use]
    pub fn draw(
        &self,
        seeds: &[u8],
        level: usize,
        others: &[u32],
        room: &mut Room,
        out: &mut [gauss::Poly],
    ) -> bool {
        let (polys, mut good) = (self.class.polys(), true);
        for at in 0..others.len().div_ceil(LANES) {
            let (from, to) = (LANES * at, others.len().min(LANES * (at + 1)));
            good &= self.four(seeds, level, &others[from..to], room, &mut out[polys * from..polys * to]);
        }
        #[cfg(test)]
        if self.class.fill != 0 {
            out[..polys * others.len()].fill([self.class.fill; 256]);
        }
        #[cfg(test)]
        if self.class.bend.lock().unwrap().take_if(|b| *b == (level, others[0])).is_some() {
            out[0][0] += 1;
        }
        good
    }

    /// The same for up to four sets.
    fn four(
        &self,
        seeds: &[u8],
        level: usize,
        others: &[u32],
        room: &mut Room,
        out: &mut [gauss::Poly],
    ) -> bool {
        let (shape, label) = (&self.shapes[level], &self.labels[usize::from(level + 1 == self.class.m())]);
        let (count, polys, mut good) = (shape.blocks(), self.class.polys(), true);
        for l in 0..others.len() {
            self.name(seeds, others[l], l, &mut room.input);
        }
        let mut four = Four::labelled(label, &room.input);
        for b in 0..count {
            spread(four.block(), count, b, &mut room.blocks);
        }
        for l in 0..others.len() {
            let (one, two) = out[polys * l..polys * (l + 1)].split_at_mut(self.class.parts().0);
            let fine = ct::open(shape.sample(&room.blocks[l * count..(l + 1) * count], one, two));
            #[cfg(test)]
            let fine = fine && (self.class.spoil != Some(level) || others[l] != (1 << level) - 1);
            good &= fine;
        }
        good
    }

    /// Writes the input of the stream of one set, which is the salt, the set and its root, into lane l.
    fn name(&self, seeds: &[u8], others: u32, l: usize, input: &mut [Lanes; WORDS]) {
        let root = root(&self.sid, self.i, (self.class.n() - 1, self.class.m() - 1), seeds, others);
        for w in 0..8 {
            input[w][l] = word(&self.salt, w);
            input[9 + w][l] = word(&root[..], w);
        }
        input[8][l] = sets::with(self.i, others) as u64;
    }
}

/// Writes block b of four streams of count blocks each.
fn spread(words: &[Lanes], count: usize, b: usize, blocks: &mut [gauss::Block]) {
    for l in 0..LANES {
        for w in 0..WORDS {
            blocks[l * count + b][8 * w..8 * w + 8].copy_from_slice(&words[w][l].to_le_bytes());
        }
    }
}

/// The noise that party i adds to u_0, from a key of its run, or None if the draw fails. The verdict is opened.
pub fn centre(
    class: &Class,
    v: [u64; 2],
    salt: &Digest,
    i: usize,
    key: &Digest,
) -> Option<Zeroizing<Vec<gauss::Poly>>> {
    let (shape, mut out) = (class.shape(v), Zeroizing::new(vec![[0; 256]; class.polys()]));
    let mut stream = hash("glaze/key-centre", &[salt, &named(1 << i), key]).finish();
    let mut blocks = Zeroizing::new(vec![[0u8; 136]; shape.blocks()]);
    for b in 0..blocks.len() {
        stream.squeeze(&mut blocks[b]);
    }
    let (one, two) = out.split_at_mut(class.parts().0);
    let good = ct::open(shape.sample(&blocks, one, two));
    #[cfg(test)]
    let good = good && class.spoil != Some(class.m());
    if good { Some(out) } else { None }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::list;

    /// Roots and draws against the text: a filter over all held sets, and one stream at a time.
    #[test]
    fn roots_and_draws_follow_the_specification() {
        let row = list::row(4).unwrap();
        let class = Class::new(&list::List::new(&row, &[4], &[]).unwrap()).unwrap();
        let (i, held) = (5, sets::subsets(11, 4));
        let mut bytes = vec![0; 32 * held.len()];
        glaze::draw::Draw::new("test", &[]).fill(&mut bytes);
        let source = Source::new(&class, &[1; 64], &[2; 64], i);
        for level in 0..5 {
            let all = sets::subsets(11, level);
            let root = |&g: &u32| {
                let mut x = hash("glaze/key-root", &[&[1; 64], &named(sets::with(i, g))]);
                held.iter().zip(bytes.chunks(32)).filter(|(h, _)| *h & g == g).for_each(|(_, s)| x.absorb(s));
                x.digest64()
            };
            assert!(all.iter().all(|g| *super::root(&[1; 64], i, (11, 4), &bytes, *g) == root(g)));
            let some = &all[all.len().saturating_sub(6)..];
            let mut out = vec![[0; 256]; 11 * some.len()];
            assert!(source.draw(&bytes, level, some, &mut source.scratch().unwrap(), &mut out));
            for (g, got) in some.iter().zip(out.chunks(11)) {
                let label = if level == 4 { "glaze/key-piece" } else { "glaze/key-noise" };
                let mut stream = hash(label, &[&[2; 64], &named(sets::with(i, *g)), &root(g)]).finish();
                let mut blocks = vec![[0; 136]; 320];
                blocks.iter_mut().for_each(|b| stream.squeeze(b));
                let (mut one, mut two) = ([[0; 256]; 5], [[0; 256]; 6]);
                assert!(class.shape(class.levels[level]).sample(&blocks, &mut one, &mut two));
                assert!(got[..5] == one && got[5..] == two);
            }
        }
    }
}
