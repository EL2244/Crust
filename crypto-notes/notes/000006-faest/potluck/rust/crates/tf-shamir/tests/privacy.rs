//! What a coalition can compute from its whole view, decided by linear algebra.
//!
//! Dealing, extraction, resharing and opening treat every lane of a strip alike and linearly. So
//! with the view cut into strips, a coalition learns a strip exactly if it is in their span.

use std::collections::HashSet;
use std::sync::{Arc, Mutex};
use tf_core::{BitMatrix, Prg, bits::xor_into};
use tf_mpc::{Abb, Field, Input, Product, Result, Security, Shared};
use tf_net::{Link, adversary::draw, memory};
use tf_shamir::{Randomness, Shamir, Tuning};

/// The lanes in a strip of dealt bits.
const LANES: usize = 64 * 136;

/// Seeds that a coalition holds and messages that it has sent or received, each with its origin.
type Messages = Vec<(usize, Vec<u8>)>;

/// A message with its sender and receiver.
type Recorded = ([usize; 2], Vec<u8>);

struct Tap {
    link: Box<dyn Link>,
    ends: [usize; 2],
    messages: Arc<Mutex<Vec<Recorded>>>,
}

impl Link for Tap {
    fn send(&mut self, depth: u32, message: &[u8]) -> Result<()> {
        self.messages.lock().unwrap().push((self.ends, message.to_vec()));
        self.link.send(depth, message)
    }

    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        self.link
            .recv(message)
            .inspect(|_| self.messages.lock().unwrap().push(([self.ends[1], self.ends[0]], message.to_vec())))
    }
}

fn watch(
    parties: usize,
    randomness: Randomness,
    coalition: &[usize],
    program: impl Fn(&mut Shamir) + Sync,
) -> Messages {
    let tuning = Tuning { randomness, direct_bytes: usize::MAX, record_bytes: usize::MAX };
    let (mut mesh, messages) = (memory::mesh(parties), Arc::default());
    for &member in coalition {
        for (peer, link) in mesh[member].iter_mut().enumerate() {
            *link = link.take().map(|link| {
                Box::new(Tap { link, ends: [member, peer], messages: Arc::clone(&messages) }) as _
            });
        }
    }
    std::thread::scope(|scope| {
        for links in mesh {
            scope.spawn(|| {
                program(&mut Shamir::with_tuning(memory::named(links), Security::SemiHonest, tuning).unwrap())
            });
        }
    });
    let recorded: Vec<_> = std::mem::take(&mut messages.lock().unwrap());
    let setup = |from, to| &recorded.iter().find(|(ends, _)| *ends == [from, to]).unwrap().1;

    // Each member's seeds take the place of the short messages, which are contributions to them.
    let mut view = Messages::new();
    for &member in coalition {
        let is_majority = |set: &usize| set.count_ones() as usize == parties / 2 + 1;
        let mut sets: Vec<_> =
            (0..1 << parties).filter(|set| randomness == Randomness::Seeded && is_majority(set)).collect();
        sets.retain(|set| set >> member & 1 == 1);
        let peers = (0..parties).filter(|&peer| peer != member);
        sets.extend(peers.clone().flat_map(|peer| [1 << member | 1 << peer; 5]));
        let mut seeds = vec![None; sets.len()];
        for peer in peers {
            let common = seeds.iter_mut().zip(&sets).filter(|(_, set)| *set >> peer & 1 == 1);
            let contributions = setup(member, peer).chunks(32).zip(setup(peer, member).chunks(32));
            for ((seed, _), (own, theirs)) in common.zip(contributions) {
                seed.get_or_insert(own.to_vec()).iter_mut().zip(theirs).for_each(|(a, b)| *a ^= b);
            }
        }
        view.extend(seeds.into_iter().map(|seed| (member, seed.unwrap())));
    }
    view.extend(
        recorded
            .into_iter()
            .map(|([from, _], message)| (from, message))
            .filter(|(_, message)| message.len() >= LANES / 8),
    );
    view
}

/// Independent strips, each with a lane that is clear in all later ones.
#[derive(Default)]
struct Span(Vec<(usize, Vec<u64>)>);

impl Span {
    /// The messages, with the first strips of a stream in place of each seed.
    fn of(messages: &Messages, planes: usize) -> Self {
        let mut span = Self::default();
        for (_, message) in messages {
            if let Ok(seed) = message[..].try_into() {
                span.add(&Prg::new(seed).matrix(planes * planes, LANES).to_bytes());
            } else {
                span.add(message);
            }
        }
        // The test would be void if the span held every possible strip.
        assert!(span.0.len() < LANES - 1000);
        span
    }

    /// Adds whole strips and returns how much the dimension grew.
    fn add(&mut self, strips: &[u8]) -> usize {
        let (strips, before) = (BitMatrix::from_bytes(8 * strips.len() / LANES, LANES, strips), self.0.len());
        let is_set = |strip: &[u64], lane: usize| strip[lane / 64] >> (lane % 64) & 1 == 1;
        for row in 0..strips.rows() {
            let mut strip = strips.row(row).to_vec();
            for (pivot, known) in &self.0 {
                if is_set(&strip, *pivot) {
                    xor_into(&mut strip, known);
                }
            }
            self.0.extend((0..LANES).find(|&lane| is_set(&strip, lane)).map(|pivot| (pivot, strip)));
        }
        self.0.len() - before
    }
}

/// Party 0 is the first king. What honest parties send it must be uniform given all else that its
/// coalition knows, even when it uses up a whole batch of masks and every share of the product is zero.
#[test]
fn a_corrupt_king_hears_only_uniform_bits() {
    let coins = &mut Prg::from_os();
    for parties in [3usize, 4, 5, 5, 6, 7, 7, 7, 11, 11, 13] {
        let (t, planes) = ((parties - 1) / 2, parties.ilog2() as usize + 1);
        let mut coalition: Vec<_> = (0..parties).collect();
        while coalition.len() > t {
            coalition.remove(1 + draw(coins) % (coalition.len() - 1));
        }
        let strips = (t + 1) * planes;
        let mut messages = watch(parties, Randomness::Dealt, &coalition, |abb| {
            let zero = &Shared::zero(planes, 1, strips * LANES);
            abb.mul(&[Product { field: Field::Gf2, scalar: zero, vector: zero }]).unwrap();
        });
        // The last message from each honest party is its share of the product.
        let shares: Vec<_> = (0..parties)
            .filter(|party| !coalition.contains(party))
            .map(|party| {
                messages
                    .iter()
                    .rfind(|(from, message)| *from == party && message.len() == strips * LANES / 8)
                    .unwrap()
                    .1
                    .clone()
            })
            .collect();
        messages.retain(|(_, message)| !shares.contains(message));
        assert_eq!(
            Span::of(&messages, planes).add(&shares.concat()),
            (parties - t) * strips,
            "{coalition:?}"
        );
    }
}

/// The same for seeded masks, and for two batches of dealt ones, against every coalition that hears
/// the shares: all but the last `t` parties.
#[test]
fn seeded_masks_and_later_batches_hide_as_much() {
    const PLANES: usize = 3;
    use Randomness::{Dealt, Seeded};
    for (parties, randomness, strips) in [(4, Seeded, 9), (5, Seeded, 9), (5, Dealt, 18)] {
        let t = (parties - 1) / 2;
        let listens =
            |set: &u32| set.count_ones() as usize == t && (set.trailing_zeros() as usize) < parties - t;
        for set in (0..1 << parties).filter(listens) {
            let coalition: Vec<_> = (0..parties).filter(|party| set >> party & 1 == 1).collect();
            let messages = watch(parties, randomness, &coalition, |abb| {
                let zero = &Shared::zero(PLANES, 1, strips * LANES);
                abb.mul(&[Product { field: Field::Gf2, scalar: zero, vector: zero }]).unwrap();
            });
            let (mut view, mut shares) = (Span::default(), Vec::new());
            for (from, message) in messages {
                if message.len() < LANES / 8 {
                    for &seed in message.as_chunks().0 {
                        view.add(&Prg::new(seed).matrix(strips, LANES).to_bytes());
                    }
                } else if message.len() == strips * LANES / 8 && !coalition.contains(&from) {
                    shares.extend(message);
                } else {
                    // The coalition's own shares follow from its seeds and dealings, which shows that
                    // `watch` has found the real seeds.
                    assert!(view.add(&message) == 0 || message.len() != strips * LANES / 8);
                }
            }
            assert_eq!(view.add(&shares), (parties - t) * strips, "{randomness:?} {coalition:?}");
        }
    }
}

/// Security against `t` parties does not imply security against fewer. Here four parties open the
/// differences of their inputs, which would give any two parties all the inputs but must not give
/// them to party 0 alone. It sees whole polynomials, so they must be random apart from their values.
#[test]
fn a_lone_party_learns_only_the_opened_values() {
    const PLANES: usize = 3;
    let secrets = [(); 5].map(|()| Prg::from_os().matrix(PLANES, LANES));
    let messages = watch(5, Randomness::Dealt, &[0], |abb| {
        let me = abb.net().me();
        let input =
            |owner| Input { owner, shape: (PLANES, LANES), value: (me == owner).then_some(&secrets[owner]) };
        for pair in abb.input(&[1, 2, 3, 4].map(input)).unwrap().windows(2) {
            abb.open(&[&(pair[0].clone() ^ &pair[1])]).unwrap();
        }
    });
    let mut view = Span::of(&messages, PLANES);
    assert_eq!(view.add(&(secrets[1].clone() ^ &secrets[4]).to_bytes()), 0);
    assert_eq!(view.add(&secrets[1].to_bytes()), PLANES);
}

/// Committees and inputs of this size are too large for the linear algebra above.
#[test]
fn shares_never_repeat_over_a_long_input_and_several_batches_of_masks() {
    for parties in [5, 21, 32] {
        memory::run(parties, |net| {
            let (zero, me) = (BitMatrix::zero(40, LANES), net.me());
            let mut abb = Shamir::new(net, Security::SemiHonest).unwrap();
            let input = Input { owner: 0, shape: (zero.rows(), LANES), value: (me == 0).then_some(&zero) };
            let mut shares = abb.input(&[input]).unwrap();
            let batch = (abb.corruptions() + 1) * abb.one().len();
            shares.extend([2 * batch, batch].map(|strips| abb.random(strips, LANES).unwrap()));
            let mut seen = HashSet::new();
            let planes = shares.iter().flat_map(Shared::planes);
            let mut strips = planes.flat_map(|plane| plane.words().chunks(LANES / 64));
            assert!(strips.all(|strip| seen.insert(&strip[..2])), "{me} of {parties}");
        });
    }
}
