//! The preprocessing engine inside a session: its three rounds before the program, the program's openings, and the
//! five rounds of the final check, joined with the tosses. The coordinator follows the public values alone.
use crate::channel::{Channel, Landed, Round, Wiped};
use crate::coins::{Coins, Key};
use crate::crs::Crs;
use crate::engine::{Data, Engine, Setting};
use crate::error::{Abort, due};
use crate::field::Fp;
use crate::hash::Digest;
use crate::layout::Layout;
use crate::pads::{key_pad, pad_openings};
use crate::program::Program;
use crate::rounds;
use crate::secret::Secret;
use crate::toss::Tosses;
use crate::wire::{Field, read_into, write_values};

/// The state before round 1. It is a macro, since the translation reads this text inside new.
macro_rules! fresh {
    ($layout:expr) => {
        Self {
            program: Program::public($layout),
            tosses: Tosses::new(1, $layout.tosses),
            next_seed: [0; 64],
            layout: $layout.clone(),
            engine: None,
            products: Secret::new(Vec::new()),
            first: None,
        }
    };
}

/// The engine, out of its box.
#[cfg(not(lean))]
macro_rules! unboxed {
    ($held:expr) => {
        $held.into_inner()
    };
}

#[cfg(lean)]
macro_rules! unboxed {
    ($held:expr) => {
        *$held
    };
}

#[cfg(feature = "carries")]
mod carried;
#[cfg(not(lean))]
mod long;

/// The rounds of the final check.
pub const CHECK_ROUNDS: usize = 5;

/// The engine, the tosses and the program of one session.
pub struct Prep<E> {
    /// The program, which holds shares from the upload on.
    pub program: Program,
    /// The signers' tosses.
    pub tosses: Tosses,
    /// The total of toss 2, which is the CRS seed of the shares that the session writes.
    pub next_seed: Digest,
    layout: Layout,
    /// A signer's engine, from its upload to the end of the final check. It lies in a box, and so does the reply below,
    /// so that an empty place holds no old bytes of the stack.
    engine: Option<Wiped<E>>,
    /// The signer's shares of the products, before the coordinator's part comes.
    products: Secret<Vec<Fp>>,
    /// The reply to the final check's first message, which its answer reads.
    first: Option<Wiped<Landed>>,
}

impl<E: Engine> Prep<E> {
    /// The state before round 1.
    pub fn new(layout: &Layout) -> Self {
        #[cfg(feature = "carries")]
        const {
            assert!(!E::CARRIES, "a design takes carries by Prep::named, once its tasks name them")
        };
        #[cfg(not(lean))]
        const {
            assert!(!E::LONG, "a design takes the long engine by Prep::long")
        };
        fresh!(layout)
    }

    /// The same on any engine, for the tests that both builds of the lattice engine share.
    #[cfg(test)]
    pub(crate) fn on_any(layout: &Layout) -> Self {
        fresh!(layout)
    }

    /// The layout of the session.
    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    /// Round 1 at a signer: the commitments to the tosses, and the upload.
    pub fn upload(&mut self, crs: &Crs, channel: &Channel, coins: &Coins) -> Result<Data, Abort> {
        let commitments = self.tosses.draw(channel, coins)?;
        let mut data = vec![commitments];
        let (seed, parties, place) = (channel.crs_seed, channel.parties.signers.clone(), channel.place);
        let setting = Setting { seed, layout: self.layout.clone(), parties, place };
        let (engine, mut upload, shares) = E::upload(crs, setting, coins.engine(channel.round())?);
        data.append(&mut upload);
        self.engine = Some(Wiped::new(engine));
        self.program = Program::new(&self.layout, shares, place == 0);
        Ok(data)
    }

    /// Round 2 at a signer: the opening of toss 1, and the key step on the upload's sums from field at on.
    pub fn key(
        &mut self,
        channel: &Channel,
        coins: &Coins,
        landed: &Landed,
        at: usize,
    ) -> Result<Data, Abort> {
        let (mut engine, mut data) = (unboxed!(due(self.engine.take())?), vec![self.tosses.opening(1)]);
        data.append(&mut engine.joint_key(landed, at, coins.engine(channel.round())?, &key_pad(channel)));
        self.engine = Some(Wiped::new(engine));
        Ok(data)
    }

    /// Round 3 at a signer: the products, on toss 1 in the reply's first field and the key step's sums after it.
    pub fn multiply(
        &mut self,
        crs: &Crs,
        channel: &Channel,
        coins: &Coins,
        landed: &Landed,
    ) -> Result<Data, Abort> {
        let (toss, mut engine) = (self.tosses.open(channel, landed, 1)?, unboxed!(due(self.engine.take())?));
        let (data, products) = engine.multiply(crs, landed, 1, &toss, coins.engine(channel.round())?)?;
        #[cfg(feature = "carries")]
        let (data, products) = self.send_opened(channel, data, products);
        self.engine = Some(Wiped::new(engine));
        self.products = products;
        Ok(data)
    }

    /// Adds the handed values from number k on to the shares of the products at a run of places.
    fn add_handed(&mut self, start: usize, end: usize, handed: &[Fp], k: usize) {
        let first = self.layout.products().start;
        for place in start..end {
            self.products[place - first] = self.products[place - first] + handed[k + place - start];
        }
    }

    /// Gives the program its products, from field at of the reply to round 3.
    pub fn take_products(&mut self, channel: &Channel, landed: &Landed, at: usize) -> Result<(), Abort> {
        #[cfg(feature = "carries")]
        if E::CARRIES {
            return self.take_carried(channel, landed, at);
        }
        if channel.is_party {
            let (mut engine, mut handed) =
                (unboxed!(due(self.engine.take())?), Secret::new(Vec::<Fp>::new()));
            engine.projected(landed, at)?;
            self.engine = Some(Wiped::new(engine));
            read_into(landed.private(at), &mut handed);
            let (held, mut k) = (self.layout.held(channel.place, landed.senders(at)), 0);
            for r in 0..held.len() {
                self.add_handed(held[r].start, held[r].end, &handed, k);
                k += held[r].end - held[r].start;
            }
        }
        self.program.take_products(&self.products, &landed.values(at));
        self.products = Secret::new(Vec::new());
        Ok(())
    }

    /// This party's padded shares of the values that the program opens next.
    pub fn pending(&self, channel: &Channel) -> Secret<Vec<Fp>> {
        let mut shares = self.program.pending();
        pad_openings(channel, &mut shares);
        shares
    }

    /// The round that opens them.
    pub fn opening(&self, channel: &Channel) -> Round {
        let shares = self.pending(channel);
        Round::new(vec![Field::values(shares.len())], vec![write_values(&shares)])
    }

    /// The final check's first message, on toss 2. The program has then served.
    fn commit(
        &mut self,
        crs: &Crs,
        channel: &Channel,
        coins: &Coins,
        landed: &Landed,
    ) -> Result<Data, Abort> {
        let (toss, mut data) = (self.tosses.open(channel, landed, 2)?, Vec::new());
        self.next_seed = *toss.sum();
        if channel.is_party {
            let mut engine = unboxed!(due(self.engine.take())?);
            data = engine.commit(crs, &toss, &self.program, coins.engine(channel.round())?)?;
            self.engine = Some(Wiped::new(engine));
        }
        self.program = Program::public(&self.layout);
        Ok(data)
    }

    /// The answer, on toss 3.
    fn respond(&mut self, channel: &Channel, landed: &Landed) -> Result<Data, Abort> {
        let (toss, mut engine) = (self.tosses.open(channel, landed, 3)?, unboxed!(due(self.engine.take())?));
        let data = engine.respond(&*due(self.first.take())?, 0, &toss)?;
        self.engine = Some(Wiped::new(engine));
        Ok(data)
    }

    /// A signer's entries in rounds 0, 2, 3 and 4 of the final check. No secret of the engine outlives the check.
    fn check_at_signer(
        &mut self,
        round: usize,
        crs: &Crs,
        channel: &Channel,
        landed: Landed,
    ) -> Result<Data, Abort> {
        if round == 0 {
            Ok(vec![self.tosses.opening(2)])
        } else if round == 2 {
            self.first = Some(Wiped::new(landed));
            Ok(vec![self.tosses.opening(3)])
        } else if round == 3 {
            self.respond(channel, &landed)
        } else {
            unboxed!(due(self.engine.take())?).check(crs, &landed, 0)?;
            Ok(Vec::new())
        }
    }

    /// Round 0 to 4 of the final check, on the reply to the round before: toss 2, the first message, toss 3, the
    /// answer and the last echo. The caller has kept the program's outputs, so the program sheds its shares.
    pub fn final_check(
        &mut self,
        round: usize,
        crs: &Crs,
        channel: &Channel,
        coins: &mut Coins,
        landed: Landed,
    ) -> Result<Round, Abort> {
        self.program.shed();
        let mut data = Vec::new();
        if round == 1 {
            data = self.commit(crs, channel, coins, &landed)?;
            coins.erase(Key::Early);
        } else if channel.is_party {
            data = self.check_at_signer(round, crs, channel, landed)?;
        }
        Ok(Round::with_first(
            rounds::final_check::<E>(round, &self.layout, channel.parties.signers.len()),
            data,
        ))
    }

    /// The products that open to all.
    fn shown(&self, slots: &[Fp]) -> Vec<Fp> {
        let (products, mut opened) = (self.layout.products(), Vec::new());
        for place in products.start..products.end {
            if self.layout.shown(place) {
                opened.push(slots[place - products.start]);
            }
        }
        opened
    }

    /// The products that the coordinator hands to one signer.
    fn handed(&self, slots: &[Fp], signer: usize, signers: usize) -> Vec<Fp> {
        let (held, start, mut values) =
            (self.layout.held(signer, signers), self.layout.products().start, Vec::new());
        for r in 0..held.len() {
            values.extend_from_slice(&slots[held[r].start - start..held[r].end - start]);
        }
        values
    }

    /// The coordinator's part of round 3: the opened products, and then the values for each signer.
    pub fn hand_out(&self, signers: usize, sums: &[u64]) -> Vec<Vec<Fp>> {
        if sums.is_empty() {
            return Vec::new();
        }
        #[cfg(feature = "carries")]
        if E::CARRIES {
            return self.hand_carried(signers, sums);
        }
        let slots = E::slots(signers, sums);
        let mut out = vec![self.shown(&slots)];
        for signer in 0..signers {
            out.push(self.handed(&slots, signer, signers));
        }
        out
    }
}
