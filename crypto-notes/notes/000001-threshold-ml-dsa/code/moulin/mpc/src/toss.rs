//! Coin tosses. Each party commits to a fresh piece of 64 bytes in round 1 and opens it later in an echo. The total
//! is the sum of the pieces mod 2^512.
use crate::channel::{Channel, Landed};
use crate::coins::Coins;
use crate::commitment;
use crate::error::{Abort, check};
use crate::hash::{Digest, Stream, g};
use crate::labels::{self, Echo};
use crate::secret::Secret;
use crate::wire::len;

/// An opened toss.
#[derive(Clone)]
pub struct Coin {
    sid: Digest,
    number: u16,
    sum: [u8; 64],
}

impl Coin {
    /// The toss of this number with this sum.
    pub fn on(sid: Digest, number: u16, sum: [u8; 64]) -> Self {
        Self { sid, number, sum }
    }

    /// The total.
    pub fn sum(&self) -> &[u8; 64] {
        &self.sum
    }

    /// Stream (i, r) of the toss.
    pub fn stream(&self, i: usize, r: usize) -> Stream {
        assert!(i < 1 << 16 && r < 1 << 16, "a stream's numbers have two bytes");
        let (number, i, r) = (self.number.to_le_bytes(), (i as u16).to_le_bytes(), (r as u16).to_le_bytes());
        g(labels::TOSS, &[&self.sid, &number, &self.sum, &i, &r])
    }
}

/// Adds a piece mod 2^512, low byte first.
fn add(sum: &mut [u8; 64], piece: &[u8]) {
    let mut carry = 0u32;
    for k in 0..64 {
        carry += sum[k] as u32 + piece[k] as u32;
        sum[k] = carry as u8;
        carry >>= 8;
    }
}

/// The tosses to which one group of parties commits in one field.
pub struct Tosses {
    /// The number of the first toss, and the count of tosses.
    first: u8,
    count: usize,
    /// This party's openings, if it belongs to the group.
    openings: Vec<Secret<Vec<u8>>>,
    /// The listed commitments, the first place of the group, and its size.
    listed: Vec<u8>,
    start: usize,
    places: usize,
}

impl Tosses {
    /// This many tosses, numbered from first on.
    pub fn new(first: u8, count: usize) -> Self {
        Self { first, count, openings: Vec::new(), listed: Vec::new(), start: 0, places: 0 }
    }

    /// Draws the piece of one toss, keeps its opening and appends its commitment.
    fn draw_one(
        &mut self,
        channel: &Channel,
        coins: &Coins,
        toss: u8,
        entry: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        let piece = Secret::new(coins.early(b"piece", toss as u16)?.bytes::<64>());
        let mut rnd = coins.early(b"toss-rnd", toss as u16)?;
        let (commitment, opening) = commitment::commit(channel, Echo::Toss(toss), &piece[..], &mut rnd);
        entry.extend_from_slice(&commitment);
        self.openings.push(opening);
        Ok(())
    }

    /// Draws this party's pieces, and gives its entry of commitments.
    pub fn draw(&mut self, channel: &Channel, coins: &Coins) -> Result<Vec<u8>, Abort> {
        let (mut entry, mut drawn) = (Vec::new(), true);
        for k in 0..self.count {
            drawn &= self.draw_one(channel, coins, self.first + k as u8, &mut entry).is_ok();
        }
        check(Abort::OutOfTurn, drawn)?;
        Ok(entry)
    }

    /// Keeps the commitments that field i lists.
    pub fn keep(&mut self, landed: &Landed, i: usize) {
        self.listed = landed.common(i).to_vec();
        self.start = landed.parties().places(landed.field(i).from).start;
        self.places = landed.senders(i);
    }

    /// This party's opening of a toss.
    pub fn opening(&self, toss: u8) -> Vec<u8> {
        self.openings[(toss - self.first) as usize].to_vec()
    }

    /// C5: the toss, if each opening in the first field of the reply meets its sender's commitment.
    pub fn open(&self, channel: &Channel, landed: &Landed, toss: u8) -> Result<Coin, Abort> {
        let (size, mut sum, mut opens) = (len(&commitment::form(64)), [0; 64], true);
        for k in 0..self.places {
            let (at, place) = (size * (self.count * k + (toss - self.first) as usize), self.start + k);
            let (listed, opening) = (&self.listed[at..at + size], landed.entry(0, place));
            let (piece, holds) = commitment::open(channel, place, Echo::Toss(toss), listed, opening, 64);
            add(&mut sum, &piece);
            opens &= holds;
        }
        check(Abort::Opening, opens)?;
        Ok(Coin { sid: channel.sid, number: toss as u16, sum })
    }
}
