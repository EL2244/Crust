//! What a batch names and gives. At fold 1, value v = 4 s + b of set i is attempt or kit number i V + v.
use crate::Abort;
use crate::profile::Profile;
use large_engine::base::Bit;
use large_engine::base::Planes;
use large_engine::base::Q;
use large_engine::base::Small;
use large_engine::base::Wide;
use large_engine::hash::Digest;

/// The most attempts and kits of a batch.
pub const MOST: [usize; 2] = [144, 576];

/// The kind and size of a batch, which are the first four bytes of the body of a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Order {
    /// Whether the batch makes kits, and not attempts.
    pub kits: bool,
    /// Its items.
    pub count: usize,
    /// Whether the tables of nonces run on short circuits.
    pub short: bool,
}

/// The order that loads the key.
pub const LOAD: Order = Order { kits: false, count: 0, short: false };

/// The preparers and slots of a batch, and the load that its attempts read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Seat {
    /// The profile of the batch.
    pub profile: Profile,
    /// The last digest of the load, or zeros.
    pub load: Digest,
}

impl Seat {
    /// The body of a request under the profile of the key: the order, and with absent holders the set of preparers,
    /// the slots and, for attempts, the load.
    pub fn body(&self, key: &Profile, order: &Order) -> Vec<u8> {
        let mut out = order.encode();
        if key.absent {
            out.extend_from_slice(&key.put_set(&self.profile.members()));
            out.push(self.profile.terms.slots as u8);
            out.extend_from_slice(&self.load[..64 * order.attempts() as usize]);
        }
        out
    }

    /// From a body. Malformed for another form, and Order outside the bounds.
    pub fn read(key: &Profile, b: &[u8]) -> Result<(Order, Seat), Abort> {
        let (head, mut load) = (4 + (key.set_bytes() + 1) * key.absent as usize, [0; 64]);
        if b.len() < head {
            return Err(Abort::Malformed);
        }
        let order = Order::decode(&b[..4])?;
        if b.len() != head + 64 * (key.absent && order.attempts()) as usize {
            return Err(Abort::Malformed);
        }
        if !key.absent {
            return if order.loads() { Err(Abort::Order) } else { Ok((order, Seat { profile: *key, load })) };
        }
        load[..b.len() - head].copy_from_slice(&b[head..]);
        match key.among(&Profile::take_set(&b[4..head - 1]), b[head - 1] as usize) {
            Some(profile) => Ok((order, Seat { profile, load })),
            None => Err(Abort::Order),
        }
    }
}

impl Order {
    /// The four bytes.
    pub fn encode(&self) -> Vec<u8> {
        vec![self.kits as u8, self.count as u8, (self.count >> 8) as u8, self.short as u8]
    }

    /// Malformed for another form, and Order for a batch outside the bounds.
    pub fn decode(b: &[u8]) -> Result<Order, Abort> {
        if b.len() != 4 || b[0] > 1 || b[3] > 1 {
            return Err(Abort::Malformed);
        }
        let out = Order { kits: b[0] == 1, count: b[1] as usize + 256 * b[2] as usize, short: b[3] == 1 };
        if out.fits() { Ok(out) } else { Err(Abort::Order) }
    }

    /// Whether the bounds admit the batch.
    pub fn fits(&self) -> bool {
        (self.count >= 1 || self.loads())
            && self.count <= MOST[self.kits as usize]
            && !(self.kits && self.short)
    }

    /// Whether the batch loads the key, which takes a profile with absent holders.
    pub fn loads(&self) -> bool {
        *self == LOAD
    }

    /// Whether the batch makes attempts.
    pub fn attempts(&self) -> bool {
        !self.kits && self.count > 0
    }

    /// The values over which each nonce of a small batch spreads: the greatest power of two up to 16 that fits.
    pub fn fold(&self, p: &Profile) -> usize {
        if !self.attempts() { 1 } else { 1 << (p.values() / self.count).clamp(1, 16).ilog2() }
    }

    /// The sets of V items whose wires the program makes.
    pub fn sets(&self, p: &Profile) -> usize {
        self.count.div_ceil(p.values())
    }
}

/// The points of a batch of attempts.
pub struct Nonces {
    /// The fold r. Above 1, place i of a polynomial of attempt a is value r a + i / (256 / r) of a wire, and polynomial l
    /// has the wires from 256 l / r on.
    pub fold: usize,
    /// Packed wires with lanes. At fold 1, lane 2816 i + k holds place k of set i, with x_1 and then 2 x_2.
    pub x: Planes<Small>,
    /// Single wires with lanes: coefficient k of u of attempt i V + v lies in lane k mod 4 of wire
    /// (256 sets v + 256 i + k) / 4.
    pub u: Planes<Small>,
    /// For each attempt its bundles of mu: bundle (l, a) is number 256 l / kappa_z + a.
    pub mu: Planes<Q>,
    /// For each attempt its coin and then its T blinds, each on 32 single whole wires.
    pub whole: Planes<Bit>,
}

/// The points of a batch of kits.
pub struct Kits {
    /// Single wires with lanes: rho of value 4 s + b in set i lies in lane b of wire s sets + i.
    pub rho: Planes<Wide>,
    /// For each kit its single cover with trace zero.
    pub cover: Planes<Wide>,
    /// Plain single wires: verdict bit j of value v in set i is wire 128 sets v + 128 i + j.
    pub bits: Planes<Bit>,
}

/// The items of a batch.
pub enum Items {
    /// Attempts.
    Nonces(Nonces),
    /// Kits.
    Kits(Kits),
    /// The key on the slots of the batch: s on wires with equal slots, and the turns of s_1.
    Load(Planes<Small>, Planes<Q>),
}

/// What a party holds at the pass of a batch.
pub struct Made {
    /// The order in the body of the request.
    pub order: Order,
    /// Its preparers.
    pub seat: Seat,
    /// The last digest.
    pub digest: Digest,
    /// The points.
    pub items: Items,
}
