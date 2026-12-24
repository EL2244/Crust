//! The transparent pool as a slot (Section 15): sections, coins under hash-based keys, and the counter of the shielded pool.
//! It meets the duties of the slot with the simplest means. A coin is locked to one key of the signer, and the coinbase
//! pays a fixed issuance plus the fees.
use crate::bundle::*;
use crate::checks::*;
use crate::net::Net;
use crate::signer::{Scheme, Signature, SIG_BYTES};
use crate::word::*;

const TAG_SECTION: u8 = 216;
const TAG_ID: u8 = 217;
const TAG_STATE: u8 = 218;
const TAG_BYTES: u8 = 219;

/// A transaction's transparent part.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Section {
    /// Identifier and value of each input.
    pub inputs: Vec<(W, u64)>,
    /// Key and value of each new coin.
    pub coins: Vec<(W, u64)>,
    /// kappa and value of each mint.
    pub mints: Vec<(W, u64)>,
    /// The height, in a coinbase, so that no two have one digest.
    pub height: u64,
}

impl Section {
    fn words(&self) -> Vec<W> {
        let counts = [self.inputs.len() as u64, self.coins.len() as u64, self.mints.len() as u64, self.height];
        let all = self.inputs.iter().chain(&self.coins).chain(&self.mints);
        std::iter::once(counts).chain(all.flat_map(|y| [y.0, num(y.1)])).collect()
    }
    pub fn digest(&self, net: &Net) -> W {
        net.h(TAG_SECTION, &self.words())
    }
    pub fn first_id(&self) -> W {
        self.inputs.first().map_or(ZERO, |y| y.0)
    }
    fn sum(l: &[(W, u64)]) -> i128 {
        l.iter().map(|y| y.1 as i128).sum()
    }
    fn paid(&self) -> i128 {
        Self::sum(&self.coins) + Self::sum(&self.mints)
    }
    /// Identifier of output j (coins, then mints) of the section signed on `message`.
    pub fn output_id(net: &Net, message: W, j: usize) -> W {
        net.h(TAG_ID, &[message, num(j as u64)])
    }
    pub fn minted(&self, net: &Net, message: W) -> Vec<Mint> {
        let mint = |(j, y): (usize, &(W, u64))| Mint { id: Self::output_id(net, message, self.coins.len() + j), kappa: y.0, v: y.1 };
        self.mints.iter().enumerate().map(mint).collect()
    }
    /// (2) for one bundle.
    fn tied(net: &Net, digest: W, id: W, vbal: i64, x: Option<&Section>) -> bool {
        match x {
            None => digest == ZERO && id == ZERO && vbal == 0,
            Some(x) => digest == x.digest(net) && id == x.first_id() && x.inputs.iter().all(|y| y.0 != ZERO),
        }
    }
    /// What a device shows beside the section: inputs plus vbal less payouts. None if the section is not the bundle's.
    pub fn surplus(net: &Net, h: &Head, x: Option<&Section>) -> Option<i128> {
        Self::tied(net, h.transparent, h.id, h.vbal as i64, x)
            .then(|| x.map_or(0, |x| Self::sum(&x.inputs) + h.vbal as i64 as i128 - x.paid()))
    }
}

/// A section with one signature for each input.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Signed {
    pub section: Section,
    pub signatures: Vec<Signature>,
}

/// The pool's part of a block.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct PoolBlock {
    /// One entry for each bundle.
    pub tied: Vec<Option<Signed>>,
    /// Sections without a bundle; the last is the coinbase.
    pub free: Vec<Signed>,
    pub state_digest: W,
}

pub const MAX_POOL_BYTES: usize = 1 << 21;

impl PoolBlock {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = limbs_to_bytes(&[self.tied.len() as u64, self.free.len() as u64]);
        for x in self.tied.iter().map(|x| x.as_ref()).chain(self.free.iter().map(Some)) {
            out.push(x.is_some() as u8);
            if let Some(x) = x {
                out.extend(x.section.words().iter().flat_map(to_bytes));
                out.extend(x.signatures.iter().flat_map(|s| s.to_bytes()));
            }
        }
        out.extend(to_bytes(&self.state_digest));
        out
    }

    pub fn parse(x: &[u8]) -> Option<PoolBlock> {
        let mut rest = x;
        let mut take = |n: usize| -> Option<&[u8]> {
            let (a, b) = rest.split_at_checked(n)?;
            rest = b;
            Some(a)
        };
        let counts = from_bytes(take(16)?);
        let mut all = vec![];
        for i in 0..counts[0].checked_add(counts[1])? {
            match take(1)?[0] {
                0 if i < counts[0] => all.push(None),
                1 => {
                    let head = from_bytes(take(32)?);
                    let mut list = |n: u64| -> Option<Vec<(W, u64)>> {
                        let entries = take(usize::try_from(n).ok()?.checked_mul(64)?)?;
                        let entry = |e: &[u8]| Some(from_bytes(&e[32..])).filter(|v| v[1..] == [0; 3]).map(|v| (from_bytes(&e[..32]), v[0]));
                        entries.chunks(64).map(entry).collect()
                    };
                    let section = Section { inputs: list(head[0])?, coins: list(head[1])?, mints: list(head[2])?, height: head[3] };
                    let signatures = (0..head[0]).map(|_| Signature::from_bytes(take(SIG_BYTES)?)).collect::<Option<_>>()?;
                    all.push(Some(Signed { section, signatures }));
                }
                _ => return None,
            }
        }
        let state_digest = from_bytes(take(32)?);
        let free = all.split_off(counts[0] as usize).into_iter().flatten().collect();
        rest.is_empty().then_some(PoolBlock { tied: all, free, state_digest })
    }

    /// The header's digest of the pool's bytes.
    pub fn digest(net: &Net, bytes: &[u8]) -> W {
        net.h(TAG_BYTES, &words_of(bytes))
    }

    /// The sections, each with the message that its inputs sign and the value that the shielded pool adds.
    fn sections<'a>(&'a self, net: &Net, b: &Block) -> Vec<(&'a Signed, W, i64)> {
        let tied = self.tied.iter().zip(b.bodies()).filter_map(|(x, y)| Some((x.as_ref()?, y.0.head.txid(net), y.0.head.vbal as i64)));
        tied.chain(self.free.iter().map(|x| (x, x.section.digest(net), 0))).collect()
    }

    /// The mints that the sections name, in order.
    pub fn mints(&self, net: &Net, b: &Block) -> Vec<Mint> {
        self.sections(net, b).iter().flat_map(|x| x.0.section.minted(net, x.1)).collect()
    }
}

#[derive(Clone, Default)]
pub struct Pool {
    /// Unspent coins: key and value by identifier.
    pub coins: WordMap<(W, u64)>,
    /// The value in the shielded pool.
    pub counter: i128,
    /// A running digest of all identifiers made and spent.
    log: W,
    pub issuance: u64,
}

impl Pool {
    pub fn new(issuance: u64) -> Self {
        Pool { issuance, ..Pool::default() }
    }

    pub fn digest(&self, net: &Net) -> W {
        net.h(TAG_STATE, &[self.log, num2(self.counter as u64, self.coins.len() as u64)])
    }

    /// Step 5 of the consensus rules, apart from (4). Returns the new state.
    pub fn next(&self, net: &Net, h: u64, x: &PoolBlock, b: &Block) -> Verdict<Pool> {
        let tied = |(x, y): (&Option<Signed>, (&Body, u64))| {
            Section::tied(net, y.0.head.transparent, y.0.head.id, y.0.head.vbal as i64, x.as_ref().map(|x| &x.section))
        };
        net.need(slot(2), x.tied.len() == b.bodies().count() && x.tied.iter().zip(b.bodies()).all(tied))?;
        net.need(slot(3), b.mints == x.mints(net, b))?;
        let sections = x.sections(net, b);
        let scheme = Scheme::new(&net.chain_id);
        let mut next = self.clone();
        let (mut paid_in, mut paid_out) = (0, 0);
        for (i, (x_i, message, vbal)) in sections.iter().enumerate() {
            let s = &x_i.section;
            let coinbase = i + 1 == sections.len() && !x.free.is_empty() && s.inputs.is_empty();
            net.need(slot(7), s.height == if coinbase { h } else { 0 })?;
            // Without an input or a bundle, a section could recur, and its identifiers with it.
            net.need(LN_ONCE, coinbase || !s.inputs.is_empty() || i < sections.len() - x.free.len())?;
            net.need(LN_FUND, coinbase || s.paid() <= Section::sum(&s.inputs) + *vbal as i128)?;
            for (j, (id, v)) in s.inputs.iter().enumerate() {
                let coin = next.coins.remove(id);
                net.need(LN_ONCE, coin.is_some())?;
                let (key, value) = coin.unwrap_or((ZERO, *v));
                net.need(slot(7), *v == value)?;
                net.need(slot(6), x_i.signatures.get(j).is_some_and(|g| scheme.verify(&key, message, g)))?;
                paid_in += value as i128;
            }
            for (j, coin) in s.coins.iter().enumerate() {
                net.need(LN_ONCE, next.coins.insert(Section::output_id(net, *message, j), *coin).is_none())?;
            }
            paid_out += s.paid();
            next.log = net.h(TAG_STATE, &[next.log, *message, s.digest(net)]);
        }
        let outflow: i128 = b.bodies().map(|y| y.0.head.vbal as i64 as i128 + y.0.fee as i128).sum();
        net.need(LN_POOL, outflow <= self.counter)?;
        net.need(slot(7), paid_out <= paid_in + outflow + self.issuance as i128)?;
        next.counter += b.mints.iter().map(|m| m.v as i128).sum::<i128>() - outflow;
        Ok(next)
    }

    pub fn apply(&self, net: &Net, h: u64, x: &PoolBlock, b: &Block) -> Verdict<Pool> {
        let next = self.next(net, h, x, b)?;
        net.need(slot(4), x.state_digest == next.digest(net))?;
        Ok(next)
    }
}
