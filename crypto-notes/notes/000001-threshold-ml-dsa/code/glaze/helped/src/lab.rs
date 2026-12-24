//! Cheating signers and dropped rules, for tests of soundness. Nothing here runs in fixed time.
use crate::Abort;
use crate::key::Key;
use crate::names;
use pingo::field::Fe;
use pingo::hash::Digest;
use pingo::names::SD;
use pingo::names::cover;
use pingo::names::input;
use pingo::params::Derived;
use pingo::params::FOLD;
use pingo::params::at;
use pingo::relation;
use pingo::relation::Statement;
use pingo::relation::Witness;
pub use pingo::relation::lab::Dropped;
use pingo::stream;

/// Rules for approvers, one bit for each.
pub mod rule {
    /// (A2): V has T_0 members.
    pub const COUNT: u32 = 1;
    /// (A2): its members are holders, and on a closed key signers.
    pub const HOLDERS: u32 = 2;
    /// (A3) and (A4): the role is read from V.
    pub const ROLE: u32 = 4;
    /// A keeper adds a cover for each approver outside the signer set.
    pub const OUTSIDE: u32 = 8;
    /// An approval key reads mu.
    pub const MESSAGE: u32 = 16;
    /// An approval key reads both ends.
    pub const ENDS: u32 = 32;
    /// A keeper adds a cover for each idle helper.
    pub const HELPERS: u32 = 64;
}

/// An approval key with rules left out.
pub fn approval(
    pair: &[u8; 32],
    kid: &Digest,
    mu: &Digest,
    from: usize,
    to: usize,
    without: u32,
) -> [u8; 32] {
    let mu = if without & rule::MESSAGE == 0 { mu } else { &[0; 64] };
    let (from, to) = if without & rule::ENDS == 0 { (from, to) } else { (0, 0) };
    names::approval(pair, kid, mu, from, to)
}

/// How a signer departs from the protocol.
#[derive(Clone, Default)]
pub struct Cheat {
    /// It adds this to each score, and proves on the entries that it gets.
    pub shift: i64,
    /// It adds this to each score by a fault, and then proves as an honest signer does.
    pub slip: i64,
    /// It makes the last entry of a proof longer than the message allows.
    pub long_entry: bool,
    /// The rules for approvers that it leaves out.
    pub without: u32,
    /// It hashes this set into ct in place of V.
    pub hashed: Option<u64>,
    /// The rules of the relation that it leaves out, as prover and as checker.
    pub off: Dropped,
    /// It takes the rotation of this block, attempt and party as void.
    pub void: Option<(usize, usize, usize)>,
    /// It makes its masked kappa longer than the message allows.
    pub long_kappa: bool,
}

fn lift<T: Copy + Into<i128>>(v: &[T]) -> Vec<Fe> {
    v.iter().map(|&x| Fe::signed(x.into())).collect()
}

impl Cheat {
    pub(crate) fn lengthen(&self, masked: &mut [i128]) {
        masked[0] += (self.long_kappa as i128) << 90;
    }

    pub(crate) fn entries(&self, mut x: Vec<i128>) -> Vec<i128> {
        if self.long_entry {
            x[at::SQUARES + 18] = -1 << 100;
        }
        x
    }

    /// V from a request of Reveal, under the tests that are left.
    pub(crate) fn approvers(
        &self,
        key: &Key,
        inside: bool,
        request: &[u8],
        got: Result<u64, Abort>,
    ) -> Result<u64, Abort> {
        if self.without == 0 || got != Err(Abort::Refused) {
            return got;
        }
        let (v, plan) = (u64::from_le_bytes(request[2..10].try_into().unwrap()), &key.group.plan);
        let tests = [
            (rule::COUNT, v.count_ones() as usize == plan.approvers()),
            (rule::HOLDERS, v & !(if plan.is_open() { plan.all() } else { names::all(&key.set) }) == 0),
            (rule::ROLE, ((v >> key.party()) & 1 == 1) == inside),
        ];
        if tests.iter().all(|&(bit, holds)| holds || self.without & bit != 0) { Ok(v) } else { got }
    }

    pub(crate) fn content(
        &self,
        ct: Digest,
        tr: &Digest,
        b: usize,
        mu: &Digest,
        cms: &[u8],
        sum: &Digest,
    ) -> Digest {
        self.hashed.map_or(ct, |v| names::content(tr, b, mu, v, cms, sum))
    }

    /// A keeper's reply to Reveal, with covers left out or made on other keys.
    pub(crate) fn covers(
        &self,
        key: &Key,
        b: usize,
        v: u64,
        ct: &Digest,
        mu: &Digest,
        out: Vec<u8>,
    ) -> Vec<u8> {
        let (g, me) = (&key.group, key.party());
        let keeper = g.slot(b, key.place).is_some_and(|slot| slot <= g.d.row.f);
        let mut sd: [u8; SD] = out.try_into().unwrap();
        for j in (0..g.d.row.n).filter(|j| keeper && (v >> j) & 1 == 1 && !key.set.contains(j)) {
            cover(ct, j, me, &approval(&key.links[j], &g.kid, mu, j, me, 0), &mut sd);
            if self.without & rule::OUTSIDE == 0 {
                cover(ct, j, me, &approval(&key.links[j], &g.kid, mu, j, me, self.without), &mut sd);
            }
        }
        let helps = |p: &usize| g.slot(b, *p).is_none() && (v >> key.order[*p]) & 1 == 0;
        for p in (0..g.d.row.t).filter(|p| keeper && self.without & rule::HELPERS != 0 && helps(p)) {
            let (mut gate, j) = ([0; 32], key.order[p]);
            stream::one("pingo/gate", &key.pairs[p], key.pair(p), &input(ct, &[j, me])).squeeze(&mut gate);
            cover(ct, j, me, &gate, &mut sd);
        }
        sd.to_vec()
    }

    fn drops(&self) -> bool {
        self.off.equations != 0 || self.off.late
    }

    /// The folding with rules left out, or None if all rules hold.
    pub(crate) fn prove(
        &self,
        d: &Derived,
        st: &Statement,
        entries: &[i128],
        w: &Witness,
        masked: &[i128],
        fold: &[Fe],
    ) -> Option<[Fe; FOLD]> {
        if !self.drops() {
            return None;
        }
        let (kappa, sums) = (lift(w.kappa), lift(w.sums));
        Some(relation::lab::prove(d, st, &lift(entries), &kappa, &sums, &lift(masked), fold, self.off))
    }

    /// The point of a check value with rules left out, or None if all rules hold.
    pub(crate) fn point(
        &self,
        d: &Derived,
        st: &Statement,
        masked: &[i128],
        folding: &[Fe; FOLD],
        masks: &[Fe],
        fold: &[Fe],
        kappa: &[Fe],
        sums: &[Fe],
    ) -> Option<Fe> {
        self.drops()
            .then(|| relation::lab::point(d, st, &lift(masked), folding, masks, fold, kappa, sums, self.off))
    }
}
