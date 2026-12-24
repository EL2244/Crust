//! The coordinator's side of signing. It adds its own share from the hand-off to the signers' messages, claims E* and
//! then psi* and psi'*, runs the public test, reads each g_i from the locks, removes G from the mask, and assembles a
//! stock ML-DSA-65 signature. The coordinator is not trusted: on a false claim V*, lock i reads g_i + <K_i, V(c*) - V*>,
//! which needs K_i, so the coordinator cannot remove G and the mask stays hidden (the proof, section 5, step 5).
use crate::extension::F11;
use crate::field::{add, mul, sub};
use crate::hand_off::Handed;
use crate::hash::Digest;
use crate::key::{E_VALUES, M_VALUES, N1, N2, Public, SET};
use crate::public_test::{response, signature, test, w1_of};
use crate::sign::{
    AT_E, AT_M, AT_TAGS, AT_X, AT_XI, challenge, digits_of, first_link, next_link, request_one,
};
use crate::sign::{request_three, request_two, unlocking};
use crate::wire::{Abort, Reader};
use alloc::vec::Vec;
use mldsa::ring::Poly;
use mldsa::{hash, sample};

/// 292 + 1024 * 292: the offset that makes both values of a packed pair of the mask lie on [0, 575].
const MASK_OFFSET: u32 = 292 + 1024 * 292;

/// The 1,280 values of m, as field elements, from 640 packed pairs m_{2g} + 1024 m_{2g+1}.
pub fn unpack_mask(packed: &[u32]) -> Vec<u32> {
    let mut m = Vec::with_capacity(N1);
    for g in 0..packed.len() {
        // With 292 added to each value, both lie on [0, 575], so the sum has two digits of base 1024.
        let u = add(packed[g], MASK_OFFSET);
        m.push(sub(u % 1024, 292));
        m.push(sub(u / 1024, 292));
    }
    m
}

/// One attempt as the coordinator runs it.
pub struct Session {
    label: Digest,
    group: u32,
    lane: u32,
    signers: Vec<u32>,
    mu: [u8; 64],
    d_low: Vec<u32>,
    share: Vec<u32>,
    chain: Digest,
    e: Vec<u32>,
    w1: Vec<u32>,
    c_tilde: [u8; 64],
    c_hat: Poly,
    psi: Vec<u32>,
    psi2: Vec<u32>,
}

/// Each signer's message as n values, or Malformed.
fn read_all(replies: &[Vec<u8>], n: usize) -> Result<Vec<Vec<u32>>, Abort> {
    let mut out = Vec::with_capacity(replies.len());
    let mut ok = true;
    for q in 0..replies.len() {
        let mut r = Reader::new(&replies[q]);
        match r.values(n) {
            Ok(v) => {
                if r.end().is_err() {
                    ok = false;
                }
                out.push(v);
            }
            Err(_) => ok = false,
        }
    }
    if ok { Ok(out) } else { Err(Abort::Malformed) }
}

impl Session {
    /// The attempt in lane s of the group at place p of a hand-off, on the formatted message M', and the request of
    /// round 1 for all signers. It refuses a place or lane that does not exist and a void lane.
    pub fn open(
        public: &Public,
        handed: &Handed,
        place: usize,
        lane: usize,
        formatted: &[u8],
    ) -> Result<(Session, Vec<u8>), Abort> {
        if place >= handed.shares.len() || lane >= handed.shares[place].len() || handed.void[place][lane] {
            return Err(Abort::Rule);
        }
        let group = handed.request.groups[place];
        let session = Session {
            label: handed.label,
            group,
            lane: lane as u32,
            signers: handed.request.signers.clone(),
            mu: hash::mu_internal(&public.stock.tr, formatted),
            d_low: handed.d_low[place][lane].clone(),
            share: handed.shares[place][lane].clone(),
            chain: first_link(&handed.label, group, lane as u32, formatted),
            e: Vec::new(),
            w1: Vec::new(),
            c_tilde: [0; 64],
            c_hat: [0; 256],
            psi: Vec::new(),
            psi2: Vec::new(),
        };
        let request = request_one(&handed.label, group, lane as u32, formatted);
        Ok((session, request))
    }

    /// The sum of the signers' messages of n values, one for each signer in the order of S.
    fn sum(&self, replies: &[Vec<u8>], n: usize) -> Result<Vec<u32>, Abort> {
        if replies.len() != self.signers.len() {
            return Err(Abort::Malformed);
        }
        let parts = read_all(replies, n)?;
        let mut out = alloc::vec![0u32; n];
        for q in 0..parts.len() {
            for c in 0..n {
                out[c] = add(out[c], parts[q][c]);
            }
        }
        Ok(out)
    }

    /// E from the messages of round 1 and the coordinator's share.
    pub fn sum_one(&self, replies: &[Vec<u8>]) -> Result<Vec<u32>, Abort> {
        let mut e = self.sum(replies, E_VALUES)?;
        for c in 0..E_VALUES {
            e[c] = add(e[c], self.share[AT_E + c]);
        }
        Ok(e)
    }

    /// Claims E*, which fixes w1* and c*, and gives the request of round 2.
    pub fn claim_one(&mut self, e: &[u32]) -> Result<Vec<u8>, Abort> {
        if e.len() != E_VALUES {
            return Err(Abort::Malformed);
        }
        let digits = digits_of(e);
        self.w1 = w1_of(&self.d_low, &digits);
        let (c_tilde, c_hat) = challenge(&self.mu, &self.w1);
        self.c_tilde = c_tilde;
        self.c_hat = c_hat;
        self.chain = next_link(&self.chain, e);
        self.e = e.to_vec();
        Ok(request_two(&self.label, self.group, self.lane, e))
    }

    /// psi(c*) and psi'(c*) from the messages of round 2, the coordinator's share and the public term -16 c t.
    pub fn sum_two(&self, public: &Public, replies: &[Vec<u8>]) -> Result<(Vec<u32>, Vec<u32>), Abort> {
        if self.e.len() != E_VALUES {
            return Err(Abort::Step);
        }
        let both = self.sum(replies, N1 + N2)?;
        let ct = public.ct(&self.c_hat);
        let mut psi = Vec::with_capacity(N1);
        for c in 0..N1 {
            psi.push(add(both[c], self.share[AT_XI + c]));
        }
        let mut psi2 = Vec::with_capacity(N2);
        for c in 0..N2 {
            psi2.push(sub(add(both[N1 + c], self.share[AT_X + c]), mul(16, ct[c])));
        }
        Ok((psi, psi2))
    }

    /// Claims psi* and psi'*, and gives the request of round 3 with the test's verdict on the claims. An honest
    /// coordinator stops on a fail; signers refuse round 3 then in any case.
    pub fn claim_two(
        &mut self,
        public: &Public,
        psi: &[u32],
        psi2: &[u32],
    ) -> Result<(Vec<u8>, bool), Abort> {
        if self.e.len() != E_VALUES || psi.len() != N1 || psi2.len() != N2 {
            return Err(Abort::Step);
        }
        let passes = test(&self.d_low, &self.w1, psi, psi2, &public.ct0(&self.c_hat));
        let mut claim = psi.to_vec();
        claim.extend_from_slice(psi2);
        self.chain = next_link(&self.chain, &claim);
        self.psi = psi.to_vec();
        self.psi2 = psi2.to_vec();
        Ok((request_three(&self.label, self.group, self.lane, psi, psi2), passes))
    }

    /// The honest step after round 1: E* is the sum.
    pub fn round_two(&mut self, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let e = self.sum_one(replies)?;
        self.claim_one(&e)
    }

    /// The honest step after round 2: the claims are the sums, and a failed test ends the attempt. The signers then
    /// drop it by Signer::close, or on the request that claim_two gives.
    pub fn round_three(&mut self, public: &Public, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let (psi, psi2) = self.sum_two(public, replies)?;
        let (request, passes) = self.claim_two(public, &psi, &psi2)?;
        if passes { Ok(request) } else { Err(Abort::Failed) }
    }

    /// From the messages of round 3: the sum of the masked shares of m, and lock i for each signer i of S.
    pub fn locks(&self, replies: &[Vec<u8>]) -> Result<(Vec<u32>, Vec<F11>), Abort> {
        if self.psi.len() != N1 {
            return Err(Abort::Step);
        }
        let t = self.signers.len();
        let all = self.sum(replies, M_VALUES + 11 * t)?;
        let mut masked = Vec::with_capacity(M_VALUES);
        for c in 0..M_VALUES {
            masked.push(add(all[c], self.share[AT_M + c]));
        }
        let mut locks = Vec::with_capacity(t);
        for q in 0..t {
            let sum = F11::at(&all, M_VALUES + 11 * q);
            locks.push(sum.plus(F11::at(&self.share, AT_TAGS + 11 * q)));
        }
        Ok((masked, locks))
    }

    /// The mask m, 1,280 values as field elements: it reads g_i as lock i and removes G(d_3, i, g_i) for each i.
    /// On false claims the locks read wrong and so does m.
    pub fn unlock(&self, replies: &[Vec<u8>]) -> Result<Vec<u32>, Abort> {
        let (mut packed, locks) = self.locks(replies)?;
        for q in 0..self.signers.len() {
            let hide = unlocking(&self.chain, self.signers[q], &locks[q]);
            for c in 0..M_VALUES {
                packed[c] = sub(packed[c], hide[c]);
            }
        }
        Ok(unpack_mask(&packed))
    }

    /// The chain digest of the attempt: d_3 once the claims of round 3 are made.
    pub fn chain(&self) -> Digest {
        self.chain
    }

    /// The signature from the messages of round 3, or Signature if the opened values give none.
    pub fn finish(&self, public: &Public, replies: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        let m = self.unlock(replies)?;
        let z = response(&self.psi, &m);
        let c = sample::challenge(SET, &self.c_tilde);
        match signature(&public.stock.a, &public.t1, &self.c_tilde, &c, &z, &self.w1) {
            Some(sig) => Ok(sig),
            None => Err(Abort::Signature),
        }
    }

    /// The claimed challenge hash.
    pub fn c_tilde(&self) -> [u8; 64] {
        self.c_tilde
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::of_signed;
    use crate::hand_off::pack_mask;

    #[test]
    fn masks_pack_and_unpack() {
        let mut m = Vec::new();
        for c in 0..N1 {
            m.push(of_signed((c as i64 * 37) % 576 - 292));
        }
        m[0] = of_signed(-292);
        m[1] = of_signed(283);
        assert_eq!(unpack_mask(&pack_mask(&m)), m);
        // A control: a value past the range comes back as another value.
        m[2] = of_signed(800);
        assert_ne!(unpack_mask(&pack_mask(&m)), m);
    }
}
