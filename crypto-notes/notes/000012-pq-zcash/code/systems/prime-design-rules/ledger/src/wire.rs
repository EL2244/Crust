//! The wire format ("Formats and checks"). The rules fix the bundle part and an output. Around them a transaction is
//! format, network, branch, lock and expiry (4 bytes each), the inputs, the outputs and the bundle part.
//! An input is its id and a kind byte. Kind 1 adds amount (8 bytes), salt, upgrade word, scheme, t, n (1 byte each),
//! least height (4), t seats (1 each), for each of the n seats a key or a digest, and t signatures.
use crate::check::{need, Checked, Refusal};
use crate::coin::{key_digest, Policy, Record, Scheme, Signer, COINBASE, OUTPUT};
use crate::notes::ROOM;
use crate::tx::*;
use crate::word::{ascending, distinct, from_bytes, to_bytes, Word, MAX, ZERO};

/// Input that no rule can give a meaning: it ends early, a tag selects no layout, or a count does not fit.
pub const MALFORMED: Refusal = Refusal("malformed");

pub fn put_size(out: &mut Vec<u8>, n: usize) {
    match n {
        0..=252 => out.push(n as u8),
        253..=0xffff => {
            out.push(253);
            out.extend((n as u16).to_le_bytes());
        }
        _ => {
            out.push(254);
            out.extend(u32::try_from(n).unwrap().to_le_bytes());
        }
    }
}

fn put_words(out: &mut Vec<u8>, words: &[Word]) {
    for w in words {
        out.extend(to_bytes(w));
    }
}

/// An input without its id.
pub fn record_bytes(input: &Input) -> Vec<u8> {
    let Some(r) = &input.record else { return vec![COINBASE] };
    let p = &r.policy;
    let mut out = vec![OUTPUT];
    out.extend(r.amount.to_le_bytes());
    put_words(&mut out, &[r.salt, r.uw]);
    out.extend([p.scheme as u8, p.t, p.digests.len() as u8]);
    out.extend(p.least_height.to_le_bytes());
    out.extend(r.signers.iter().map(|s| s.seat));
    for (seat, digest) in p.digests.iter().enumerate() {
        match r.signers.iter().find(|s| s.seat as usize == seat) {
            Some(s) => out.extend(&s.key),
            None => out.extend(to_bytes(digest)),
        }
    }
    for s in &r.signers {
        out.extend(&s.signature);
    }
    out
}

/// The flag byte and the body.
pub fn body_bytes(bundle: Option<&Bundle>) -> Vec<u8> {
    let Some(bundle) = bundle else { return vec![0] };
    let (b, x) = (&bundle.body, &bundle.body.effects);
    let mut out = vec![if bundle.stamp.is_some() { 1 } else { 2 }];
    out.extend(x.vbal.to_le_bytes());
    put_size(&mut out, x.rks.len());
    put_words(&mut out, &x.rks);
    put_words(&mut out, &[x.fcw]);
    put_size(&mut out, x.memo.len());
    out.extend(&x.memo);
    put_words(&mut out, b.pairs.as_flattened());
    out.extend(b.fee.to_le_bytes());
    put_words(&mut out, &[b.change]);
    out
}

pub fn stamp_bytes(s: &StampPart) -> Vec<u8> {
    let mut out = vec![];
    put_words(&mut out, &[s.anchor, s.ct]);
    put_size(&mut out, s.guests.len());
    put_words(&mut out, &s.guests);
    put_size(&mut out, s.proof.len());
    out.extend(&s.proof);
    out
}

pub fn tx_bytes(tx: &Tx) -> Vec<u8> {
    let mut out = vec![];
    for x in [tx.format, tx.network, tx.branch, tx.lock, tx.expiry] {
        out.extend(x.to_le_bytes());
    }
    put_size(&mut out, tx.inputs.len());
    for i in &tx.inputs {
        put_words(&mut out, &[i.id]);
        out.extend(record_bytes(i));
    }
    put_size(&mut out, tx.outputs.len());
    for o in &tx.outputs {
        put_words(&mut out, &[o.owner]);
        out.extend(o.value.to_le_bytes());
    }
    out.extend(body_bytes(tx.bundle.as_ref()));
    if let Some(s) = tx.stamp() {
        out.extend(stamp_bytes(s));
    }
    out
}

/// The count and the transactions of a block.
pub fn block_bytes(txs: &[Tx]) -> Vec<u8> {
    let mut out = vec![];
    put_size(&mut out, txs.len());
    for tx in txs {
        out.extend(tx_bytes(tx));
    }
    out
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Checked<&'a [u8]> {
        let (head, rest) = self.0.split_at_checked(n).ok_or(MALFORMED)?;
        self.0 = rest;
        Ok(head)
    }

    fn array<const N: usize>(&mut self) -> Checked<[u8; N]> {
        Ok(self.take(N)?.try_into().unwrap())
    }

    fn byte(&mut self) -> Checked<u8> {
        Ok(self.take(1)?[0])
    }

    fn u32(&mut self) -> Checked<u32> {
        Ok(u32::from_le_bytes(self.array()?))
    }

    fn u64(&mut self) -> Checked<u64> {
        Ok(u64::from_le_bytes(self.array()?))
    }

    fn word(&mut self) -> Checked<Word> {
        Ok(from_bytes(&self.array()?))
    }

    fn size(&mut self) -> Checked<usize> {
        let (n, least) = match self.byte()? {
            253 => (u16::from_le_bytes(self.array()?) as u64, 253),
            254 => (self.u32()? as u64, 1 << 16),
            255 => (self.u64()?, 1 << 32),
            n => (n as u64, 0),
        };
        need("wire.shortest", n >= least)?;
        usize::try_from(n).or(Err(MALFORMED))
    }

    fn blob(&mut self) -> Checked<Vec<u8>> {
        let n = self.size()?;
        Ok(self.take(n)?.to_vec())
    }

    /// Every entry takes at least one byte, so a false count ends at the end of the input.
    fn many<T>(&mut self, n: usize, mut f: impl FnMut(&mut Self) -> Checked<T>) -> Checked<Vec<T>> {
        (0..n).map(|_| f(self)).collect()
    }

    fn counted<T>(&mut self, f: impl FnMut(&mut Self) -> Checked<T>) -> Checked<Vec<T>> {
        let n = self.size()?;
        self.many(n, f)
    }

    fn input(&mut self) -> Checked<Input> {
        let id = self.word()?;
        match self.byte()? {
            COINBASE => return Ok(Input { id, record: None }),
            OUTPUT => {}
            _ => return Err(MALFORMED),
        }
        let (amount, salt, uw) = (self.u64()?, self.word()?, self.word()?);
        let scheme = Scheme::from_number(self.byte()?).ok_or(MALFORMED)?;
        let (t, n, least_height) = (self.byte()?, self.byte()?, self.u32()?);
        let seats = self.take(t as usize)?;
        if seats.iter().any(|s| *s >= n) {
            return Err(MALFORMED);
        }
        let mut keys = vec![];
        let mut digests = vec![];
        for seat in 0..n {
            let key = if seats.contains(&seat) { Some(self.take(scheme.key_len())?) } else { None };
            digests.push(key.map_or_else(|| self.word(), |k| Ok(key_digest(k)))?);
            keys.push(key);
        }
        let mut signers = vec![];
        for &seat in seats {
            let signature = self.take(scheme.signature_len())?.to_vec();
            signers.push(Signer { seat, key: keys[seat as usize].unwrap().to_vec(), signature });
        }
        let policy = Policy { scheme, t, least_height, digests };
        Ok(Input { id, record: Some(Record { amount, salt, uw, policy, signers }) })
    }

    fn bundle(&mut self) -> Checked<Option<Bundle>> {
        let flag = self.byte()?;
        need("wire.flag", flag <= 2)?;
        if flag == 0 {
            return Ok(None);
        }
        let vbal = self.u64()? as i64;
        let rks = self.counted(Self::word)?;
        let n = rks.len();
        let effects = Effects { vbal, rks, fcw: self.word()?, memo: self.blob()? };
        let pairs = self.many(n, |r| Ok([r.word()?, r.word()?]))?;
        let body = Body { effects, pairs, fee: self.u64()?, change: self.word()? };
        need("body.vbal", vbal.unsigned_abs() <= MAX)?;
        need("body.fee", body.fee <= MAX)?;
        need("body.no-action", n > 0 || vbal == 0)?;
        need("body.rk-order", ascending(&body.effects.rks))?;
        need("body.size", 2 * n + 1 < ROOM)?;
        need("body.nonzero", body.tachygrams().all(|w| w != ZERO))?;
        need("body.distinct", distinct(body.tachygrams()))?;
        if flag != 1 {
            return Ok(Some(Bundle { body, stamp: None }));
        }
        let stamp = StampPart {
            anchor: self.word()?,
            ct: self.word()?,
            guests: self.counted(Self::word)?,
            proof: self.blob()?,
        };
        need("stamp.guest-order", ascending(&stamp.guests))?;
        need("stamp.size", 2 * n + stamp.guests.len() + 1 < ROOM)?;
        Ok(Some(Bundle { body, stamp: Some(stamp) }))
    }

    fn tx(&mut self) -> Checked<Tx> {
        Ok(Tx {
            format: self.u32()?,
            network: self.u32()?,
            branch: self.u32()?,
            lock: self.u32()?,
            expiry: self.u32()?,
            inputs: self.counted(Self::input)?,
            outputs: self.counted(|r| Ok(Output { owner: r.word()?, value: r.u64()? }))?,
            bundle: self.bundle()?,
        })
    }
}

/// Parses a count and that many transactions.
pub fn parse_block(bytes: &[u8]) -> Checked<Vec<Tx>> {
    let mut r = Reader(bytes);
    let txs = r.counted(Reader::tx)?;
    need("wire.trailing", r.0.is_empty())?;
    Ok(txs)
}

pub fn parse_tx(bytes: &[u8]) -> Checked<Tx> {
    let mut r = Reader(bytes);
    let tx = r.tx()?;
    need("wire.trailing", r.0.is_empty())?;
    Ok(tx)
}
