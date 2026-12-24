//! The first committee of a dealt key, and the record of tags at rest.
use super::*;
use graupel::dealer::Dealt;
use graupel::key::report;
use graupel::stored::{open, seal};

impl Committee {
    /// Records this committee in each share of a dealing, before the dealer writes any record. It refuses an order
    /// above 0, other sizes or numbers than the dealing's, and keys that repeat, are blank or fail the checks of FIPS
    /// 203, since no resharing would admit them. It also refuses unless each share is as the dealer made it: of this
    /// group key, whose handle is the table's hash, with order 0, no origin and no committee yet.
    pub fn register(&self, dealt: &mut Dealt) -> Result<(), Abort> {
        let none = Committee { threshold: self.threshold, order: 0, keys: Vec::new() };
        let as_dealt = report(0, &none.hash(), &dealt.group, &[0; 64]);
        if self.order != 0
            || dealt.group.handle != dealt.group.table
            || dealt.shares.iter().any(|share| share.report() != as_dealt)
            || self.threshold != dealt.group.threshold
            || self.keys.len() != dealt.group.parties as usize
            || self.keys.len() != dealt.shares.len()
            || (0..dealt.shares.len()).any(|k| dealt.shares[k].party() as usize != k + 1)
            || !self.valid()
            || !keys_apart(self, &none)
        {
            return Err(Abort::BadTask);
        }
        dealt.register(&self.hash());
        Ok(())
    }
}

impl NewStored {
    /// The bytes to write at rest: the name of the share that came with the tags, those of encode, and a checksum.
    pub fn sealed(&self, name: &[u8; NAME]) -> Zeroizing<Vec<u8>> {
        let tags = self.encode();
        let mut record = Zeroizing::new(Vec::with_capacity(NAME + tags.len()));
        record.extend_from_slice(name);
        record.extend_from_slice(&tags);
        seal(&record)
    }

    /// Reads what sealed wrote, if it reads whole and bears the name of the loaded share. A host loads by this call.
    pub fn unseal(bytes: &[u8], name: &[u8; NAME]) -> Result<Self, Abort> {
        let record = open(bytes)?;
        if record.len() < NAME || record[..NAME] != *name {
            return Err(Abort::BadTask);
        }
        let tags = Self::decode(&record[NAME..])?;
        if tags.party == name[NAME - 1] { Ok(tags) } else { Err(Abort::BadTask) }
    }
}
