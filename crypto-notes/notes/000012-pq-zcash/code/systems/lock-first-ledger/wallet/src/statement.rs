//! The public data: the statement with its digest d, and the string aux that ties the two parts together.
use crate::hash::{h, Dom};
use crate::{OUTPUTS, SLOTS};
use base::Dg;

pub const EXACT: u64 = 0;
pub const DEADLINE: u64 = 1;
pub const AUDIT: u64 = 2;

/// Denial data. All fields are zero when present is zero. second = 1 names the entry's second value.
#[derive(Clone, Default)]
pub struct Denial {
    pub present: u64,
    pub epoch: u64,
    pub entry: [Dg; 2],
    pub sd: Dg,
    pub slot: u64,
    pub tag: [u64; 2],
    pub second: u64,
    pub late: u64,
}

/// The fields of the statement that R1 to R6 read. The digest sd binds the rest of the effects:
/// caps, expiry and transparent inputs and outputs. The outflow is flow_out - flow_in.
#[derive(Clone, Default)]
pub struct Statement {
    pub sd: Dg,
    pub anchor: Dg,
    pub mode: u64,
    pub anchor_height: u64,
    pub epoch: u64,
    pub entries: [[Dg; 2]; SLOTS],
    pub tags: [[u64; 2]; SLOTS],
    pub outputs: [Dg; OUTPUTS],
    pub flow_out: u64,
    pub flow_in: u64,
    pub denial: Denial,
}

impl Statement {
    pub fn words(&self) -> Vec<u64> {
        let d = &self.denial;
        [
            &self.sd[..], &self.anchor, &[self.mode, self.anchor_height, self.epoch],
            &self.entries.concat().concat(), &self.tags.concat(), &self.outputs.concat(),
            &[self.flow_out, self.flow_in, d.present, d.epoch], &d.entry.concat(), &d.sd,
            &[d.slot], &d.tag, &[d.second, d.late],
        ].concat()
    }
    pub fn digest(&self) -> Dg {
        h(Dom::Statement, &self.words())
    }
}

/// One link commitment for each slot and one for R6, then the fields that the device reads.
#[derive(Clone, Default)]
pub struct Aux {
    pub links: [Dg; SLOTS + 1],
    pub mode: u64,
    pub sd: Dg,
    pub tags: [[u64; 2]; SLOTS],
    pub denied_sd: Dg,
    pub denied_slot: u64,
    pub denied_tag: [u64; 2],
}

impl Aux {
    pub fn words(&self) -> Vec<u64> {
        [
            &self.links.concat()[..], &[self.mode], &self.sd, &self.tags.concat(),
            &self.denied_sd, &[self.denied_slot], &self.denied_tag,
        ].concat()
    }
    /// The public words of the device proof.
    pub fn digest(&self) -> Dg {
        h(Dom::Aux, &self.words())
    }
}

/// The public words of the host proof, which the verifier computes from d and aux.
pub fn host_public(d: &Dg, aux: &Aux) -> Dg {
    h(Dom::Public, &[*d, aux.digest()].concat())
}
