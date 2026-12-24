//! Joins the engine's steps with the rounds of a run, at a party and at the coordinator.
use std::sync::Arc;

use crate::End;
use crate::dealt::{Deals, Points, Sizes};
use crate::engine::deal::Both;
use crate::engine::{Data, padded};
use crate::field::Fp;
use crate::hash::{Digest, Stream};
use crate::link::{Link, Received};
use crate::packed::deal::PackedDeals;
use crate::program::Program;
use crate::quorum::Quorum;
use crate::wire::Field;

/// A role that follows the rounds of a run: a party or the coordinator.
pub trait Running: Send {
    fn rid(&self) -> Digest;

    fn quorum(&self) -> &Arc<Quorum>;

    /// Enters the outcome of a check in a party's ledger and returns it. The coordinator keeps no ledger.
    fn noted(&mut self, _check: u32, outcome: Result<(), End>) -> Result<(), End> {
        outcome
    }

    /// The party's link, or none at the coordinator.
    fn link(&self) -> Option<&Link> {
        None
    }

    /// The deals of a packed batch that the coordinator's replay shares among its parties, or none elsewhere.
    fn shared_deals(&self) -> Option<Arc<PackedDeals>> {
        None
    }

    /// The party's entry in the field of revealed values of the next round. Only a dealer has one.
    fn revealed(&self, _program: &Program) -> Vec<u8> {
        Vec::new()
    }

    /// Runs one round, with one entry of data for each field. The coordinator's entries are those of the
    /// fields that it adds.
    fn carry(&mut self, fields: Vec<Field>, data: Data)
    -> impl Future<Output = Result<Received, End>> + Send;
}

impl Running for Link {
    fn rid(&self) -> Digest {
        self.rid
    }

    fn quorum(&self) -> &Arc<Quorum> {
        &self.quorum
    }

    fn noted(&mut self, check: u32, outcome: Result<(), End>) -> Result<(), End> {
        self.note(check, outcome)
    }

    fn link(&self) -> Option<&Link> {
        Some(self)
    }

    fn shared_deals(&self) -> Option<Arc<PackedDeals>> {
        self.deals()
    }

    fn revealed(&self, program: &Program) -> Vec<u8> {
        if !self.quorum.is_dealer(self.place) {
            return Vec::new();
        }
        clearing!(padded(self, program.outbound()))
    }

    async fn carry(&mut self, fields: Vec<Field>, data: Data) -> Result<Received, End> {
        self.exchange(fields, data).await
    }
}

/// Runs the deal in round 2, beside these fields and their data. Returns the party's shares and its program,
/// whose squares are revealed in round 3.
pub async fn deal(
    role: &mut impl Running,
    sizes: &Sizes,
    more: Vec<Field>,
    data: Data,
) -> Result<(Points, Program, Received), End> {
    let deals = sizes.deals();
    let mut fields = deals.fields(role.quorum());
    fields.extend_from_slice(&more);
    let (own, mut all) = dealing(role, &deals);
    append(&mut all, data);
    let received = role.carry(fields, all).await?;
    let mut points = taking(role, &deals, own, &received, sizes.room());
    let program = clearing!(sizes.program(&mut points));
    Ok((points, program, received))
}

/// A party's own deal and its entries of the deal's two fields. The coordinator deals nothing and leaves both
/// entries empty.
fn dealing(role: &impl Running, deals: &Deals) -> (Option<(Both, Both)>, Data) {
    match role.link() {
        Some(link) => {
            let (own, dealt) = clearing!(deals.send(link));
            (Some(own), dealt)
        }
        None => (None, vec![Vec::new(), Vec::new()]),
    }
}

/// A party's shares from its own deal and the received deal. The coordinator holds none.
fn taking(
    role: &impl Running,
    deals: &Deals,
    own: Option<(Both, Both)>,
    received: &Received,
    room: usize,
) -> Points {
    match own {
        Some(own) => match role.link() {
            Some(link) => clearing!(deals.take_at(link, own, received, room)),
            None => Points::default(),
        },
        None => Points::default(),
    }
}

/// One round of a program: first the revealed values, which the program receives, then these fields with
/// their data.
pub async fn reveal_beside(
    role: &mut impl Running,
    program: &mut Program,
    fields: Vec<Field>,
    data: Data,
) -> Result<Received, End> {
    let mut all_fields = Vec::new();
    all_fields.push(Field::revealed(program.waiting()));
    all_fields.extend_from_slice(&fields);
    let mut all_data = Vec::new();
    all_data.push(role.revealed(program));
    append(&mut all_data, data);
    let received = role.carry(all_fields, all_data).await?;
    program.receive(&received.values::<Fp>(0));
    Ok(received)
}

/// Moves the entries of `data` to the end of `all`. A copy would leave each entry in `data`, to be freed
/// without wiping.
pub fn append(all: &mut Data, mut data: Data) {
    for i in 0..data.len() {
        all.push(core::mem::take(&mut data[i]));
    }
}

/// A round that carries revealed values alone.
pub async fn reveal(role: &mut impl Running, program: &mut Program) -> Result<(), End> {
    reveal_beside(role, program, Vec::new(), Data::new()).await?;
    Ok(())
}

/// The 64-byte nonce that a party sends in round 1 of a run, which comes first in its fresh stream.
pub fn nonce(fresh: &mut Stream) -> Vec<u8> {
    clearing!(fresh.bytes::<64>().to_vec())
}
