//! What a coordinator does with the answers of the two rounds.

use crate::record::A;
use crate::sign::Digests;
use crate::{Presignature, Share, Ticket};
use mqom::challenge::Challenge;
use mqom::{PublicKey, tree};
use tf_core::Gf128;
use tf_net::{Error, Result, ensure};

const OTHER_SET: Error = Error::Refused("the presignature is for another parameter set");

fn ensure_valid(passed: bool) -> Result<()> {
    ensure(passed, "verification of the combined signature")
}

impl Presignature {
    /// From the [`round1`](crate::round1) shares of a whole quorum, the ticket of each of the signers, in order of
    /// identity. A wrong share gives wrong tickets, which signers reject.
    pub fn tickets(&self, key: &PublicKey, message: &[u8], shares: &[Share]) -> Result<Vec<Ticket>> {
        let digests = Digests::new(key, message);
        let values =
            self.sharing.recover(&self.shared_ticket, |shared| digests.evaluate(shared), shares, true)?;
        let mut tickets = Vec::with_capacity(values.len() - A);
        for i in A..values.len() {
            tickets.push(Ticket { a: [values[0], values[1], values[2], values[3]], mac: values[i] });
        }
        Ok(tickets)
    }

    /// From any right ticket and the [`round2`](crate::round2) shares of at least `t` signers, the verified signature.
    pub fn combine(
        &self,
        key: &PublicKey,
        message: &[u8],
        ticket: &Ticket,
        shares: &[Share],
    ) -> Result<Vec<u8>> {
        let challenge = Digests::new(key, message).challenge(key, self.public.states(), &ticket.a)?;
        self.assemble(key, message, ticket, &challenge, shares)
    }

    pub(crate) fn assemble(
        &self,
        key: &PublicKey,
        message: &[u8],
        ticket: &Ticket,
        challenge: &Challenge,
        shares: &[Share],
    ) -> Result<Vec<u8>> {
        if self.shared_table.len() != self.sharing.corrected() * key.set().table_rows() {
            return Err(OTHER_SET);
        }
        let select = |table: &[Gf128]| tree::select(key.set(), challenge.leaves(), table);
        let selected = self.sharing.recover(&self.shared_table, select, shares, false)?;
        let signature = self.public.encode(&ticket.a, challenge, &selected);
        ensure_valid(key.verify(message, &signature))?;
        Ok(signature)
    }
}
