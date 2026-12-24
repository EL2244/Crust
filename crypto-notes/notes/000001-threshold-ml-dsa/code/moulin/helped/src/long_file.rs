//! The key file in six rounds among all holders. These rounds identify cheaters as on any other message.
use moulin_majority::channel::same;
use moulin_majority::committee::{Share, Shared};
use moulin_majority::prepare::placed;
use moulin_majority::sign::Signing;
use moulin_majority::{Abort, key_file, require};

use crate::committee::whole;
use crate::deposit::{LONG, Long, Ready};

impl Ready {
    /// The first step on the key file of the batch's sharing. It needs 2f + 1 holders, and it erases the MAC
    /// material of the attempts that it spends.
    pub(crate) fn filed_long(
        &mut self,
        numbers: &[u8],
        on: &Shared,
        old: &[u8],
    ) -> Result<(Signing, Vec<u8>), Abort> {
        require(self.batch.ch.group.old.len() > 2 * self.batch.ch.group.f, Abort::Task)?;
        require(self.serves(on), Abort::Task)?;
        let message = key_file::message(&key_file::report(on, old));
        let spent = key_file::spend(&mut self.batch, numbers, &message, &[LONG])?;
        for i in 0..if self.guards.is_empty() { 0 } else { numbers.len() } {
            self.guards[numbers[i] as usize] = None;
        }
        Ok(Signing::start(spent))
    }

    /// That step at a holder, on its own share and a batch of that share. The request must name batch, attempts, file
    /// and kind.
    fn own_long(&mut self, request: &[u8], share: &Share, old: &[u8]) -> Result<(Long, Vec<u8>), Abort> {
        let ch = &self.batch.ch;
        require(whole(share) && share.public.committee.admits(&ch.group.old), Abort::Task)?;
        require(same(&placed(share, &ch.group), &ch.pair_keys), Abort::Task)?;
        let numbers = self.asked(request, &share.public, old, LONG)?;
        let (signing, first) = self.filed_long(&numbers, &share.public, old)?;
        Ok((Long(signing), first))
    }

    /// Starts the phase at a signer. As for four rounds, the caller has seen confirm pass on this sharing, and gives
    /// the old name from its approval. A helper refuses.
    pub fn sign_own_file_long(
        &mut self,
        request: &[u8],
        share: &Share,
        old: &[u8],
    ) -> Result<(Long, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(self.batch.ch.among(&self.signers), Abort::Task)?;
            self.own_long(request, share, old)
        })
    }

    /// Starts it at a helper, which needs neither confirm nor an approval of the file. A signer refuses.
    pub fn help_own_file_long(
        &mut self,
        request: &[u8],
        share: &Share,
        old: &[u8],
    ) -> Result<(Long, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(!self.batch.ch.among(&self.signers), Abort::Task)?;
            self.own_long(request, share, old)
        })
    }
}
