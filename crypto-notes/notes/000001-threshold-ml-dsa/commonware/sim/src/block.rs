//! The least application: blocks that carry a payload of a set size.
use crate::{
    charged::{Inline, Metered},
    cpu::HASH,
    fabric::Fabric,
    probe::Probe,
};
use bytes::{BufMut, Bytes};
use commonware_codec::{Buf, Encode, EncodeSize, Error, FixedSize, MaxEncodeSize, Read, ReadExt, Write};
use commonware_consensus::{
    Application, BoundedBlock, Heightable, Viewable,
    marshal::ancestry::Ancestry,
    simplex::types::Context,
    types::{Height, Round, View},
};
use commonware_cryptography::{
    Digest, Digested, Digestible, Hasher, PublicKey,
    certificate::{Scheme, Verifier},
};
use futures::StreamExt;
use std::{
    marker::PhantomData,
    sync::{Arc, atomic::Ordering::Relaxed},
};

/// The greatest size of the length in front of a payload.
const LENGTH: usize = 5;

/// A block of the chain.
pub struct Block<H: Hasher, P: PublicKey> {
    height: Height,
    /// The time of its proposal.
    pub proposed: u64,
    parent: H::Digest,
    context: Context<H::Digest, P>,
    payload: Bytes,
}

impl<H: Hasher, P: PublicKey> Block<H, P> {
    /// The block at height 0.
    pub fn genesis(leader: P) -> Self {
        let none = H::Digest::EMPTY;
        Self {
            height: Height::zero(),
            proposed: 0,
            parent: none,
            context: Context { round: Round::zero(), leader, parent: (View::zero(), none) },
            payload: Bytes::new(),
        }
    }
}

impl<H: Hasher, P: PublicKey> Clone for Block<H, P> {
    fn clone(&self) -> Self {
        Self { context: self.context.clone(), payload: self.payload.clone(), ..*self }
    }
}

impl<H: Hasher, P: PublicKey> Digestible for Block<H, P> {
    type Digest = H::Digest;

    fn digest(&self) -> H::Digest {
        let (context, height, time) = (self.context.encode(), self.height.encode(), self.proposed.encode());
        Metered::<H, HASH>::hash(&[&context, &self.parent, &height, &time, &self.payload])
    }
}

impl<H: Hasher, P: PublicKey> Heightable for Block<H, P> {
    fn height(&self) -> Height {
        self.height
    }
}

impl<H: Hasher, P: PublicKey> commonware_consensus::Block for Block<H, P> {
    fn parent(&self) -> H::Digest {
        self.parent
    }
}

impl<H: Hasher, P: PublicKey> BoundedBlock for Block<H, P> {
    fn max_encode_size(most: &usize) -> usize {
        let head = Height::MAX_ENCODE_SIZE + u64::SIZE + H::Digest::SIZE;
        head + Context::<H::Digest, P>::MAX_ENCODE_SIZE + LENGTH + most
    }
}

impl<H: Hasher, P: PublicKey> EncodeSize for Block<H, P> {
    fn encode_size(&self) -> usize {
        let head = self.height.encode_size() + u64::SIZE + H::Digest::SIZE;
        head + self.context.encode_size() + self.payload.encode_size()
    }
}

impl<H: Hasher, P: PublicKey> Write for Block<H, P> {
    fn write(&self, out: &mut impl BufMut) {
        self.height.write(out);
        self.proposed.write(out);
        self.parent.write(out);
        self.context.write(out);
        self.payload.write(out);
    }
}

impl<H: Hasher, P: PublicKey> Read for Block<H, P> {
    /// The greatest size of the payload.
    type Cfg = usize;

    fn read_cfg(input: &mut impl Buf, most: &usize) -> Result<Self, Error> {
        Ok(Self {
            height: Height::read(input)?,
            proposed: u64::read(input)?,
            parent: H::Digest::read(input)?,
            context: Context::read(input)?,
            payload: Bytes::read_cfg(input, &(..=*most).into())?,
        })
    }
}

/// Proposes a block at once, and accepts each block whose payload has the set size.
pub struct App<H, S> {
    payload: Bytes,
    fabric: Arc<Fabric>,
    probe: Arc<Probe>,
    types: PhantomData<fn() -> (H, S)>,
}

impl<H, S> App<H, S> {
    /// An application with payloads of this size.
    pub fn new(size: usize, fabric: Arc<Fabric>, probe: Arc<Probe>) -> Self {
        Self { payload: vec![0x5a; size].into(), fabric, probe, types: PhantomData }
    }
}

impl<H, S> Clone for App<H, S> {
    fn clone(&self) -> Self {
        Self {
            payload: self.payload.clone(),
            fabric: self.fabric.clone(),
            probe: self.probe.clone(),
            types: PhantomData,
        }
    }
}

impl<E: Send + 'static, H: Hasher, S: Scheme> Application<E> for App<H, S> {
    type SigningScheme = S;
    type Context = Context<H::Digest, <S as Verifier>::PublicKey>;
    type Block = Block<H, <S as Verifier>::PublicKey>;
    type Input = ();

    async fn propose(
        &mut self,
        (_, context): (E, Self::Context),
        mut ancestry: impl Ancestry<Self::Block>,
        _: (),
    ) -> Option<Digested<Self::Block>> {
        let below = ancestry.next().await?;
        self.probe.led.store(context.view().get(), Relaxed);
        let block = Block {
            height: below.inner().height.next(),
            proposed: self.fabric.now(),
            parent: below.digest(),
            context,
            payload: self.payload.clone(),
        };
        Some(Digested::compute(block, &Inline).await)
    }

    async fn verify(&mut self, _: (E, Self::Context), ancestry: impl Ancestry<Self::Block>) -> bool {
        ancestry.peek().is_some_and(|block| block.inner().payload.len() == self.payload.len())
    }
}
