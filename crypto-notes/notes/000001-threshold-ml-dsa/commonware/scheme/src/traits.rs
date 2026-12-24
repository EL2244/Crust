//! Commonware's certificate traits, once for both schemes.

/// Implements the traits for the type `Scheme<P, B>` in scope, which has a field `party` and a method `body` from
/// the subject to the signed body.
macro_rules! certificate_traits {
    (<$life:lifetime, $digest:ident> $subject:ty) => {
        use crate::{List, Signature};
        use chain_core::committee::MAX_MEMBERS;
        use commonware_cryptography::certificate::{
            self, AssemblyError, Attestation, Membership, Scheme as _, Verification, Verifier,
            verify_then_assemble,
        };
        use commonware_parallel::Strategy;
        use commonware_utils::{N3f1, iter::NonEmpty, ordered::Set};
        use rand_core::CryptoRng;

        impl<P: PublicKey, B: Backend> Verifier for Scheme<P, B> {
            type Subject<$life, $digest: Digest> = $subject;
            type Faults = N3f1;
            type PublicKey = P;
            type Certificate = List;

            fn verify_certificate<R, D>(
                &self,
                _: &mut R,
                subject: Self::Subject<'_, D>,
                certificate: &List,
                strategy: &impl Strategy,
            ) -> bool
            where
                R: CryptoRng,
                D: Digest,
            {
                let body = self.body(subject);
                self.party.check_certificate(&body, certificate, strategy)
            }

            /// Signatures are checked one by one, so votes are best checked as they arrive.
            fn is_batchable() -> bool {
                false
            }

            fn max_certificate_size(participants: u32) -> usize {
                List::max_size(participants)
            }

            fn certificate_codec_config(&self) -> usize {
                self.participants().len()
            }

            fn certificate_codec_config_unbounded() -> usize {
                MAX_MEMBERS
            }
        }

        impl<P: PublicKey, B: Backend> certificate::Scheme for Scheme<P, B> {
            type Signature = Signature;

            fn me(&self) -> Option<Membership> {
                self.party.me()
            }

            fn participants(&self) -> &Set<P> {
                self.party.voters().participants()
            }

            fn sign<D: Digest>(&self, subject: Self::Subject<'_, D>) -> Option<Attestation<Self>> {
                let body = self.body(subject);
                let (signer, signature) = self.party.sign(&body)?;
                Some(Attestation { signer, signature: signature.into() })
            }

            fn verify_attestation<R, D>(
                &self,
                _: &mut R,
                subject: Self::Subject<'_, D>,
                attestation: &Attestation<Self>,
                _: &impl Strategy,
            ) -> bool
            where
                R: CryptoRng,
                D: Digest,
            {
                let body = self.body(subject);
                let signature = attestation.signature.get();
                signature.is_some_and(|s| self.party.verify(attestation.signer, &body, s.as_ref()))
            }

            fn verify_attestations<R, D, I>(
                &self,
                _: &mut R,
                subject: Self::Subject<'_, D>,
                attestations: I,
                strategy: &impl Strategy,
            ) -> Verification<Self>
            where
                R: CryptoRng,
                D: Digest,
                I: IntoIterator<Item = Attestation<Self>>,
                I::IntoIter: Send,
            {
                let body = self.body(subject);
                let (verified, mut invalid) =
                    strategy.map_partition_collect_vec(attestations.into_iter(), |a| {
                        let signature = a.signature.get();
                        let valid = signature.is_some_and(|s| self.party.verify(a.signer, &body, s.as_ref()));
                        (a.signer, valid.then_some(a))
                    });
                invalid.sort();
                invalid.dedup();
                Verification::new(verified, invalid)
            }

            fn optimistic_assemble<'a, R, D, I, J>(
                &self,
                rng: &mut R,
                subject: Self::Subject<'_, D>,
                pending: I,
                verified: J,
                strategy: &impl Strategy,
            ) -> Result<List, Verification<Self>>
            where
                R: CryptoRng,
                D: Digest,
                I: IntoIterator<Item = Attestation<Self>>,
                I::IntoIter: ExactSizeIterator + Send,
                J: IntoIterator<Item = &'a Attestation<Self>>,
                J::IntoIter: Send,
            {
                verify_then_assemble::<Self, _, D, _, _>(self, rng, subject, pending, verified, strategy)
            }

            /// Nothing is verified, since the call gets no subject. The caller hands in votes that are verified on one
            /// body, or runs `verify_certificate` on the result.
            fn assemble<I>(&self, attestations: NonEmpty<I>, _: &impl Strategy) -> Result<List, AssemblyError>
            where
                I: Iterator<Item = Attestation<Self>> + Send,
            {
                let mut signed = Vec::new();
                for attestation in attestations {
                    let signer = attestation.signer;
                    match attestation.signature.get() {
                        Some(signature) => signed.push((signer, signature.clone())),
                        None => return Err(AssemblyError::MalformedSignature(signer)),
                    }
                }
                self.party.certificate(signed.into_iter())
            }

            fn is_attributable() -> bool {
                true
            }
        }
    };
}

pub(crate) use certificate_traits;
