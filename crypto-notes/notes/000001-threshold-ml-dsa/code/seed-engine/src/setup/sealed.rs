//! The sealed set-up (section 12): draws from a lasting key, ciphertexts in keys and labels, and kept digests.
use super::STACK;
use super::Setup;
use crate::Abort;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::keys::Keys;
use crate::keys::Terms;
use crate::sealed;
use crate::sealed::Birth;
use crate::sealed::Hedge;
use crate::sealed::Process;
use zeroize::Zeroizing;

pub(super) struct Sealing {
    lasting: Zeroizing<Key>,
    birth: Birth,
    /// The names and holders that the process held at the start.
    names: Vec<sealed::Held>,
    /// The digest of the ciphertext toward each holder, and later the digest of the echo.
    held: Zeroizing<Vec<Digest>>,
}

fn digest_of(ciphertext: &[u8]) -> Digest {
    hash::digest("seed-engine/ciphertext", &[ciphertext])
}

impl Sealing {
    pub fn close(&self, keys: Keys) -> Keys {
        sealed::spent(sealed::close(keys, &self.lasting, &self.held, &self.birth))
    }
}

impl Setup {
    /// As new, with the holder's lasting key and its process. The 64 bytes need not be secret. Order on a key of zeros
    /// and on whitened streams. The keys at the end draw no salt until sealed::load has read their stored form.
    pub fn sealed(
        terms: &Terms,
        me: usize,
        kems: &[Vec<u8>],
        own: &[u8; 64],
        (lasting, process): (&Key, &mut Process),
        fresh: &[u8; 64],
    ) -> Result<(Setup, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            #[cfg(feature = "whitened")]
            sealed::unwhitened(terms)?;
            sealed::filled(lasting)?;
            let ((birth, names), mut drawn) = (process.next()?, Zeroizing::new([0u8; 64]));
            let number = birth.number.to_le_bytes();
            let parts: [&[u8]; 5] = [&[me as u8], &terms.encode(), &birth.build, &number, fresh];
            hash::prf(lasting, "seed-engine/sealed-setup", &parts).squeeze(&mut drawn[..]);
            let (mut setup, salt) = Setup::started((terms, None), me, kems, own, &drawn)?;
            let held = Zeroizing::new(vec![[0; 64]; terms.n]);
            let (lasting, names) = (Zeroizing::new(*lasting), names.to_vec());
            setup.sealing = Some(Box::new(Sealing { lasting, birth, names, held }));
            setup.keys.seal = Some(Hedge::blank(terms.n));
            Ok((setup, salt))
        })
    }

    /// A sealed run has another name than a plain one. Used if the process holds it for this holder.
    pub(super) fn rename(&mut self) -> Result<(), Abort> {
        let Some(sealing) = &self.sealing else { return Ok(()) };
        self.keys.name = hash::digest("seed-engine/sealed-name", &[&self.keys.name]);
        if sealing.names.contains(&(self.keys.name, self.keys.me)) { Err(Abort::Used) } else { Ok(()) }
    }

    pub(super) fn sends(&mut self, l: usize, ciphertext: &[u8]) {
        if let Some(sealing) = &mut self.sealing {
            sealing.held[l] = digest_of(ciphertext);
        }
    }

    /// Forms the pair key on the digests of both ciphertexts. The labels of this run then hold their digest.
    pub(super) fn binds(&mut self, l: usize, ciphertext: &[u8], theirs: &Key) {
        let (Some(sealing), Some(seal)) = (&self.sealing, &mut self.keys.seal) else { return };
        let (me, got) = (self.keys.me, digest_of(ciphertext));
        let (sent, mine, name) = (&sealing.held[l], &self.held[l], &self.keys.name);
        let (ends, first, second, low, high) = if me < l {
            ([me as u8, l as u8], sent, &got, mine, theirs)
        } else {
            ([l as u8, me as u8], &got, sent, theirs, mine)
        };
        let both = [*first, *second];
        seal.marks[l] = hash::digest("seed-engine/ciphertexts", &[both.as_flattened()]);
        let mut key = hash::oracle("seed-engine/sealed-pair", &[name, &ends, both.as_flattened(), low, high]);
        key.squeeze(&mut self.keys.pairs[l]);
    }

    pub(super) fn echoes(&mut self, l: usize, both: &Digest) {
        if let Some(sealing) = &mut self.sealing {
            sealing.held[l] = *both;
        }
    }
}
