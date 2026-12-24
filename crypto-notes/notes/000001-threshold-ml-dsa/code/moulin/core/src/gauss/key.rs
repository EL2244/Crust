//! A party's key for the draws of one session.
use crate::hash::{Stream, g_under};
use crate::labels;
use crate::secret::Secret;

/// A draw key: fresh in each session, never shown, and wiped once its draws are made.
pub struct DrawKey(Secret<Vec<u8>>);

impl DrawKey {
    /// The key, from a fresh stream of its own.
    pub fn fresh(mut fresh: Stream) -> Self {
        let mut key = Secret::new(vec![0; 64]);
        clearing_near!(fresh.fill(&mut key));
        Self(key)
    }

    /// Whether either half of the key is all zeros, by one test after all bytes.
    pub fn empty(&self) -> bool {
        let (mut low, mut high) = (0, 0);
        for i in 0..32 {
            low |= self.0[i];
            high |= self.0[32 + i];
        }
        opened!(core::hint::black_box((low == 0) | (high == 0)))
    }

    /// A key of these bytes, for tests.
    #[cfg(any(test, feature = "testing"))]
    pub fn new(key: &[u8; 64]) -> Self {
        Self(Secret::new(key.to_vec()))
    }

    /// The stream G(label, key, name, index). A session reads each stream once.
    pub fn stream(&self, name: &str, index: u16) -> Stream {
        g_under(&self.0, labels::DRAW, &[name.as_bytes(), &index.to_le_bytes()])
    }
}
