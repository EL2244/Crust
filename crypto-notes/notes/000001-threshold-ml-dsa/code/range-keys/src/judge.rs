//! The judge of a complaint, for a reader that did not relay it. It keeps no state and reads public values alone.
use crate::keygen::JOIN;
use crate::shape::{Group, SEAL_LEN, Shape};
use crate::wire::equal;
use crate::{Terms, deal, ext, label};

/// A complaint of round 4 with all that it rests on. Each field may come from any source.
pub struct Complaint {
    /// The shape of the session.
    pub shape: Shape,
    /// Its terms.
    pub terms: Terms,
    /// Its N lives.
    pub lives: Vec<u8>,
    /// The number of the dealer.
    pub dealer: usize,
    /// The number of the party that complains.
    pub sender: usize,
    /// The N digests of the dealer's keys.
    pub keys: Vec<u8>,
    /// The dealer's signature of round 2, which binds these digests to the session.
    pub signature: Vec<u8>,
    /// The dealer's header.
    pub header: Vec<u8>,
    /// The seal on the header.
    pub seal: Vec<u8>,
    /// The parcel of the sender.
    pub parcel: Vec<u8>,
    /// The seed that the sender shows.
    pub seed: [u8; 64],
}

impl Complaint {
    /// Whether the numbers are two places of the list, the shape is in range and each field has its length.
    fn sized(&self, group: &Group) -> bool {
        let (i, l, n) = (self.dealer, self.sender, group.n);
        if i < 1 || i > n || l < 1 || l > n || i == l {
            return false;
        }
        if !self.shape.fits(group) || self.terms.note.len() > 255 {
            return false;
        }
        self.lives.len() == 64 * n
            && self.keys.len() == 64 * n
            && self.signature.len() == group.list.set.sig_len()
            && self.header.len() == group.header_len()
            && self.seal.len() == SEAL_LEN
            && self.parcel.len() == deal::parcel_len(group, &self.shape, i, l)
    }

    /// Whether the complaint convicts the key that the list holds at the place of the dealer. The group is the judge's
    /// own. A false result names nobody, since a dealer may seal two headers. The work grows with the shape, once the
    /// dealer's two signatures have passed.
    #[must_use]
    pub fn convicts(&self, group: &Group) -> bool {
        if !self.sized(group) {
            return false;
        }
        let (i, l) = (self.dealer, self.sender);
        let shape = self.shape.encode();
        let sid = label::session(&group.name(), &group.rule(), &shape, &self.lives, &self.terms.encode());
        let joined = label::join(&sid, i as u8, &self.keys);
        if !nilas::ext::verify(group.list.set, group.list.key(i as u8), &JOIN, &joined, &self.signature) {
            return false;
        }
        if !deal::sealed(&sid, i, &self.lives[64 * (i - 1)..64 * i], &self.header, &self.seal) {
            return false;
        }
        let leaf = label::leaf(&label::key(&ext::kem_key(&self.seed)), &self.parcel);
        if !equal(&self.header[64 + 64 * l..128 + 64 * l], &leaf) {
            return false;
        }
        let secret = deal::secret_of(&self.seed, &self.parcel);
        deal::receive(group, &self.shape, &sid, i, l, &self.header, &self.parcel, &secret).is_err()
    }
}
