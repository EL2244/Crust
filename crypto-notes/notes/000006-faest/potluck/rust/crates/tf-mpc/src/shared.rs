use std::ops::{BitXor, BitXorAssign, Range};
use tf_core::{BitMatrix, ct};

/// One party's share of a secret [`BitMatrix`].
///
/// Every backend's sharing is F2-linear, so a share is a list of *planes*, each shaped like the
/// secret: two for three-party replicated sharing, for instance. Applying one
/// F2-linear map to every plane applies it to the secret.
#[derive(Clone)]
pub struct Shared {
    planes: Vec<BitMatrix>,
}

impl Shared {
    /// A sharing of zero.
    pub fn zero(planes: usize, rows: usize, lanes: usize) -> Self {
        Self::from_planes((0..planes).map(|_| BitMatrix::zero(rows, lanes)).collect())
    }

    /// A share made of at least one plane, all of one shape.
    pub fn from_planes(planes: Vec<BitMatrix>) -> Self {
        let shape = (planes[0].rows(), planes[0].lanes());
        assert!(planes.iter().all(|plane| (plane.rows(), plane.lanes()) == shape));
        Self { planes }
    }

    /// The planes.
    pub fn planes(&self) -> &[BitMatrix] {
        &self.planes
    }

    /// The planes, for a linear map applied in place.
    pub fn planes_mut(&mut self) -> &mut [BitMatrix] {
        &mut self.planes
    }

    /// The planes, by value.
    pub fn into_planes(self) -> Vec<BitMatrix> {
        self.planes
    }

    /// The number of rows of the secret.
    pub fn rows(&self) -> usize {
        self.planes[0].rows()
    }

    /// The number of lanes of the secret.
    pub fn lanes(&self) -> usize {
        self.planes[0].lanes()
    }

    /// Adds a public matrix to the secret, given [this party's share of 1](crate::Abb::one).
    pub fn add_public(&mut self, one: &[bool], value: &BitMatrix) {
        assert_eq!((self.planes.len(), self.rows(), self.lanes()), (one.len(), value.rows(), value.lanes()));
        for (plane, &one) in self.planes.iter_mut().zip(one) {
            let mask = ct::mask(one);
            plane.words_mut().iter_mut().zip(value.words()).for_each(|(word, public)| *word ^= public & mask);
        }
    }

    /// Applies `linear` to the secret. It must be F2-linear (no constant term) and constant-time.
    pub fn map(&self, linear: impl FnMut(&BitMatrix) -> BitMatrix) -> Self {
        Self::from_planes(self.planes.iter().map(linear).collect())
    }

    /// [`map`](Self::map) for a function that is jointly linear in several secrets.
    pub fn combine(inputs: &[&Self], mut linear: impl FnMut(&[&BitMatrix]) -> BitMatrix) -> Self {
        let plane = |p| linear(&inputs.iter().map(|input| &input.planes[p]).collect::<Vec<_>>());
        Self::from_planes((0..inputs[0].planes.len()).map(plane).collect())
    }

    /// See [`BitMatrix::select_rows`].
    pub fn select_rows(&self, rows: impl IntoIterator<Item = usize> + Clone) -> Self {
        self.map(|plane| plane.select_rows(rows.clone()))
    }

    /// See [`BitMatrix::slice_lanes`].
    pub fn slice_lanes(&self, range: Range<usize>) -> Self {
        self.map(|plane| plane.slice_lanes(range.clone()))
    }

    /// See [`BitMatrix::stack`].
    pub fn stack(parts: &[&Self]) -> Self {
        Self::combine(parts, BitMatrix::stack)
    }

    /// See [`BitMatrix::concat`].
    pub fn concat(parts: &[&Self]) -> Self {
        Self::combine(parts, BitMatrix::concat)
    }

    /// See [`BitMatrix::reshape`].
    pub fn reshape(&self, rows: usize, lanes: usize) -> Self {
        self.map(|plane| plane.reshape(rows, lanes))
    }

    /// See [`BitMatrix::mix_rows`].
    pub fn mix_rows(&self, public: &BitMatrix) -> Self {
        self.map(|plane| plane.mix_rows(public))
    }

    /// See [`BitMatrix::mix_lanes`].
    pub fn mix_lanes(&self, public: &BitMatrix) -> Self {
        self.map(|plane| plane.mix_lanes(public))
    }

    /// See [`BitMatrix::transpose`].
    pub fn transpose(&self) -> Self {
        self.map(BitMatrix::transpose)
    }
}

impl BitXorAssign<&Shared> for Shared {
    fn bitxor_assign(&mut self, rhs: &Shared) {
        assert_eq!(self.planes.len(), rhs.planes.len());
        self.planes.iter_mut().zip(&rhs.planes).for_each(|(plane, other)| *plane ^= other);
    }
}

impl BitXor<&Shared> for Shared {
    type Output = Shared;
    fn bitxor(mut self, rhs: &Shared) -> Shared {
        self ^= rhs;
        self
    }
}
