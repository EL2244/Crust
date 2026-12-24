//! The gates that have been evaluated but not yet verified.

use crate::vector::Vector;
use tf_core::Gf128;

/// Gates of one kind are stored in *tiles* of 512 lanes, with this many gates in each lane.
pub const GATES: usize = 64;

/// A value in a gate. Each plane of a share of it is an element of GF(4) or GF(16).
#[derive(Clone, Copy, PartialEq)]
pub struct Wire {
    /// The number of earlier wires in the gate.
    pub index: usize,
    /// The total width of those wires.
    start: usize,
    /// The number of coordinates, 2 or 4.
    pub width: usize,
}

impl Wire {
    /// The first wire of a gate.
    pub const fn first(width: usize) -> Self {
        Self { index: 0, start: 0, width }
    }

    /// The wire after this one.
    pub const fn then(self, width: usize) -> Self {
        Self { index: self.index + 1, start: self.start + self.width, width }
    }

    /// This wire in every gate of a tile.
    #[inline(always)]
    pub fn of(self, tile: &[Vector]) -> &[Vector] {
        &tile[GATES * self.start..][..GATES * self.width]
    }
}

/// The equation `result = sum of c * x * y` over GF(16).
#[derive(PartialEq)]
pub struct Relation {
    /// The left-hand side.
    pub result: Wire,
    /// Each `(c, x, y)`, where `c` is one of the four basis elements. The check costs less when
    /// consecutive products of a gate have the same `x`.
    pub products: &'static [(usize, Wire, Wire)],
}

/// A kind of gate. Every error that a cheater can add to its messages must break a relation.
#[derive(PartialEq)]
pub struct Gate {
    /// The wires that are multiplied, in order. They come before all others.
    pub operands: &'static [Wire],
    /// The equations between the wires.
    pub relations: &'static [Relation],
}

impl Gate {
    fn width(&self) -> usize {
        let wires = self.relations.iter().map(|relation| &relation.result).chain(self.operands);
        wires.map(|wire| wire.start + wire.width).max().expect("a gate has wires")
    }
}

/// All the gates of one kind. Unused places hold zeros, which satisfy every relation.
pub struct Tiles {
    pub gate: &'static Gate,
    pub tiles: Vec<Vec<Vector>>,
    used: usize,
}

/// One plane of a party's shares of the unverified gates.
#[derive(Default)]
pub struct Transcript {
    pub(crate) kinds: Vec<Tiles>,
    /// Products `[x, y, x * y]` in GF(2^128).
    pub large_products: Vec<[Gf128; 3]>,
}

impl Transcript {
    /// Adds `lanes` gates whose wires are all zero.
    pub fn add(&mut self, gate: &'static Gate, lanes: usize) -> Layer<'_> {
        let known = self.kinds.iter().position(|kind| kind.gate == gate);
        let position = known.unwrap_or_else(|| {
            self.kinds.push(Tiles { gate, tiles: Vec::new(), used: 0 });
            self.kinds.len() - 1
        });
        let Tiles { tiles, used, .. } = &mut self.kinds[position];
        let first = *used;
        *used += lanes.div_ceil(Vector::LANES);
        tiles.resize_with(used.div_ceil(GATES), || Vector::zeros(GATES * gate.width()));
        Layer { tiles, first }
    }

    /// A transcript that counts as this many full tiles but takes no memory. Only a check that is
    /// refused can be given it.
    #[cfg(any(test, feature = "testing"))]
    pub fn hollow(gate: &'static Gate, tiles: usize) -> Self {
        let kind = Tiles { gate, tiles: vec![Vec::new(); tiles], used: GATES * tiles };
        Self { kinds: vec![kind], large_products: Vec::new() }
    }

    /// The memory in use, which is the same at every party.
    pub fn bytes(&self) -> usize {
        let vectors: usize = self.kinds.iter().map(|kind| kind.used * kind.gate.width()).sum();
        vectors * size_of::<Vector>() + size_of_val(&self.large_products[..])
    }
}

/// The gates that one call added.
pub struct Layer<'a> {
    tiles: &'a mut [Vec<Vector>],
    first: usize,
}

impl Layer<'_> {
    /// One wire in the `index`-th 512 gates.
    #[inline(always)]
    pub fn wire<const N: usize>(&mut self, index: usize, wire: Wire) -> &mut [Vector; N] {
        assert_eq!(wire.width, N);
        let gate = self.first + index;
        &mut self.tiles[gate / GATES][GATES * wire.start..].as_chunks_mut().0[gate % GATES]
    }
}
