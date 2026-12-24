//! One pinned system.

/// The place of a system in its class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Which {
    /// The middle system of the tree.
    Middle,
    /// An outer system.
    Outer,
}

/// One pinned system.
#[derive(Clone, Copy)]
pub struct Pin {
    /// The version byte of its form.
    pub version: u8,
    /// The class has 2^(lc - ln) shards.
    pub lc: u8,
    /// An inner proof has 2^ln slots.
    pub ln: u8,
    /// Its place in the class.
    pub system: Which,
    /// The first word of the key's prefix.
    pub label: u64,
    /// The system's key.
    pub key: [u64; 7],
    /// The coordinates of a point of Tab.
    pub nv: u32,
    /// The most words of a proof.
    pub max_words: u32,
    /// The row of its files.
    pub files: usize,
    /// Tab at the point that the key names.
    pub value: [u64; 4],
}
