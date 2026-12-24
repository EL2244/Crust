//! Circuits of the thin ledger, with 256-bit tags, on the BLAKE3 proof system in shared/blake3-proof.
pub mod gadget;
pub mod hash;
pub mod ledger;
pub mod path;
pub mod relation;
pub mod rules;
pub mod sample;
pub mod seal;
pub mod shapes;
pub mod swap;
pub mod wallet;

/// Tree depths for one load, and whether the swap's branches are included.
#[derive(Clone, Copy, Debug)]
pub struct Params {
    pub name: &'static str,
    /// depth of the forest's block tier
    pub block: usize,
    /// depth of an epoch tree K_e, in which a tag is shown absent
    pub absent: usize,
    /// mask of the string back, the leading bits of a tag (word 3 is the most significant)
    pub back: u64,
    pub swap: bool,
}
pub const LOW: Params = Params { name: "100/s", block: 4, absent: 16, back: !0 << 16, swap: false };
pub const HIGH: Params = Params { name: "50000/s", block: 6, absent: 22, back: !0 << 8, swap: false };
/// Calls below a batch node (a leaf and nine levels), and the depths that do not depend on the load.
pub const LOWER: usize = 10;
pub const EPOCH: usize = 8;
pub const TOP: usize = 13;
pub const DIR: usize = 9;
pub const KEYS: usize = 6;
pub const MASK: usize = 4;
pub const ANCHORS: usize = 6;
impl Params {
    pub const fn with_swap(self) -> Params {
        Params { swap: true, ..self }
    }
    /// calls on a forest path
    pub fn forest(&self) -> usize {
        LOWER + 2 + self.block + EPOCH + 1 + TOP
    }
}
