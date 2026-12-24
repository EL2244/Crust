//! The pinned systems of the form near category 3. The example remake of the crate aggregate writes this file.
use crate::pins::SystemPin;
use crate::pins::pin::Pin;
use crate::pins::pin::Which;

/// The outer systems.
#[rustfmt::skip]
pub const LEVEL3_PINS: [SystemPin; 4] = [
    SystemPin { class: 61, pin: Pin { version: 0x6b, lc: 8, ln: 8, system: Which::Outer, label: 0x003d00000108086b, nv: 44, max_words: 15121, files: 55,
        key: [0x81fd35b556e5ccea, 0x4407484fb68b8c46, 0x579498efb83b58b6, 0xd6332b6263c3d680, 0xdc1a3990d2f6038c, 0xf844b4bfd65be233, 0x8220fd4ed08a674c],
        value: [0x563b917cf5fa3597, 0x37e34ff12cfcbefc, 0x77f3a6f15616cf6d, 0xdcdab63ee238afb8] } },
    SystemPin { class: 63, pin: Pin { version: 0x6b, lc: 8, ln: 8, system: Which::Outer, label: 0x003f00000108086b, nv: 44, max_words: 15683, files: 56,
        key: [0x349f4951e03ee2b4, 0x2468351e5a64d012, 0x59ebd7455f0c174f, 0x2993e94176bb7391, 0x8db33ed9575c36be, 0x80e2ec0be2899502, 0x73a781e76d734a6d],
        value: [0xa2d7b3563fa13312, 0x2ebdf452af44db67, 0xebf6a172a542118d, 0x51c18977ab05a0dc] } },
    SystemPin { class: 93, pin: Pin { version: 0x6b, lc: 10, ln: 10, system: Which::Outer, label: 0x005d0000010a0a6b, nv: 45, max_words: 15315, files: 57,
        key: [0xa6340d148843f58c, 0xa1e790209a5a871f, 0xc15ad51972b38b9a, 0xf2ced8c857c7bc58, 0x43b4238aec6365f4, 0xf9bf10672830a82e, 0x92573bb45fda6ba5],
        value: [0xddf6053838cf5188, 0xb525b937fcf9fce3, 0x0bf2c67557e6d34e, 0x051aaffe923ef1b2] } },
    SystemPin { class: 95, pin: Pin { version: 0x6b, lc: 10, ln: 10, system: Which::Outer, label: 0x005f0000010a0a6b, nv: 45, max_words: 15913, files: 58,
        key: [0xf6508f6f446ead02, 0xacb10e04fbaa4f73, 0x0190511c4eae0668, 0xf71ac2cb24e9d75f, 0x166f38a3afaac25d, 0xdf4dd066d73e7933, 0x0d37c4ea6435a7c9],
        value: [0x5988d164ae5d02f9, 0x09d1113c55e529b0, 0xbcf0325e07b8f9d4, 0x81c9b1f68e9b0be0] } },
];
