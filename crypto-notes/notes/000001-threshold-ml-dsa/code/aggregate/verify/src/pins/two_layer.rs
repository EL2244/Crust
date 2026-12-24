//! The pinned systems of the module form. The example remake of the crate aggregate writes this file.
use crate::pins::SystemPin;
use crate::pins::pin::Pin;
use crate::pins::pin::Which;

/// The outer systems.
#[rustfmt::skip]
pub const TWO_LAYER: [SystemPin; 12] = [
    SystemPin { class: 16, pin: Pin { version: 0x7d, lc: 8, ln: 8, system: Which::Outer, label: 0x001000000108087d, nv: 45, max_words: 7379, files: 0,
        key: [0xe112c45372965269, 0xe2799896bf20c88e, 0x09346d5cf4dd1e2d, 0x83868aa5e1ab787c, 0x9ec4428e38819d7d, 0xe4967bf17ee2405e, 0xffecc79fc4976c3e],
        value: [0xa3c48a0e24748a1a, 0x80b64317bfd4eb97, 0x6eb5227efcde0b47, 0x433603f33b9c4d52] } },
    SystemPin { class: 18, pin: Pin { version: 0x7d, lc: 8, ln: 8, system: Which::Outer, label: 0x001200000108087d, nv: 45, max_words: 8331, files: 1,
        key: [0x7fa14f737659fe3c, 0x4ee769e47d521c93, 0xca05f9f23d658c20, 0x0b41a97230122a4c, 0x7782baf8cf7a71a4, 0x06a52670c8e88ff9, 0x690c909fd2ae3235],
        value: [0xfab44469dbad9adb, 0x3927c089030acb3f, 0x2ef3436b450280c2, 0x22315c3310d6b502] } },
    SystemPin { class: 20, pin: Pin { version: 0x7d, lc: 8, ln: 8, system: Which::Outer, label: 0x001400000108087d, nv: 49, max_words: 9118, files: 2,
        key: [0x09266d71b1fb16ae, 0x33ebe326fa153067, 0x30167aeee577ac25, 0x46d8d879af3dc35d, 0x82e9d2a61bae5951, 0x9dc2654f273068f7, 0x52d83a9afa7b9f27],
        value: [0x5c567c466d294d84, 0xd616d16eb6c24a82, 0x86fa4934852d5aa2, 0x7b8a936dd6fac425] } },
    SystemPin { class: 22, pin: Pin { version: 0x7d, lc: 8, ln: 8, system: Which::Outer, label: 0x001600000108087d, nv: 49, max_words: 9860, files: 3,
        key: [0xf364cbadc5ad5598, 0xa3468599d99a4379, 0x930ec097b92b6ba5, 0x98c7e0eb2bcacf4d, 0xedd570131b18c725, 0xc210979208092526, 0xa0d6a2073316ec0c],
        value: [0x26cf90e5bfebcb74, 0xb1f82cf9157e397e, 0x0a380a67cc78dd41, 0xdc6358db6deb06b2] } },
    SystemPin { class: 24, pin: Pin { version: 0x7d, lc: 10, ln: 10, system: Which::Outer, label: 0x00180000010a0a7d, nv: 45, max_words: 7505, files: 4,
        key: [0x3ba1a64f7e4713b3, 0x4861aed9b54c5e3c, 0x4ce0343066d98375, 0xf0ad105ba49dc937, 0xa2e44445d17a53c0, 0xf4cb7a164f87fa23, 0x85976e0881d62652],
        value: [0xe58d0d370ec26cf0, 0x23a1485fce179f76, 0x77bef6ca89eeb4c6, 0x043b998633c3f783] } },
    SystemPin { class: 26, pin: Pin { version: 0x7d, lc: 10, ln: 10, system: Which::Outer, label: 0x001a0000010a0a7d, nv: 45, max_words: 8511, files: 5,
        key: [0x78bc87fc19fb89fa, 0xbd0c48b28b8d522d, 0x2b1736a6d1bd7e04, 0x3c1b2e6054a67896, 0xf9ed888fb34c6c65, 0xe60995e93e5292fb, 0xac4cc32ac549f0d4],
        value: [0x780a4874ba1d8062, 0x7f9065e2c3d83b7c, 0x75a8db9d999ac50b, 0x6ebdada8bdaa3a00] } },
    SystemPin { class: 28, pin: Pin { version: 0x7d, lc: 10, ln: 10, system: Which::Outer, label: 0x001c0000010a0a7d, nv: 49, max_words: 9368, files: 6,
        key: [0x33c37d2159ce1eb0, 0x5022fd412d262e02, 0x52b10721ace58c2c, 0x0c6717d6c307bade, 0x5b98dbbef896edb4, 0x16d56945d5820301, 0x65ce70ca11bc184a],
        value: [0xdab0b901fbf11571, 0x61505fa58779d607, 0x9317594b0726bf67, 0x92c9987f1175b010] } },
    SystemPin { class: 30, pin: Pin { version: 0x7d, lc: 10, ln: 10, system: Which::Outer, label: 0x001e0000010a0a7d, nv: 49, max_words: 10152, files: 7,
        key: [0xd349995ae57217f3, 0x357669442afe5de0, 0xcc50517f2c9b6288, 0x9899dda5bd3beca8, 0x4605e6212cef50ae, 0x949fec867d4b37f3, 0xf081a5f0001f4dbe],
        value: [0xfbd50a566044a1c1, 0x03fc11464efba569, 0x20f38b9699f44b8d, 0x705f6a35782954ba] } },
    SystemPin { class: 48, pin: Pin { version: 0x7d, lc: 14, ln: 12, system: Which::Outer, label: 0x00300000010c0e7d, nv: 46, max_words: 7771, files: 8,
        key: [0xf557da333a429dad, 0xa0b03ae89f46dd49, 0x2dbc0184250bb29a, 0xc5db46369a7fa8ca, 0x56f548485b1d77c2, 0xb31845662fcf54ab, 0x60376b9990016ad4],
        value: [0xd72ac2012ceb9a08, 0x560a9a2a6f7d29ac, 0x964fa73170bffa7e, 0x1471dc0302b09153] } },
    SystemPin { class: 50, pin: Pin { version: 0x7d, lc: 14, ln: 12, system: Which::Outer, label: 0x00320000010c0e7d, nv: 46, max_words: 8369, files: 9,
        key: [0x627cb1014fb858e5, 0x4da93d3f916fb591, 0xd6cad0968f9f5508, 0x3dcfe16c0b74a973, 0x163bdf213e2918a8, 0xb90ea24d038bf3f0, 0xac84caef3f1b4a6d],
        value: [0x1b5b155fbf0110d1, 0xb0ce51876ed879fb, 0xe65413054b0d55b0, 0x608157c749db95f9] } },
    SystemPin { class: 52, pin: Pin { version: 0x7d, lc: 14, ln: 12, system: Which::Outer, label: 0x00340000010c0e7d, nv: 49, max_words: 9492, files: 10,
        key: [0xe2c5ceceaf479e1b, 0xf2b2e9dfc91864f3, 0xa4f1779435ca6b56, 0x94d1c36f65580a29, 0x455d77df0f716252, 0x785963c4408c50b7, 0x86f588043b39dc0d],
        value: [0xfa40cf06fde747a7, 0x56dc8523c3b05698, 0x8cc0c7a853fb16c3, 0x17b371072cbc8b17] } },
    SystemPin { class: 54, pin: Pin { version: 0x7d, lc: 14, ln: 12, system: Which::Outer, label: 0x00360000010c0e7d, nv: 49, max_words: 10340, files: 11,
        key: [0xfdbfdc3c924d6d7b, 0xe0b048892d1d8ca4, 0x6a36b7786887dbd0, 0xdd2dcc5b97303c19, 0xecbe1379b2565199, 0xa143e7ddf795ce10, 0xe9c58c0ef872c92f],
        value: [0xde3ef1918fab4eeb, 0xff89db6eb62ae325, 0x45a4647a1996ae32, 0xc9ac869023397440] } },
];
