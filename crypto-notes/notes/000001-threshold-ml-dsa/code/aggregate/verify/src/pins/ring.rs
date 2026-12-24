//! The pinned systems of the ring form. The example remake of the crate aggregate writes this file.
use crate::pins::SystemPin;
use crate::pins::pin::Pin;
use crate::pins::pin::Which;

/// The outer systems.
#[rustfmt::skip]
pub const RING: [SystemPin; 12] = [
    SystemPin { class: 17, pin: Pin { version: 0x77, lc: 8, ln: 8, system: Which::Outer, label: 0x0011000001080877, nv: 44, max_words: 7333, files: 12,
        key: [0xadd441ece3d646ce, 0xf190dc1b0983c9f9, 0xef9b6f4d9d99225a, 0xdac0e760f04446e2, 0x9993343b86263c19, 0x8fd46518bd7964f3, 0x2bcb812a16261617],
        value: [0xefe021e33dac7d89, 0x7bd79b1925bc51a4, 0x7f459eefff8bf00a, 0xd78ba3672c4d647b] } },
    SystemPin { class: 19, pin: Pin { version: 0x77, lc: 8, ln: 8, system: Which::Outer, label: 0x0013000001080877, nv: 44, max_words: 8267, files: 13,
        key: [0x03fffd382dfd7d00, 0x31bfe112a2f0f1e8, 0xe1974465e96a9e10, 0x3f2b5c90c879b222, 0xd5293fae92738884, 0x5c76638ed293181d, 0x3139586217ba15bd],
        value: [0xe5524f0b72d1f8c8, 0x5340b4b6600b3ad5, 0xf7b4b79e547799dd, 0x5c74a162b9b9570f] } },
    SystemPin { class: 21, pin: Pin { version: 0x77, lc: 8, ln: 8, system: Which::Outer, label: 0x0015000001080877, nv: 49, max_words: 9034, files: 14,
        key: [0xa81e769376827f98, 0x13c128b5c2c87e3f, 0xdc7a0a2a59d987df, 0xb19e32ab28ef1c0c, 0xfc371a185d6fc492, 0x9b476e0930783b38, 0xbcb3a1252a1981ec],
        value: [0xf40ecc211aa9d1fa, 0xa272a56dadf68875, 0xf20edbd6e0f057c9, 0x371dd0e334219f71] } },
    SystemPin { class: 23, pin: Pin { version: 0x77, lc: 8, ln: 8, system: Which::Outer, label: 0x0017000001080877, nv: 49, max_words: 9768, files: 15,
        key: [0x9001136949ff6b90, 0x5e8f9f4bff429d9c, 0x1ea3acb6af98095b, 0xfd3f2889677edc8d, 0xaf621a17a65f5b0b, 0x25fd4e4bec0b9520, 0x0c3ac8cb96d5c802],
        value: [0xb262030cfe5a808a, 0xbc7c5aa753785f23, 0x9b96c72b545a9934, 0xe8f45a69fc77caf0] } },
    SystemPin { class: 113, pin: Pin { version: 0x77, lc: 10, ln: 10, system: Which::Outer, label: 0x00710000010a0a77, nv: 45, max_words: 7463, files: 16,
        key: [0x981234bd23586b03, 0x324abb31a092a4cc, 0x56bc0311a633b777, 0x3ae875c7a836c66f, 0x3ffcd712295379d2, 0xbbfa1b9a9a9adc86, 0x6f113eb33115db68],
        value: [0x68652ec9cbb7d8a2, 0xf005df13424755bd, 0x39005055cbd47a73, 0xe7ccd18441cb74cf] } },
    SystemPin { class: 115, pin: Pin { version: 0x77, lc: 10, ln: 10, system: Which::Outer, label: 0x00730000010a0a77, nv: 45, max_words: 8451, files: 17,
        key: [0x7dcfa58acd9a96f7, 0x28766dcf1e395edb, 0x95483b3e9cdba3db, 0x26c9c7078ea15926, 0xbfc479f44188edb7, 0xef6765fa0798b382, 0xa230f3ed5ffdc537],
        value: [0x027a3d3aceb14723, 0x9f1ff985d3cf9d15, 0xe4d854680d42155d, 0x22e648f89d74765b] } },
    SystemPin { class: 117, pin: Pin { version: 0x77, lc: 10, ln: 10, system: Which::Outer, label: 0x00750000010a0a77, nv: 49, max_words: 9316, files: 18,
        key: [0xb92a22a0a1d59fb2, 0x824943a0a3caf999, 0x7707a25417021a93, 0xf5a2e4ddf92e59f9, 0x6fb21fc04e36b9f7, 0xdebc6b0dbf8b83d3, 0xf60244db81b79b75],
        value: [0x30c3192f37013b37, 0x6fe7a17ecf0e0bbd, 0xb08490f18e03ee36, 0x9124ba90bcc25d3d] } },
    SystemPin { class: 119, pin: Pin { version: 0x77, lc: 10, ln: 10, system: Which::Outer, label: 0x00770000010a0a77, nv: 49, max_words: 10092, files: 19,
        key: [0x6b9bcdcdc88ccdea, 0xa19a8507dc52a99c, 0x4383418e8caf515f, 0x8256327bd3f9e862, 0x2d0b97d670c37097, 0x25405b4fa794ba28, 0xd7ecb07ebf27bad6],
        value: [0xe745eda6d3ef2573, 0x91c6a754e0bffe2b, 0xc083b81cdd6f3e78, 0xbe01bbed8bc100e8] } },
    SystemPin { class: 25, pin: Pin { version: 0x77, lc: 14, ln: 12, system: Which::Outer, label: 0x00190000010c0e77, nv: 46, max_words: 7727, files: 20,
        key: [0xc14e42f4427e0a69, 0xd502fc9a80a66de8, 0xca60fc8f24477242, 0x0d526c98a080b2fc, 0x08687fefb0b3f05c, 0x43a63c3a0d46a566, 0x9b2fa3be9c352682],
        value: [0x66d3aa95fd41d7f2, 0x5f2f7107f77e8b1d, 0x96d525b42bc9474b, 0x4c35f48671053d69] } },
    SystemPin { class: 27, pin: Pin { version: 0x77, lc: 14, ln: 12, system: Which::Outer, label: 0x001b0000010c0e77, nv: 46, max_words: 8315, files: 21,
        key: [0x5948d664b15cfeda, 0x68ad847956f8d9b5, 0x29637096a7349aaa, 0x9915880d7e478c0a, 0x90aa704f80504644, 0xe060b997a0c54093, 0x17f10e6c78bb159b],
        value: [0xc3132bfee4cfd4bb, 0x4ebcebd760edac59, 0xdf38f081d30e4f79, 0x7e5eb5269aa287a0] } },
    SystemPin { class: 121, pin: Pin { version: 0x77, lc: 14, ln: 12, system: Which::Outer, label: 0x00790000010c0e77, nv: 49, max_words: 9414, files: 22,
        key: [0x2550a28b708f8a92, 0xbaf21328f98a7848, 0x463cca14a9bdc25f, 0xf81bc3a8bd483430, 0x8b4bf0725769112f, 0x02bff4f27a950e6e, 0xb5d77b637abfaf0e],
        value: [0x476117b40ac3fa51, 0x16812a8f648d9653, 0xd1f62510e08259d4, 0x439247eb4762ab6a] } },
    SystemPin { class: 123, pin: Pin { version: 0x77, lc: 14, ln: 12, system: Which::Outer, label: 0x007b0000010c0e77, nv: 49, max_words: 10250, files: 23,
        key: [0x9f7fd19a711b524a, 0x9b8592c6ee2548fc, 0xc13450386acc6b64, 0x1b3ace59097558cb, 0xd17f796feead1ea7, 0xebdb0db7be16c29d, 0xebda5f8231ff1643],
        value: [0xc1c938f85ed7dc4c, 0x233f2ea6031d5b8d, 0x788333fb4ba7b644, 0x8e169d67e6c1a703] } },
];
