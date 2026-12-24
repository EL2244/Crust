//! The pinned systems of the form for unregistered keys. The example remake of the crate aggregate writes this file.
use crate::pins::SystemPin;
use crate::pins::pin::Pin;
use crate::pins::pin::Which;

/// The salt of the constant tables.
#[rustfmt::skip]
pub const TABLE_SALT: [u64; 7] = [0x61cfff9516c302be, 0xf2812fcd816ba890, 0xbd3307497c1447b9, 0xc933401e1ded3377, 0xa692742321ce8f02, 0xcce3f5533b8589b8, 0xfd8968eb86fafcfa];
/// The digest of the constant table of each size.
#[rustfmt::skip]
pub const TABLE_DIGESTS: &[(u8, [u64; 7])] = &[
    (6, [0x8cd2b4b232dacc94, 0xee79ee88330dba8d, 0xf4d776ef1ac657d1, 0xb913dae79ee966cf, 0xb14b3bd979b69c0e, 0x1467054bd1345289, 0x0825f2b1e14d4ec9]),
    (8, [0xefc47a6f0a0841b9, 0xde67be67f59c9962, 0xe1034933a32b2fb5, 0x825521f107483f88, 0xec532af5efa418f0, 0x62afb5e96acc875d, 0x1ae5c77b1f6999f2]),
    (10, [0xe420c9fa6bf5a96a, 0x27d6a75b86a2fecf, 0xc625f2901aaaedda, 0xdefd2dbfd7ab02e3, 0x4479e5b3dda6a40c, 0x3fb26fd80189a3ef, 0x42b448efee6780f3]),
];
/// The outer systems.
#[rustfmt::skip]
pub const ANY_KEYS: [SystemPin; 10] = [
    SystemPin { class: 109, pin: Pin { version: 0x79, lc: 6, ln: 6, system: Which::Outer, label: 0x006d000001060679, nv: 45, max_words: 7358, files: 24,
        key: [0xa72658485b2827da, 0xf64433ad3676b857, 0x16e770037cf4b158, 0xa4cf75f3d78721e2, 0x6f350a313d2fc7f5, 0xd44d2e504c1112aa, 0xf4401b0d42285710],
        value: [0x2c44cd7058ff03e6, 0x038e9ff9e53954b5, 0xa1d149df3bfdce5a, 0x8283ac7a8264acfb] } },
    SystemPin { class: 111, pin: Pin { version: 0x79, lc: 6, ln: 6, system: Which::Outer, label: 0x006f000001060679, nv: 45, max_words: 8301, files: 25,
        key: [0xa92de527c3500295, 0xe7d61b585a19c361, 0x36443f7ac658d89b, 0x22830d9bddbde992, 0x87d21610bce877e6, 0xe7447019f7dfbc60, 0xab500aaab740f69e],
        value: [0x41600bbd26674fd7, 0x74c1dce3bf5dbd0c, 0x2c2a36c389ace75c, 0x43dc3f8ca1a461f4] } },
    SystemPin { class: 13, pin: Pin { version: 0x79, lc: 8, ln: 8, system: Which::Outer, label: 0x000d000001080879, nv: 45, max_words: 7463, files: 26,
        key: [0x053f8b8fdcb49edf, 0xfb1c9a8117bd8838, 0x45883cfe91a43ad8, 0xf0e72557405e62b6, 0xebc3b8108c5c4a00, 0xf2f438882131ad37, 0xf473ab1909574f73],
        value: [0x7333c7427907ec92, 0x71841e11df9c2ee8, 0x30975982ae0bebab, 0xb3684d7df23143bd] } },
    SystemPin { class: 15, pin: Pin { version: 0x79, lc: 8, ln: 8, system: Which::Outer, label: 0x000f000001080879, nv: 45, max_words: 8451, files: 27,
        key: [0xc75d547a70a36db3, 0x7234b4bbe1b66e5d, 0xfebdaf97f3b4f2d6, 0xb9fe08dc40f92609, 0x5903fe32f0afe875, 0xe85c87f58b9566da, 0xfb81031b8f23bf9e],
        value: [0xbeeb3e6cec939273, 0x8bfc5cf6edaf1769, 0x8072fc8cca9df950, 0x38dc4ff5b409085b] } },
    SystemPin { class: 29, pin: Pin { version: 0x79, lc: 8, ln: 8, system: Which::Outer, label: 0x001d000001080879, nv: 49, max_words: 9290, files: 28,
        key: [0xbffadad5df2efbda, 0xfa3e9f4386343418, 0xedd44f0a4142f784, 0x2f569e97d5449c9d, 0x9e617e63341377df, 0x891b3fcbbb3f8e4a, 0x974dbbd7dfdf819c],
        value: [0x8026cc449fd65c68, 0x200bf8b23e089c7b, 0xa5e5074fd6fe0ff8, 0xdc19a2c3b396976d] } },
    SystemPin { class: 31, pin: Pin { version: 0x79, lc: 8, ln: 8, system: Which::Outer, label: 0x001f000001080879, nv: 49, max_words: 10062, files: 29,
        key: [0xd27b650ebad05261, 0x292eec95cc9888c5, 0x3a7acfade108c454, 0x558a57552653ac1a, 0xefba5609daacdc17, 0x2a81c5607099aa3a, 0x609980a6a9692e65],
        value: [0x1941385d53a31e42, 0x1ab495fad100ff0a, 0xed7d70a7b7cfd5f1, 0x31bfee3efb314316] } },
    SystemPin { class: 141, pin: Pin { version: 0x79, lc: 10, ln: 10, system: Which::Outer, label: 0x008d0000010a0a79, nv: 46, max_words: 7617, files: 30,
        key: [0x65fd02052f310bc9, 0x515823a352d6c9d0, 0x1e6ded34da9e6072, 0x8e3f11c77f3956ab, 0xd65702a94d6319fd, 0x5cdd0c7a984de2ce, 0xfe801f3e94e055f4],
        value: [0x29f71cafea3afeae, 0x4f6a71cd580ed313, 0xa69f6f49c73b26f7, 0x372fcf1d75044ca4] } },
    SystemPin { class: 143, pin: Pin { version: 0x79, lc: 10, ln: 10, system: Which::Outer, label: 0x008f0000010a0a79, nv: 46, max_words: 8647, files: 31,
        key: [0x872f0aba61103bcf, 0x50108781005059c0, 0xb27d0742c9b0e099, 0x9ed9db529965ca96, 0x77e0c7b08d05cd04, 0x4d070bc050bcee1c, 0x49a74486cf83d08e],
        value: [0xc8eca785ffbb7345, 0xe9af8cbd9136e1be, 0x7b8dfa3ea0908e0f, 0x2b8f1d535df8e5ef] } },
    SystemPin { class: 169, pin: Pin { version: 0x79, lc: 10, ln: 10, system: Which::Outer, label: 0x00a90000010a0a79, nv: 49, max_words: 9573, files: 32,
        key: [0x8fd84ac4e190d6e1, 0xc036922f62b4ba06, 0x142e0bb0944578ac, 0x84cda0ed9e81f2a4, 0x96486ae3bd05af7b, 0xcc0a5907d83aa046, 0x7f22da3d16f026da],
        value: [0x1d2f1ff307743a4b, 0xf75477a2e902dce2, 0x08e2a69a2d69918a, 0x135ae3667c864ebd] } },
    SystemPin { class: 171, pin: Pin { version: 0x79, lc: 10, ln: 10, system: Which::Outer, label: 0x00ab0000010a0a79, nv: 49, max_words: 10344, files: 33,
        key: [0x1736218986b21aa3, 0x137470534af77567, 0x5c5a633b15b322a0, 0x9b8ea47f967f68f3, 0x2b912071c03a0a62, 0xb35154421badaf45, 0x8ddf05e9a0b81c17],
        value: [0x95faa038958c46be, 0xe60672bc3e1d524f, 0xdcb9c4f865d04fbd, 0xf4612e760a8cc363] } },
];
