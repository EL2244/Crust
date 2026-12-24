import HashVectors.OnBytes
/-! Test vectors, evaluated by the kernel. Written by tools/cases.py. The message ptn n has the bytes 0, 1, .., 250, 0, 1, .., as in the vectors
of BLAKE3's authors and of RFC 9861, and key and context are those of the former. An output is read as a little-endian number. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace HashVectors
def ptn (n : Nat) : Str := (List.range n).map fun i => .ofNat (i % 251)
def head (t : UInt64) (f : UInt8) : Str := bytes [t] ++ [f]
def key : Str := [119, 104, 97, 116, 115, 32, 116, 104, 101, 32, 69, 108, 118, 105, 115, 104, 32, 119, 111, 114, 100, 32, 102, 111, 114, 32, 102, 114, 105, 101, 110, 100]
theorem ledgerHash_0 : (ledgerHash (ptn 0)).length = 32 ∧ num (ledgerHash (ptn 0)) =
    0x62321fe4ca939accb712c1adc925cb9b49c9dc36ea4d40a0a6a1f9f5b94913af := by decide +kernel
theorem ledgerHash_64 : (ledgerHash (ptn 64)).length = 32 ∧ num (ledgerHash (ptn 64)) =
    0x981b51f2c76d4c1f7ddcacebac9caf12e2463fd26b6088b7d45c4aea4171ed4e := by decide +kernel
theorem ledgerHash_1024 : (ledgerHash (ptn 1024)).length = 32 ∧ num (ledgerHash (ptn 1024)) =
    0xf75a851c125d9b1855aa0dc131f80dc04a7489b8de83fcf306a495f039472142 := by decide +kernel
theorem ledgerHash_2048 : (ledgerHash (ptn 2048)).length = 32 ∧ num (ledgerHash (ptn 2048)) =
    0x4aa2fb859b52f2d68e837e4676f52e5d2062bfa882a10b4d2ad27c8c02b676e7 := by decide +kernel
theorem keyFileHash_0 : (keyFileHash (ptn 0)).length = 128 ∧ num (keyFileHash (ptn 0)) =
    0x21541663531ca39936764e31828207f1fddef296ca77f23126409b152ec20170dadbfff976f491cf5904a8243039e7922bc5e0f99ec9e6af60f6e8897748f5263a24086c208ba99c86ccb885e0df8d33503033cd9ff0aa7f6bf29ab6e7030fe062321fe4ca939accb712c1adc925cb9b49c9dc36ea4d40a0a6a1f9f5b94913af := by decide +kernel
theorem keyFileHash_65 : (keyFileHash (ptn 65)).length = 128 ∧ num (keyFileHash (ptn 65)) =
    0x5316987aafba729007103f6a450f003bb55404e9c6ec9d6c694a4abc0a9d30ef5e48b332361c9b50330202120a278a3bbe497ae8b495cc5777afaafa27a2b31343fdfc6d29d7e1f093cf46c39a5ab7b12997c265126d1ddd11689d74a4e0160eee3d266bcb0ec3d1d8f2633ac9e8b68eaace990efdffe82b6ddf70bea05f1ede := by decide +kernel
theorem keyFileHash_1025 : (keyFileHash (ptn 1025)).length = 128 ∧ num (keyFileHash (ptn 1025)) =
    0x8012ff68ae92b9ad95952d060037f985420cad4c19a965955f1d8ec955f9e87b62e554b5de168dc9cda42a727d3f2c3e4bed69620e08da8c1009b484efb032e3bfc61cb5a175c28ad01bc72e743500e65d25bf524e998a355591394b2ba2c4f444844b81fbb78c7cd9ffc1162941d5823f26feb467cfae4fb327eb47ae7802d0 := by decide +kernel
theorem keyFileKeyed_1 : (keyFileKeyed (key ++ ptn 1)).length = 128 ∧ num (keyFileKeyed (key ++ ptn 1)) =
    0xddd0081d8ea8a93b2f8b071822b6d3318d13b16a4e2c60c8619728e48ff99099e4703a9a34cfb63f1a333f2a20fbd4864915b47859123f0e2be9854807f70c4e1cd60ff77b7f14ad5f72a4730fd956774ed13feb28d4fb063041090649c068655bc9808a2238abc14bd3a2a3c0b854144fe18a271390d33556482fffdf78786d := by decide +kernel
theorem keyFileKeyed_65 : (keyFileKeyed (key ++ ptn 65)).length = 128 ∧ num (keyFileKeyed (key ++ ptn 65)) =
    0x3127a9bef9b08f78ca49443723e93acb1039685e2239243fed3726e97d4941904b2943cb965db7b872a65659de7ac60f9f3b7b51e3ede65b274130d7a35dfcf2223c3e41cdf2fe201fec2227151192d1e5d1ba3ab4bfd4d3026b596af495e7d5726e32b491156e71f054dc6ea88829b5dbfc12ac71c37792cbacd2a2efeda4c0 := by decide +kernel
theorem keyFileDerive_64 : (keyFileDerive (ptn 64)).length = 128 ∧ num (keyFileDerive (ptn 64)) =
    0x8b7166ffe897abbcfb86f67ec3a7cde0b6095c26b1ae5298fc364d871ea9d007434abe311e2394c22aac435459cb445cc1f24452ad38631f11ad1ea22269a9cca464bb9078f7c2f2e3a81a14de2c260efa5c10b39f50c9f00bbefebea993949b3ef76b12a7fafe18e8d3afe9fc182af0d16ad088b64b6d74646ba83f05a7c4a5 := by decide +kernel
theorem proofKeyed_64 : (proofKeyed (key ++ ptn 64)).length = 128 ∧ num (proofKeyed (key ++ ptn 64)) =
    0xbfd0729dd33ecfaf192331d17365d560642524ac4d0ba42bd5486e3055928c5d6e2321fc2325d534c0418cb40ecd236e08db3f739516caba2e157ab1217af793ccfc1e819e6bf48c47d52f3ec8679e90caa152c5ba5b6162f7c3af1060c24482e6b7ccd9f7f2094d416f58280533048c3b7a201a0b123f210d7027f336ed8cba := by decide +kernel
theorem proofKeyed_1032 : (proofKeyed (key ++ ptn 1032)).length = 128 ∧ num (proofKeyed (key ++ ptn 1032)) =
    0xa472ee52d464ebbeff197ca14de513dab66784ab3e042281ca536dfbd08c4e36474c1c6e9158b99acf78494be485fe2a4533685b00b4eea9a5a0d7aec0fdf90202de73512ad1ff59a5c94c4b08c2d258cf5f4d985289a2a2a1bb497776c347d491101b4bfdd2bf45c7077b6371d871db029a28843c984636b25620961c0d8317 := by decide +kernel
theorem headerKeyed_1032 : (headerKeyed (key ++ ptn 1032)).length = 32 ∧ num (headerKeyed (key ++ ptn 1032)) =
    0x91101b4bfdd2bf45c7077b6371d871db029a28843c984636b25620961c0d8317 := by decide +kernel
theorem childKeyed_72 : (childKeyed (key ++ ptn 72)).length = 32 ∧ num (childKeyed (key ++ ptn 72)) =
    0xb0b2cb8f94a6531ef65cc345ebaea94a406e66cdd56bf5abe0b80213d42a9477 := by decide +kernel
theorem towerHash_0 : (towerHash (ptn 0)).length = 32 ∧ num (towerHash (ptn 0)) =
    0x62321fe4ca939accb712c1adc925cb9b49c9dc36ea4d40a0a6a1f9f5b94913af := by decide +kernel
theorem towerHash_65 : (towerHash (ptn 65)).length = 32 ∧ num (towerHash (ptn 65)) =
    0xee3d266bcb0ec3d1d8f2633ac9e8b68eaace990efdffe82b6ddf70bea05f1ede := by decide +kernel
theorem towerWords_64 : (towerWords (ptn 64)).length = 32 ∧ num (towerWords (ptn 64)) =
    0x981b51f2c76d4c1f7ddcacebac9caf12e2463fd26b6088b7d45c4aea4171ed4e := by decide +kernel
theorem towerWords_1032 : (towerWords (ptn 1032)).length = 32 ∧ num (towerWords (ptn 1032)) =
    0xf96670b0fd9ca0a3751fa1fc8c69a97bcf75ce16562f8d72766a0f5440ac5af6 := by decide +kernel
theorem towerKeyed_64 : (towerKeyed (key ++ ptn 64)).length = 32 ∧ num (towerKeyed (key ++ ptn 64)) =
    0xe6b7ccd9f7f2094d416f58280533048c3b7a201a0b123f210d7027f336ed8cba := by decide +kernel
theorem towerKeyed_128 : (towerKeyed (key ++ ptn 128)).length = 32 ∧ num (towerKeyed (key ++ ptn 128)) =
    0xec28a6f686af5e127986014b3a7e1e58be937d943c6f3bff6772457755e14fb0 := by decide +kernel
theorem validatorHash_0 : (validatorHash (ptn 0)).length = 32 ∧ num (validatorHash (ptn 0)) =
    0x62321fe4ca939accb712c1adc925cb9b49c9dc36ea4d40a0a6a1f9f5b94913af := by decide +kernel
theorem validatorHash_65 : (validatorHash (ptn 65)).length = 32 ∧ num (validatorHash (ptn 65)) =
    0xee3d266bcb0ec3d1d8f2633ac9e8b68eaace990efdffe82b6ddf70bea05f1ede := by decide +kernel
theorem validatorHash_128 : (validatorHash (ptn 128)).length = 32 ∧ num (validatorHash (ptn 128)) =
    0xef454bc448d5ac301fc8761adf054b6239f54346f4b73bc37865b26405577ef1 := by decide +kernel
theorem validatorKeyed_1 : (validatorKeyed (key ++ ptn 1)).length = 32 ∧ num (validatorKeyed (key ++ ptn 1)) =
    0x5bc9808a2238abc14bd3a2a3c0b854144fe18a271390d33556482fffdf78786d := by decide +kernel
theorem validatorKeyed_65 : (validatorKeyed (key ++ ptn 65)).length = 32 ∧ num (validatorKeyed (key ++ ptn 65)) =
    0x726e32b491156e71f054dc6ea88829b5dbfc12ac71c37792cbacd2a2efeda4c0 := by decide +kernel
theorem validatorDerive_0 : (validatorDerive (ptn 0)).length = 32 ∧ num (validatorDerive (ptn 0)) =
    0x7d0de5b739ddb0b07782dec1d1cb2dacf260161b7cfb8dea4f1523c28397c32c := by decide +kernel
theorem validatorDerive_65 : (validatorDerive (ptn 65)).length = 32 ∧ num (validatorDerive (ptn 65)) =
    0xa8f83f9dfd4d100ca32766d2acd26c23f85c6fd79a137dd68ebccfc1c305fd51 := by decide +kernel
theorem runHash_65 : (runHash (ptn 65)).length = 32 ∧ num (runHash (ptn 65)) =
    0xee3d266bcb0ec3d1d8f2633ac9e8b68eaace990efdffe82b6ddf70bea05f1ede := by decide +kernel
theorem runKeyed_65 : (runKeyed (key ++ ptn 65)).length = 32 ∧ num (runKeyed (key ++ ptn 65)) =
    0x726e32b491156e71f054dc6ea88829b5dbfc12ac71c37792cbacd2a2efeda4c0 := by decide +kernel
theorem towerChunk_72 : (towerChunk (key ++ ptn 72)).length = 32 ∧ num (towerChunk (key ++ ptn 72)) =
    0xb0b2cb8f94a6531ef65cc345ebaea94a406e66cdd56bf5abe0b80213d42a9477 := by decide +kernel
theorem leafKeyed_72 : (leafKeyed (key ++ ptn 72)).length = 32 ∧ num (leafKeyed (key ++ ptn 72)) =
    0xb0b2cb8f94a6531ef65cc345ebaea94a406e66cdd56bf5abe0b80213d42a9477 := by decide +kernel
theorem cellKeyed_65 : (cellKeyed (key ++ ptn 65)).length = 160 ∧ num (cellKeyed (key ++ ptn 65)) =
    0x3127a9bef9b08f78ca49443723e93acb1039685e2239243fed3726e97d4941904b2943cb965db7b872a65659de7ac60f9f3b7b51e3ede65b274130d7a35dfcf2223c3e41cdf2fe201fec2227151192d1e5d1ba3ab4bfd4d3026b596af495e7d5726e32b491156e71f054dc6ea88829b5dbfc12ac71c37792cbacd2a2efeda4c0726e32b491156e71f054dc6ea88829b5dbfc12ac71c37792cbacd2a2efeda4c0 := by decide +kernel
theorem leafDerive_2 : (leafDerive (ptn 2)).length = 32 ∧ num (leafDerive (ptn 2)) =
    0x12d3cba57d8c450e0ce773b3a11275f70b6ca27bce2b1e36f7914d647a54ab7b := by decide +kernel
theorem cellDerive_6 : (cellDerive (ptn 6)).length = 32 ∧ num (cellDerive (ptn 6)) =
    0x8c7aa53e9a2f4ab7991c57110bef2bedb71e57a0901f5e0f0bef979e13fa1ade := by decide +kernel
theorem chainSigner_136 : (chainSigner (ptn 136)).length = 32 ∧ num (chainSigner (ptn 136)) =
    0x6d580d4fcefa3fe6156a264c77e490328e07605991da9253033fd1bf1bc6f70a := by decide +kernel
theorem byteSigner_72 : (byteSigner (key ++ ptn 72)).length = 32 ∧ num (byteSigner (key ++ ptn 72)) =
    0x8be0c5ea49221e34b4bb652216c56e7289cdd8d4747f85f01d80386a02f835ef := by decide +kernel
theorem primeSigner_136 : (primeSigner (ptn 136)).length = 64 ∧ num (primeSigner (ptn 136)) =
    0x6aa1ee50bb394df7402ac7b664aa43d245049cba69717aeee6a076954ba693166d580d4fcefa3fe6156a264c77e490328e07605991da9253033fd1bf1bc6f70a := by decide +kernel
theorem signerSeed_64 : (signerSeed (key ++ ptn 64)).length = 128 ∧ num (signerSeed (key ++ ptn 64)) =
    0xfaf9b89dfa9d0f3d26972d62eb89cbad0c5366b341ccd2d8b7ec36bb22e2ba239b7a8a8fca5eab3022f92111bef14d249802a54177f14f5b8157b461bba0145860cdfcab25a2004b157698d5ed08808595ce90807aba36f1c72587c979a62a9cbe2407d976d75600a098210db3454da933e0e81fa6227ae476155d5fea35896e := by decide +kernel
theorem validatorCall_0 : (validatorCall (ptn 0)).length = 64 ∧ num (validatorCall (ptn 0)) =
    0x3a24086c208ba99c86ccb885e0df8d33503033cd9ff0aa7f6bf29ab6e7030fe062321fe4ca939accb712c1adc925cb9b49c9dc36ea4d40a0a6a1f9f5b94913af := by decide +kernel
theorem validatorCall_63 : (validatorCall (ptn 63)).length = 64 ∧ num (validatorCall (ptn 63)) =
    0x0c474e7fe7bcae6ebc2beac3deb5a9909ab43b1fdd7bcbd7f49a7d1e2b0197117bdbb72776206e5da80be84c833d7c2998377b7fdf7094be83adda94a537bce9 := by decide +kernel
theorem terminalCall_0 : (terminalCall (ptn 0)).length = 64 ∧ num (terminalCall (ptn 0)) =
    0x3a24086c208ba99c86ccb885e0df8d33503033cd9ff0aa7f6bf29ab6e7030fe062321fe4ca939accb712c1adc925cb9b49c9dc36ea4d40a0a6a1f9f5b94913af := by decide +kernel
theorem terminalCall_63 : (terminalCall (ptn 63)).length = 64 ∧ num (terminalCall (ptn 63)) =
    0x0c474e7fe7bcae6ebc2beac3deb5a9909ab43b1fdd7bcbd7f49a7d1e2b0197117bdbb72776206e5da80be84c833d7c2998377b7fdf7094be83adda94a537bce9 := by decide +kernel
theorem primeCall_0 : (primeCall (ptn 0)).length = 64 ∧ num (primeCall (ptn 0)) =
    0x3a24086c208ba99c86ccb885e0df8d33503033cd9ff0aa7f6bf29ab6e7030fe062321fe4ca939accb712c1adc925cb9b49c9dc36ea4d40a0a6a1f9f5b94913af := by decide +kernel
theorem primeCall_63 : (primeCall (ptn 63)).length = 64 ∧ num (primeCall (ptn 63)) =
    0x0c474e7fe7bcae6ebc2beac3deb5a9909ab43b1fdd7bcbd7f49a7d1e2b0197117bdbb72776206e5da80be84c833d7c2998377b7fdf7094be83adda94a537bce9 := by decide +kernel
theorem ledgerSeek_slot : (ledgerSeek (key ++ head 0x717000010006 27 ++ ptn 64)).length = 32 ∧ num (ledgerSeek (key ++ head 0x717000010006 27 ++ ptn 64)) =
    0x7ee8eaa18cc50bbd5659bed41f28a8b572aecbf1df3675bf5037d70f573f1581 := by decide +kernel
theorem ledgerSeek_leaf : (ledgerSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)).length = 32 ∧ num (ledgerSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)) =
    0xe492584483c0de7cae083afd2678c52949930c43d201f227be6f1b0ed213161c := by decide +kernel
theorem ledgerSeek_58 : (ledgerSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)).length = 32 ∧ num (ledgerSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)) =
    0x409065786d01904f3c6e6d8af920aaa0677abde30330e6baef934f5c0b43afef := by decide +kernel
theorem ledgerSeek_64 : (ledgerSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)).length = 32 ∧ num (ledgerSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)) =
    0x3edec6c63b8378be5f7f3031cce244596fb494abc77216a74c48ecec0e1e8dd3 := by decide +kernel
theorem keyFileSeek_slot : (keyFileSeek (key ++ head 0x717000010006 27 ++ ptn 64)).length = 64 ∧ num (keyFileSeek (key ++ head 0x717000010006 27 ++ ptn 64)) =
    0x1f529bbbfcd5bfb52b2339b90616585ee9bbd79147c903562a46fd25532ac4a17ee8eaa18cc50bbd5659bed41f28a8b572aecbf1df3675bf5037d70f573f1581 := by decide +kernel
theorem keyFileSeek_leaf : (keyFileSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)).length = 64 ∧ num (keyFileSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)) =
    0x8bbe77e496a1678a14f518d1b4261a91e28834ac6b596093c576a6da1b2d2eaae492584483c0de7cae083afd2678c52949930c43d201f227be6f1b0ed213161c := by decide +kernel
theorem keyFileSeek_58 : (keyFileSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)).length = 64 ∧ num (keyFileSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)) =
    0xaac7176841efa3d8ea6612a789fe517244a636e78ec90330da5f4ea19f2da9d5409065786d01904f3c6e6d8af920aaa0677abde30330e6baef934f5c0b43afef := by decide +kernel
theorem keyFileSeek_64 : (keyFileSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)).length = 64 ∧ num (keyFileSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)) =
    0xd51ab2dc2628a1bccc56dbad03b340c495e319b2735af5b38bfc96c58e86b25c3edec6c63b8378be5f7f3031cce244596fb494abc77216a74c48ecec0e1e8dd3 := by decide +kernel
theorem proofSeek_slot : (proofSeek (key ++ head 0x717000010006 27 ++ ptn 64)).length = 64 ∧ num (proofSeek (key ++ head 0x717000010006 27 ++ ptn 64)) =
    0x1f529bbbfcd5bfb52b2339b90616585ee9bbd79147c903562a46fd25532ac4a17ee8eaa18cc50bbd5659bed41f28a8b572aecbf1df3675bf5037d70f573f1581 := by decide +kernel
theorem proofSeek_leaf : (proofSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)).length = 64 ∧ num (proofSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)) =
    0x8bbe77e496a1678a14f518d1b4261a91e28834ac6b596093c576a6da1b2d2eaae492584483c0de7cae083afd2678c52949930c43d201f227be6f1b0ed213161c := by decide +kernel
theorem proofSeek_58 : (proofSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)).length = 64 ∧ num (proofSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)) =
    0xaac7176841efa3d8ea6612a789fe517244a636e78ec90330da5f4ea19f2da9d5409065786d01904f3c6e6d8af920aaa0677abde30330e6baef934f5c0b43afef := by decide +kernel
theorem proofSeek_64 : (proofSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)).length = 64 ∧ num (proofSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)) =
    0xd51ab2dc2628a1bccc56dbad03b340c495e319b2735af5b38bfc96c58e86b25c3edec6c63b8378be5f7f3031cce244596fb494abc77216a74c48ecec0e1e8dd3 := by decide +kernel
theorem towerSeek_slot : (towerSeek (key ++ head 0x717000010006 27 ++ ptn 64)).length = 64 ∧ num (towerSeek (key ++ head 0x717000010006 27 ++ ptn 64)) =
    0x1f529bbbfcd5bfb52b2339b90616585ee9bbd79147c903562a46fd25532ac4a17ee8eaa18cc50bbd5659bed41f28a8b572aecbf1df3675bf5037d70f573f1581 := by decide +kernel
theorem towerSeek_leaf : (towerSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)).length = 64 ∧ num (towerSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)) =
    0x8bbe77e496a1678a14f518d1b4261a91e28834ac6b596093c576a6da1b2d2eaae492584483c0de7cae083afd2678c52949930c43d201f227be6f1b0ed213161c := by decide +kernel
theorem towerSeek_58 : (towerSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)).length = 64 ∧ num (towerSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)) =
    0xaac7176841efa3d8ea6612a789fe517244a636e78ec90330da5f4ea19f2da9d5409065786d01904f3c6e6d8af920aaa0677abde30330e6baef934f5c0b43afef := by decide +kernel
theorem towerSeek_64 : (towerSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)).length = 64 ∧ num (towerSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)) =
    0xd51ab2dc2628a1bccc56dbad03b340c495e319b2735af5b38bfc96c58e86b25c3edec6c63b8378be5f7f3031cce244596fb494abc77216a74c48ecec0e1e8dd3 := by decide +kernel
theorem registerSeek_slot : (registerSeek (key ++ head 0x717000010006 27 ++ ptn 64)).length = 64 ∧ num (registerSeek (key ++ head 0x717000010006 27 ++ ptn 64)) =
    0x1f529bbbfcd5bfb52b2339b90616585ee9bbd79147c903562a46fd25532ac4a17ee8eaa18cc50bbd5659bed41f28a8b572aecbf1df3675bf5037d70f573f1581 := by decide +kernel
theorem registerSeek_leaf : (registerSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)).length = 64 ∧ num (registerSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)) =
    0x8bbe77e496a1678a14f518d1b4261a91e28834ac6b596093c576a6da1b2d2eaae492584483c0de7cae083afd2678c52949930c43d201f227be6f1b0ed213161c := by decide +kernel
theorem registerSeek_58 : (registerSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)).length = 64 ∧ num (registerSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)) =
    0xaac7176841efa3d8ea6612a789fe517244a636e78ec90330da5f4ea19f2da9d5409065786d01904f3c6e6d8af920aaa0677abde30330e6baef934f5c0b43afef := by decide +kernel
theorem registerSeek_64 : (registerSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)).length = 64 ∧ num (registerSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)) =
    0xd51ab2dc2628a1bccc56dbad03b340c495e319b2735af5b38bfc96c58e86b25c3edec6c63b8378be5f7f3031cce244596fb494abc77216a74c48ecec0e1e8dd3 := by decide +kernel
theorem slotSeek_slot : (slotSeek (key ++ head 0x717000010006 27 ++ ptn 64)).length = 64 ∧ num (slotSeek (key ++ head 0x717000010006 27 ++ ptn 64)) =
    0x1f529bbbfcd5bfb52b2339b90616585ee9bbd79147c903562a46fd25532ac4a17ee8eaa18cc50bbd5659bed41f28a8b572aecbf1df3675bf5037d70f573f1581 := by decide +kernel
theorem slotSeek_leaf : (slotSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)).length = 64 ∧ num (slotSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)) =
    0x8bbe77e496a1678a14f518d1b4261a91e28834ac6b596093c576a6da1b2d2eaae492584483c0de7cae083afd2678c52949930c43d201f227be6f1b0ed213161c := by decide +kernel
theorem slotSeek_58 : (slotSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)).length = 64 ∧ num (slotSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)) =
    0xaac7176841efa3d8ea6612a789fe517244a636e78ec90330da5f4ea19f2da9d5409065786d01904f3c6e6d8af920aaa0677abde30330e6baef934f5c0b43afef := by decide +kernel
theorem slotSeek_64 : (slotSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)).length = 64 ∧ num (slotSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)) =
    0xd51ab2dc2628a1bccc56dbad03b340c495e319b2735af5b38bfc96c58e86b25c3edec6c63b8378be5f7f3031cce244596fb494abc77216a74c48ecec0e1e8dd3 := by decide +kernel
theorem runSeek_slot : (runSeek (key ++ head 0x717000010006 27 ++ ptn 64)).length = 64 ∧ num (runSeek (key ++ head 0x717000010006 27 ++ ptn 64)) =
    0x1f529bbbfcd5bfb52b2339b90616585ee9bbd79147c903562a46fd25532ac4a17ee8eaa18cc50bbd5659bed41f28a8b572aecbf1df3675bf5037d70f573f1581 := by decide +kernel
theorem runSeek_leaf : (runSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)).length = 64 ∧ num (runSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)) =
    0x8bbe77e496a1678a14f518d1b4261a91e28834ac6b596093c576a6da1b2d2eaae492584483c0de7cae083afd2678c52949930c43d201f227be6f1b0ed213161c := by decide +kernel
theorem runSeek_58 : (runSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)).length = 64 ∧ num (runSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)) =
    0xaac7176841efa3d8ea6612a789fe517244a636e78ec90330da5f4ea19f2da9d5409065786d01904f3c6e6d8af920aaa0677abde30330e6baef934f5c0b43afef := by decide +kernel
theorem runSeek_64 : (runSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)).length = 64 ∧ num (runSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)) =
    0xd51ab2dc2628a1bccc56dbad03b340c495e319b2735af5b38bfc96c58e86b25c3edec6c63b8378be5f7f3031cce244596fb494abc77216a74c48ecec0e1e8dd3 := by decide +kernel
theorem validatorSeek_slot : (validatorSeek (key ++ head 0x717000010006 27 ++ ptn 64)).length = 64 ∧ num (validatorSeek (key ++ head 0x717000010006 27 ++ ptn 64)) =
    0x1f529bbbfcd5bfb52b2339b90616585ee9bbd79147c903562a46fd25532ac4a17ee8eaa18cc50bbd5659bed41f28a8b572aecbf1df3675bf5037d70f573f1581 := by decide +kernel
theorem validatorSeek_leaf : (validatorSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)).length = 64 ∧ num (validatorSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)) =
    0x8bbe77e496a1678a14f518d1b4261a91e28834ac6b596093c576a6da1b2d2eaae492584483c0de7cae083afd2678c52949930c43d201f227be6f1b0ed213161c := by decide +kernel
theorem validatorSeek_58 : (validatorSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)).length = 64 ∧ num (validatorSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)) =
    0xaac7176841efa3d8ea6612a789fe517244a636e78ec90330da5f4ea19f2da9d5409065786d01904f3c6e6d8af920aaa0677abde30330e6baef934f5c0b43afef := by decide +kernel
theorem validatorSeek_64 : (validatorSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)).length = 64 ∧ num (validatorSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)) =
    0xd51ab2dc2628a1bccc56dbad03b340c495e319b2735af5b38bfc96c58e86b25c3edec6c63b8378be5f7f3031cce244596fb494abc77216a74c48ecec0e1e8dd3 := by decide +kernel
theorem terminalSeek_slot : (terminalSeek (key ++ head 0x717000010006 27 ++ ptn 64)).length = 64 ∧ num (terminalSeek (key ++ head 0x717000010006 27 ++ ptn 64)) =
    0x1f529bbbfcd5bfb52b2339b90616585ee9bbd79147c903562a46fd25532ac4a17ee8eaa18cc50bbd5659bed41f28a8b572aecbf1df3675bf5037d70f573f1581 := by decide +kernel
theorem terminalSeek_leaf : (terminalSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)).length = 64 ∧ num (terminalSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)) =
    0x8bbe77e496a1678a14f518d1b4261a91e28834ac6b596093c576a6da1b2d2eaae492584483c0de7cae083afd2678c52949930c43d201f227be6f1b0ed213161c := by decide +kernel
theorem terminalSeek_58 : (terminalSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)).length = 64 ∧ num (terminalSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)) =
    0xaac7176841efa3d8ea6612a789fe517244a636e78ec90330da5f4ea19f2da9d5409065786d01904f3c6e6d8af920aaa0677abde30330e6baef934f5c0b43afef := by decide +kernel
theorem terminalSeek_64 : (terminalSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)).length = 64 ∧ num (terminalSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)) =
    0xd51ab2dc2628a1bccc56dbad03b340c495e319b2735af5b38bfc96c58e86b25c3edec6c63b8378be5f7f3031cce244596fb494abc77216a74c48ecec0e1e8dd3 := by decide +kernel
theorem primeSeek_slot : (primeSeek (key ++ head 0x717000010006 27 ++ ptn 64)).length = 64 ∧ num (primeSeek (key ++ head 0x717000010006 27 ++ ptn 64)) =
    0x1f529bbbfcd5bfb52b2339b90616585ee9bbd79147c903562a46fd25532ac4a17ee8eaa18cc50bbd5659bed41f28a8b572aecbf1df3675bf5037d70f573f1581 := by decide +kernel
theorem primeSeek_leaf : (primeSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)).length = 64 ∧ num (primeSeek (key ++ head 0x2c0500000000007 27 ++ ptn 64)) =
    0x8bbe77e496a1678a14f518d1b4261a91e28834ac6b596093c576a6da1b2d2eaae492584483c0de7cae083afd2678c52949930c43d201f227be6f1b0ed213161c := by decide +kernel
theorem primeSeek_58 : (primeSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)).length = 64 ∧ num (primeSeek (key ++ head 0x3ffffffffffffff 27 ++ ptn 64)) =
    0xaac7176841efa3d8ea6612a789fe517244a636e78ec90330da5f4ea19f2da9d5409065786d01904f3c6e6d8af920aaa0677abde30330e6baef934f5c0b43afef := by decide +kernel
theorem primeSeek_64 : (primeSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)).length = 64 ∧ num (primeSeek (key ++ head 0xffffffffffffffff 255 ++ ptn 64)) =
    0xd51ab2dc2628a1bccc56dbad03b340c495e319b2735af5b38bfc96c58e86b25c3edec6c63b8378be5f7f3031cce244596fb494abc77216a74c48ecec0e1e8dd3 := by decide +kernel
theorem registryKey_128 : (registryKey (ptn 128)).length = 32 ∧ num (registryKey (ptn 128)) =
    0x71fa564b6005bfe1fb77006d1bc5ef1a7fb89a9340aec6c2db1ba6962aa663a6 := by delta registryKey; rw [LedgerRules.BackendDecider.b2_eq_fast]; decide +kernel
theorem registryKey_136 : (registryKey (ptn 136)).length = 32 ∧ num (registryKey (ptn 136)) =
    0x54756cf4f68697031c82abe0b7b1d0629089ce6dde85104e16ef2689d02ef9da := by delta registryKey; rw [LedgerRules.BackendDecider.b2_eq_fast]; decide +kernel
theorem towerBlock_128 : (towerBlock (ptn 128)).length = 64 ∧ num (towerBlock (ptn 128)) =
    0x7306748a43ebc2418dbe4c68ec207449f71573bcd5a9ec97428e05719972424e50d1c2224192fd283a555f0ab51d0554192a96947b82c9502c24e8c0788589d0 := by delta towerBlock; rw [TowerProofs.GSeal.ImagePinning.gB_eq_fast]; decide +kernel
theorem terminalBlock_128 : (terminalBlock (ptn 128)).length = 64 ∧ num (terminalBlock (ptn 128)) =
    0xb1ed17a79031f99decce38dfffda08f54aceeea140e896b574fb5715a0bc3f06832c19db248c08ff102118fac47d4477fc2847418c3008263a86a5e466a8e83b := by delta terminalBlock; rw [TerminalVerifier.g2_eq_fast]; decide +kernel
theorem validatorKey_40 : (validatorKey (ptn 40)).length = 32 ∧ num (validatorKey (ptn 40)) =
    0x12edf0a7172e6cd7fc66aa5fa9f6c74c273bb08754793835c10602170d39bd19 := by delta validatorKey ReadStatement.keyOf; rw [Words.blake2bU_eq_fast]; decide +kernel
theorem validatorKey_200 : (validatorKey (ptn 200)).length = 32 ∧ num (validatorKey (ptn 200)) =
    0xf795783ec1e66b50672348c7d515162e9532190130dcf7dbf246f0e487245993 := by delta validatorKey ReadStatement.keyOf; rw [Words.blake2bU_eq_fast]; decide +kernel
theorem shake128_0 : (shake128 (ptn 0)).length = 168 ∧ num (shake128 (ptn 0)) =
    0xa9fcb07cf4eee7aeefbdaa140b587a169f844c5e9fcd0700afa8cc8c364d4723565f76adcfa7cd17ea20513a0b1abf1cbcc8102e30049adf38d5594bcc7bbbefa559c3aadfd6dfbab28550436a5ed235889174d9586a91ab752ffa9a1660d2b862dc233c87ccb835e257aef9e3a1a89c63a3e8584afa016e682afdee0afb3c10934b0088a9eeb13c26ef66faac6e1aeb88bceff693803bd73e850576504560617d828fe8a42b9c7f := by delta shake128 keccak; rw [TowerProofs.KeccakPerm.fL_eq_fast]; decide +kernel
theorem shake128_200 : (shake128 (ptn 200)).length = 168 ∧ num (shake128 (ptn 200)) =
    0x8df9b349d3baa4fbb10440cae9859832d1337a1bdb40cfe0ecb8b9589ed69e91c80c539f302440b1f370bc9b7fb7feabdeee7f348b404257979347e512fecb1dcb0a159199c9f693739635279286d505ec8bab5fb47d3ff0b2685bbd218d2e0ba6db6bb56c8878f753faa564160871f611b9e64542a373357f870d1b62d5abe794d83d39b1c343e1695dad792ca9581868c201d6212af4665c66e0d8b8f806e61a80311eca34420c := by delta shake128 keccak; rw [TowerProofs.KeccakPerm.fL_eq_fast]; decide +kernel
theorem shake256_0 : (shake256 (ptn 0)).length = 136 ∧ num (shake256 (ptn 0)) =
    0xdd1f3b9e1022d1f386cf16cd6b2a5295e51151c185c146d810502c46385c77c2b78ff54655c79e34532886ab0ebc84ef7b93928e3c2207dce35ab4d0edc72c695739b16f61961e14bec4b7b3ac2e294086b49a47491c82fcf692b5679d0105cb00f2c0d8ddc45dd72f76d56e64270cb5821bb862ea52cd3f24eb3e74eb3f3b23138da80b2bddb946 := by delta shake256 keccak; rw [TowerProofs.KeccakPerm.fL_eq_fast]; decide +kernel
theorem shake256_200 : (shake256 (ptn 200)).length = 136 ∧ num (shake256 (ptn 200)) =
    0xd2e6762bc52c01b8bdac2bec67f8c598ceed6f79ed1860d29af13c3c9ec427813aff999e72f9fe6c17eb54a5833e453d0db618a29a621c49cd8de0cc3b85e99ebfe4f168b06822e6faec5a1ddb8ca98bc173f6b71ae222a0e566f4e741a8644936947a45bd7fa0e35e7ab0afb59c9ebab18739bbe4c59f3b827f969ac7e1b1bfd3052b2703cae14e := by delta shake256 keccak; rw [TowerProofs.KeccakPerm.fL_eq_fast]; decide +kernel
theorem validatorShake_0 : (validatorShake (ptn 0)).length = 136 ∧ num (validatorShake (ptn 0)) =
    0xdd1f3b9e1022d1f386cf16cd6b2a5295e51151c185c146d810502c46385c77c2b78ff54655c79e34532886ab0ebc84ef7b93928e3c2207dce35ab4d0edc72c695739b16f61961e14bec4b7b3ac2e294086b49a47491c82fcf692b5679d0105cb00f2c0d8ddc45dd72f76d56e64270cb5821bb862ea52cd3f24eb3e74eb3f3b23138da80b2bddb946 := by delta validatorShake ReadStatement.kec; rw [Words.keccakU_eq_fast]; decide +kernel
theorem validatorShake_200 : (validatorShake (ptn 200)).length = 136 ∧ num (validatorShake (ptn 200)) =
    0xd2e6762bc52c01b8bdac2bec67f8c598ceed6f79ed1860d29af13c3c9ec427813aff999e72f9fe6c17eb54a5833e453d0db618a29a621c49cd8de0cc3b85e99ebfe4f168b06822e6faec5a1ddb8ca98bc173f6b71ae222a0e566f4e741a8644936947a45bd7fa0e35e7ab0afb59c9ebab18739bbe4c59f3b827f969ac7e1b1bfd3052b2703cae14e := by delta validatorShake ReadStatement.kec; rw [Words.keccakU_eq_fast]; decide +kernel
theorem validatorTurbo_0 : (validatorTurbo (ptn 0)).length = 168 ∧ num (validatorTurbo (ptn 0)) =
    0xe1ef2584d79ab6b5c39a1528257be89f0434b535d6e588f8ba45e8743e420a2ad1eb70c4f01995b7c6d70fccb0623e449becd89b9098c394eaebc3e11927044410e7ae10f49bcaa5f27cd5ab16b01f0163ee195f3452b7568b07b99738c10a6451dc85e37c13dfdbdfc86254c091163263737358df3b19e8153cc085234ca0846ce5daa4e2ca8c3e4cb7c1f21ae41c1f54ecdd97a345d98c53bb177d27179216f2af83591c5f411e := by delta validatorTurbo ReadStatement.kec; rw [Words.keccakU_eq_fast]; decide +kernel
theorem validatorTurbo_17 : (validatorTurbo (ptn 17)).length = 168 ∧ num (validatorTurbo (ptn 17)) =
    0xd06977fef3d129419f69a459b555209ee8ce05cc565a85db81a9e5c41c32a8140ca8aed6f79321b6c1ce945a7644e37a93f92ef1c6adcc11bdeb2ebfc6e507fd8e7021d63dc541ffc372b7da4a0d1fb4fb2caf448f2515c6df89d8a52550ba441c2dc6d1cae3fad0577e3af2e2ecb4f8897dbfbb67cfe46246d0f7651d6dace131eaf2c9fd7065ac33121611a1a69c26ecd9bfffa4a1c2e4c64e55cae0ed70db19c8baa336d0979c := by delta validatorTurbo ReadStatement.kec; rw [Words.keccakU_eq_fast]; decide +kernel
theorem validatorTurbo_289 : (validatorTurbo (ptn 289)).length = 168 ∧ num (validatorTurbo (ptn 289)) =
    0x4f0cf3a4ec3fc525b3ac301c6ca3c36728274f458bca3f42418c9bf67dc342c685e157a14e9c8cc90064da1efd88f1a109ac7b822ceb85932a910ca826f0aa92304a3da1eed0333fa9a9c5970339b4bf0e7ab886a9eb93125ead193aaafd934210cfb9a2de0b49cc4577a1d04e006a347dfcb0de2771b88c6aa4b68b03fa742673b5d6d4910f88a7d224a623725de740006210bebd60bee0e1da5c7fb0c907fcf726019e277cc796 := by delta validatorTurbo ReadStatement.kec; rw [Words.keccakU_eq_fast]; decide +kernel
theorem treeTurbo_0 : (treeTurbo (ptn 0)).length = 32 ∧ num (treeTurbo (ptn 0)) =
    0x4cb7c1f21ae41c1f54ecdd97a345d98c53bb177d27179216f2af83591c5f411e := by delta treeTurbo; rw [LedgerRules.ChainCircuits.QuadByteHash.p12_eq_fast]; decide +kernel
theorem treeTurbo_17 : (treeTurbo (ptn 17)).length = 32 ∧ num (treeTurbo (ptn 17)) =
    0x33121611a1a69c26ecd9bfffa4a1c2e4c64e55cae0ed70db19c8baa336d0979c := by delta treeTurbo; rw [LedgerRules.ChainCircuits.QuadByteHash.p12_eq_fast]; decide +kernel
theorem loggedTurbo_0 : (loggedTurbo (ptn 0)).length = 64 ∧ num (loggedTurbo (ptn 0)) =
    0xb00d604755990dc21cec136ebbfaba2f007fdd06df326beb60ea912ee1c0ed11dbe7f8189af53510c663662cdc9576c513ae05f967ec02781c87eaaf9d327a36 := by delta loggedTurbo; rw [logged_eq]; decide +kernel
theorem loggedTurbo_17 : (loggedTurbo (ptn 17)).length = 64 ∧ num (loggedTurbo (ptn 17)) =
    0xc7e9d8a54d0587d644601c0945c8d20b97e0fbc072e6f9bf0f0ab4789dc522cbe5a980372ffa901001f54348a54e797835923598933761be1f196a0e30b0bab3 := by delta loggedTurbo; rw [logged_eq]; decide +kernel
theorem loggedTurbo_289 : (loggedTurbo (ptn 289)).length = 64 ∧ num (loggedTurbo (ptn 289)) =
    0xc0658b730a3c21b8d74ab9098a072cfe166311805860784bebe6b7e8837b5ee3cacf0593cdd4b9be75dfc631de2f881057c9fd727384c0240478908edb10b866 := by delta loggedTurbo; rw [logged_eq]; decide +kernel
theorem poolSha_abc : (poolSha [97, 98, 99]).length = 32 ∧ num (poolSha [97, 98, 99]) =
    0xad1500f261ff10b49c7a1796a36103b02322ae5dde404141eacf018fbf1678ba := by delta poolSha; rw [LedgerRules.ChainCircuits.TransparentLane.sha256_eq_fast]; decide +kernel
theorem poolSha_119 : (poolSha (ptn 119)).length = 32 ∧ num (poolSha (ptn 119)) =
    0xc67e8fd1396d1afac39528ede63851cdd8a22497427f84f077a7c3d77e7918da := by delta poolSha; rw [LedgerRules.ChainCircuits.TransparentLane.sha256_eq_fast]; decide +kernel
theorem signerSha_abc : (signerSha [97, 98, 99]).length = 32 ∧ num (signerSha [97, 98, 99]) =
    0xad1500f261ff10b49c7a1796a36103b02322ae5dde404141eacf018fbf1678ba := by decide +kernel
theorem childTurbo_17 : (childTurbo (ptn 17)).length = 168 ∧ num (childTurbo (ptn 17)) =
    0xd06977fef3d129419f69a459b555209ee8ce05cc565a85db81a9e5c41c32a8140ca8aed6f79321b6c1ce945a7644e37a93f92ef1c6adcc11bdeb2ebfc6e507fd8e7021d63dc541ffc372b7da4a0d1fb4fb2caf448f2515c6df89d8a52550ba441c2dc6d1cae3fad0577e3af2e2ecb4f8897dbfbb67cfe46246d0f7651d6dace131eaf2c9fd7065ac33121611a1a69c26ecd9bfffa4a1c2e4c64e55cae0ed70db19c8baa336d0979c := by delta childTurbo; rw [Words.keccak12_eq_fast]; decide +kernel
end HashVectors
