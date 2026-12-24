import NistP.Inversion.DivstepLemmas
import NistP.Spec.Params

/-!
# Slow inputs: lower bounds for the number of steps

Except for the last two, the inputs were found by a search backwards from the end state, guided by the convex
hulls (`tools-divstep/slow_inputs.py`, `slow_pairs.cpp`), as in section 4.4 of Bernstein et al., EUROCRYPT 2026; the 256-bit inputs of
the half-delta and the original rule are also in the tests of libsecp256k1.  For the
half-delta rule they meet the upper bounds or miss them by one step; for the other rules a gap of 1.4 to 4.3%
to the convex-hull bound remains, but they show that these rules need more steps than the half-delta rule.
-/
namespace NistP.Inversion

set_option maxRecDepth 100000

/-- Some odd `f ≤ 2^b` and `0 ≤ g ≤ f` still have `g ≠ 0` after `n` steps. -/
def SlowZero (r : Rule) (b n : Nat) : Prop :=
  ∃ f g : Int, f % 2 = 1 ∧ 0 ≤ g ∧ g ≤ f ∧ f ≤ 2 ^ b ∧ (run r (start f g) n).g ≠ 0

/-- Some coprime odd `f ≤ 2^b` and `0 ≤ g ≤ f` have `f ≠ ±1` after `n` steps. -/
def SlowUnit (r : Rule) (b n : Nat) : Prop :=
  ∃ f g : Int, f % 2 = 1 ∧ 0 ≤ g ∧ g ≤ f ∧ f ≤ 2 ^ b ∧ Int.gcd f g = 1 ∧ (run r (start f g) n).f.natAbs ≠ 1

/-- STATUS: half-delta rule: 589 steps do not give `g = 0` for all 256-bit inputs. -/
theorem halfDelta_slow_zero_256 : SlowZero halfDelta 256 589 :=
  ⟨0xeec9f80577a885d22f8d37c1946187e26805ea27b26c5ae10aa38a02e2ea3157,
   0xeb40350da50b11d23183ae8e88ffced0ad11263b6d62cde5e5dc1e934ef8229c,
   by decide +kernel⟩

/-- STATUS: half-delta rule: 883 steps do not give `g = 0` for all 384-bit inputs. -/
theorem halfDelta_slow_zero_384 : SlowZero halfDelta 384 883 :=
  ⟨0xc43b2f75adcd37bdcfda76150c8b4e5f869406fd60797f41089ab548d493ca077a97848c36622e40b0bb5fb5fa21e463,
   0xbf447e24b81983fbffb85091b8340b1a33ed7551a666d712c0fd7b7a7ff5b13cc1437870c7b7f2a3810942ef192214d6,
   by decide +kernel⟩

/-- STATUS: half-delta rule: 1199 steps do not give `g = 0` for all 521-bit inputs. -/
theorem halfDelta_slow_zero_521 : SlowZero halfDelta 521 1199 :=
  ⟨0x1d324280e54f3acb061f1b6704cc182b22ca53e13d744e26c5b7e961cd4862976025ed9dd22af7b59101417bb2f628c36251831dbcf13dd274eac377bdcbc9171e3,
   0x1d11c6fac8c14fcb6fa2dd26726aa4cadf7947241e0eb779a9db6fb58985e021a3387a92c2311de997e4956f34336120135490cad5905937ecbfaacc020adf677d6,
   by decide +kernel⟩

/-- STATUS: half-delta rule: 881 steps do not give `f = ±1` for all coprime 384-bit inputs. -/
theorem halfDelta_slow_unit_384 : SlowUnit halfDelta 384 881 :=
  ⟨0xc25b6259c6a07841003a94686619a59786563259960f829b4b333948d8e6acb3f95f5a6ca49b7cb5aba37d771ba6e5c5,
   0xc0d2b408a961fb9b15719153d5df892161730210ed8fedbdcc05d7d74e77ee5cf0aad6534ac23ce662f02cf555abbdd4,
   by decide +kernel⟩

/-- STATUS: half-delta rule: 1197 steps do not give `f = ±1` for all coprime 521-bit inputs. -/
theorem halfDelta_slow_unit_521 : SlowUnit halfDelta 521 1197 :=
  ⟨0x1ce6298c81ac036d22504a142331a2a2fd81593940b8e9a5b4bc09d326959567bed301400835ad52e22527254f8032395231d244e0c08bc26bf0ee36c0f3fbf1f0d,
   0x1c4edd4601a7d232cba29feee8c83a99db55e17a723b49662f5c153f0d19d7f5e8f955ed0038b90ca4825e1b0ebdccb87eaec813aa87e23fdbfd433de0a2d96f9f4,
   by decide +kernel⟩

/-- STATUS: rule of period three: 1000 steps do not give `g = 0` for all 384-bit inputs. -/
theorem periodThree_slow_zero_384 : SlowZero periodThree 384 1000 :=
  ⟨0xc24e6bca9aac1ef3fb2ad6fdbfa830711f1d048571a7794d5dab05548b45db6694a03c6fd7254cbefcb49ef6a98aa3b1,
   0xbcbada676d7dae9447c0e0f262aba78b17cb586f10ef15b4073b8890a9a8dc64d86d1b3169553730bcc1adc31d655db8,
   by decide +kernel⟩

/-- STATUS: rule of period three: 1359 steps do not give `g = 0` for all 521-bit inputs. -/
theorem periodThree_slow_zero_521 : SlowZero periodThree 521 1359 :=
  ⟨0x1e7f5795200070207a18116962d33a56fbc2450483656b0e3793e886e961ce72d2eb1b510fb3a5e39cc446e516a63e34ce71c8d72f1f4ef8886034a36ac154aa9c3,
   0x1d64044007fd951cffa7953104834a8919a4970ddde0b5894512f68548d588bd4e5813797083e0625e327118520645c8cc7dd8a1c770a7ba07bf0c31d863a5cf6a8,
   by decide +kernel⟩

/-- STATUS: rule of period three: 998 steps do not give `f = ±1` for all coprime 384-bit inputs. -/
theorem periodThree_slow_unit_384 : SlowUnit periodThree 384 998 :=
  ⟨0xc24e6bca9aac1ef3fb2ad6fdbfa830711f1d048571a7794d5dab05548b45db6694a03c6fd7254cbefcb49ef6a98aa3b1,
   0xbcbada676d7dae9447c0e0f262aba78b17cb586f10ef15b4073b8890a9a8dc64d86d1b3169553730bcc1adc31d655db8,
   by decide +kernel⟩

/-- STATUS: rule of period three: 1356 steps do not give `f = ±1` for all coprime 521-bit inputs. -/
theorem periodThree_slow_unit_521 : SlowUnit periodThree 521 1356 :=
  ⟨0x1cf8ba18dd2a56ddc13517b3ed581c6b185745841f0e6ded02b5a7fc56801118a534d8434efd003c376cf4cdf5e4e9d6e44f38d48dcfe75aea353ba286d76740405,
   0x16de4a25d480a259aa456d65a213bcad292a8aae02869164f8936dcbc13e5cb4352f79efda553f108f6a5cabd79c7a216799fc314eec78ce2ebbce3a68d99b6ed18,
   by decide +kernel⟩

/-- STATUS: original rule (`δ = 1`): 712 steps do not give `g = 0` for all 256-bit inputs. -/
theorem oneDelta_slow_zero_256 : SlowZero oneDelta 256 712 :=
  ⟨0xf298d9096f22788cfe10900be0a76bdb07727d2ab374aca447b32ed08cca36e7,
   0xda9db35bfd9dae4b4c7c4544bef5ff49d5c903648f42f3ece5ad4345ee91e2e9,
   by decide +kernel⟩

/-- STATUS: original rule (`δ = 1`): 1068 steps do not give `g = 0` for all 384-bit inputs. -/
theorem oneDelta_slow_zero_384 : SlowZero oneDelta 384 1068 :=
  ⟨0xd66270a9e6736662df896ff4f91ade4e304b1e55a1dda12302cc0fa25c9d0197f772e63c89848a22d8d68db39e5187cf,
   0xd04a224f2fb6f190be914cec17d1622ab9b57edfcec7c6ef7598ac4eb73dc26b88b77f91c2e25e62befeeeb029ff4b51,
   by decide +kernel⟩

/-- STATUS: original rule (`δ = 1`): 1449 steps do not give `g = 0` for all 521-bit inputs. -/
theorem oneDelta_slow_zero_521 : SlowZero oneDelta 521 1449 :=
  ⟨0x1e3bb9545abd7313b9af4e0ab7e84765e57bdedf9f13a0da7c21a91344a4b9da4c3cebf0b69fd03acf145d9bbf3ebb6a14bebc2f13db2f06a94a7f58c1ad0986023,
   0x1df4f4a35caaf90b48d864cab1beb13d3eda19524c4a6c5f08202be035f83c8f8bb1cfbde4c2377bae9b8672dbc2b1ef01e7c644e368afae3a4db2477948952deed,
   by decide +kernel⟩

/-- STATUS: always-subtract rule: 1178 steps do not give `g = 0` for all 384-bit inputs. -/
theorem alwaysSubtract_slow_zero_384 : SlowZero alwaysSubtract 384 1178 :=
  ⟨0xd17c4144fd77c618cdc483897a2808a7937fd0be32fdd6275ca00f74c010348a5c8e9964b0035979f038a37b94e46e69,
   0xbb2a4146f897e3151510df948f886c3dd72c2ff2d0f61081d54a0220c97591f2aa6fce7d3b582f9ae235acb5cdb2f6b6,
   by decide +kernel⟩

/-- STATUS: always-subtract rule: 1599 steps do not give `g = 0` for all 521-bit inputs. -/
theorem alwaysSubtract_slow_zero_521 : SlowZero alwaysSubtract 521 1599 :=
  ⟨0x152849be3f3544ad509b29f7ad421b03f22a166cc705b7aab5e2279e70d9c878fdb938b052e82aa7e6da27d26e4777194cc87ac123333b46a2374a8e3fe4e6cd79f,
   0x1261d4d5cb157be871efb65f9f205fe64b16e8eabef22cf0da287c3dbfc77c1cf5055960d66a729428f95c767be1183972566ef00c9032ed05e78609cfa375b3794,
   by decide +kernel⟩

/-- STATUS: half-delta rule with signed inputs `|g| ≤ f ≤ 2^384`: 885 steps do not give `g = 0`. -/
theorem halfDelta_slow_signed_zero_384 :
    ∃ f g : Int, f % 2 = 1 ∧ |g| ≤ f ∧ f ≤ 2 ^ 384 ∧ (run halfDelta (start f g) 885).g ≠ 0 :=
  ⟨0xf79d4ec3634b6afb429ae3f2e437c7f88b0f4400ac5555f16e2ba2a975a75e2514b8d89ee8d485a827bab59ca045bd85,
   -0xf637a6cb8404ac7cc70f2faaed51c83faf758c661b6fe0bf7bb58319b9a48e71f1858b52098dc17720adff8a78202cb2,
   by decide +kernel⟩

/-- STATUS: half-delta rule with coprime signed inputs `|g| ≤ f ≤ 2^384`: 883 steps do not give `f = ±1`. -/
theorem halfDelta_slow_signed_unit_384 :
    ∃ f g : Int, f % 2 = 1 ∧ |g| ≤ f ∧ f ≤ 2 ^ 384 ∧ Int.gcd f g = 1 ∧
      (run halfDelta (start f g) 883).f.natAbs ≠ 1 :=
  ⟨0xf6a9ef07b21cdefd7a8b764c83f08b29e00c92ded3d2526bf97e71fd63835d1c2a1a22d5709725e56b9592ea4ebbaa53,
   -0xf43b0ebe32628cf1b7f9dc2718a13b7b353e5471e2c2877bd795fdd06d390def8540ffeee39872205d3d59bba5090816,
   by decide +kernel⟩

/-! ## The fixed modulus `2^521 - 1`

With `f` fixed we used a forward search over the bits of `g`; the slowest inputs found are well below the
bounds. -/

/-- STATUS: half-delta rule, `f = 2^521 - 1`: some input needs at least 1119 steps. -/
theorem halfDelta_slow_p521 : ∃ g : Int, 0 ≤ g ∧ g < params521.p ∧
    (run halfDelta (start params521.p g) 1118).g ≠ 0 :=
  ⟨0x1cfa972b58bd91baac7abd29413cd6bd150fc0dc9040e69dc9884bcafb88edf3fe0adf96dabffa923379a31552139da695bfc6abaa355122c086a94d23b2cad02e4,
   by decide +kernel⟩

/-- STATUS: rule of period three, `f = 2^521 - 1`: some input needs at least 1214 steps. -/
theorem periodThree_slow_p521 : ∃ g : Int, 0 ≤ g ∧ g < params521.p ∧
    (run periodThree (start params521.p g) 1213).g ≠ 0 :=
  ⟨0x1db6ee3330b447af7c1ea914f1c1aa6b91654d46d6ab6115113c0286b78320beda9be186002d6c5c99ddb19acc2ffa4fe960fbbbd589e5dfde20f50553c40cc47,
   by decide +kernel⟩

end NistP.Inversion
