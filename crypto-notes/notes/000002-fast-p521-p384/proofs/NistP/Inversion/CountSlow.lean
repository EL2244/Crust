import NistP.Inversion.CountLower
import NistP.Inversion.CountMixed

/-!
# Slow inputs for the mixed rules and for the four moduli

The pairs for the mixed rules come from the backward search (`tools-divstep/slow_pairs.cpp`).  For a fixed modulus of `b`
bits the parities of the first `b` steps can be chosen; `tools-divstep/slow_fixed.cpp` chooses slow ones and tries `2^32` to
`2^36` inputs for luck in the rest.  They are hardly the slowest.
-/
namespace NistP.Inversion

set_option maxRecDepth 100000

/-- STATUS: rule of period 50: 1007 steps do not give `g = 0` for all 384-bit inputs. -/
theorem periodFifty_slow_zero_384 : SlowZero periodFifty 384 1007 :=
  ⟨0xbf03118c5467755087dcdb2dc29ff532e214e1ace1d20165e70177075a8d187962503801945cfd2bd13a4ae7cc96ba03,
   0xbe6fd679dd82fc6ebf6a359084280a44e53ec1299e1719398c2a79d97f8d1c02c626ed91f76ebdb995eabfcabf7f0868,
   by decide +kernel⟩

/-- STATUS: rule of period 50: 1368 steps do not give `g = 0` for all 521-bit inputs. -/
theorem periodFifty_slow_zero_521 : SlowZero periodFifty 521 1368 :=
  ⟨0x1b175fcf8e98c2c1542e05465cefb89dba85124818beeb050cef50409a0a1ddc89908f27284f84d114d75da5e93516d28e1194c8b44da40a6cd070abac37f9fe363,
   0x17d5fe1094d126a2ad65eaa3cf08f28b50cfac04c71c4ee204de8b90d835c9e09a360803848faebe706cf7b8a060aaf5c2aa7f1590cdb573e99fa50a595cdc5cd68,
   by decide +kernel⟩

/-- STATUS: rule of period 50: 1005 steps do not give `f = ±1` for all coprime 384-bit inputs. -/
theorem periodFifty_slow_unit_384 : SlowUnit periodFifty 384 1005 :=
  ⟨0xcbc1c33e0d77afa4196712003422581f8db6b8bd58556f3b3754b105f5b62760717e4254642b1c59d5f264221a6a12db,
   0xae4adc0c62dc95037aff123e4ad432d771ef7b986e08a115e8a1a5ae7ff6bcb4717bcd842022b95cafe6ffe7d694a5a8,
   by decide +kernel⟩

/-- STATUS: rule of period 50: 1366 steps do not give `f = ±1` for all coprime 521-bit inputs. -/
theorem periodFifty_slow_unit_521 : SlowUnit periodFifty 521 1366 :=
  ⟨0x1ea81199d90a4a51241a6d6d064fc548c617d66e31430022aec7b73f5a4e9ef0da6b019d5606981a7a18fc8a5323084628bea2226ef28cf2c4227587d7bc453aebf,
   0x1b20a84b2c6886d794e406e1171351feae430a871863fdca0a14816d5315a9521cf94cdffe8a117e4c04fa3112f532e0ff8a7ad50c9606a58d4cb8f480fd3bee8c8,
   by decide +kernel⟩

/-- STATUS: 52 half-delta steps, then period three: 995 steps do not give `g = 0` for all 384-bit inputs. -/
theorem halfThenThree_slow_zero_384 : SlowZero halfThenThree 384 995 :=
  ⟨0xb0d6f1b8fa982362b4f386a35460afa9903be1b78975f40c4eb05e59c6f01d07330058e08351211fc9a52de27c938133,
   0xb014adbf0ab94e082e0081a03f07bded54a7a93d8ec56f1e6ea8deb0fe0bf31c9aa544122a757eeefbbd2fe4b94bd176,
   by decide +kernel⟩

/-- STATUS: 52 half-delta steps, then period three: 1354 steps do not give `g = 0` for all 521-bit inputs. -/
theorem halfThenThree_slow_zero_521 : SlowZero halfThenThree 521 1354 :=
  ⟨0x19c30d2b1bd0c2c974e8c1ee918da770723882dca3330d05d5960078c38b42e75e2d4dbc128298e3a69f0ebdf7355638c8037baa5adad2168ea58415fe4019674e7,
   0x19652ade19a1965b4e0ce46ed7136a28916d26f5f115f32443b927993ff5919cc31fbaa313621ee29863bf1c5195adcbc82728ce82d93f2eb6e54f29ea8e83aacdc,
   by decide +kernel⟩

/-- STATUS: 52 half-delta steps, then period three: 993 steps do not give `f = ±1` for all coprime 384-bit inputs. -/
theorem halfThenThree_slow_unit_384 : SlowUnit halfThenThree 384 993 :=
  ⟨0xb8328b34aefe96344c81a56db8420a4e78b82b313400684345737fc397e25dd7aed518c5f031d912f40503302e77f301,
   0xb7b24ee1c99cfdc8adc2e7c8804439c826716e0d80ed90621f98fa48357c4ab25f139f9a00cfb27191842f7ff05c8d8a,
   by decide +kernel⟩

/-- STATUS: 52 half-delta steps, then period three: 1352 steps do not give `f = ±1` for all coprime 521-bit inputs. -/
theorem halfThenThree_slow_unit_521 : SlowUnit halfThenThree 521 1352 :=
  ⟨0x1f52710c3c9218b99c821435da3ca12f779237b6ff540691583d5cf67b24da76635d2b97221ff8dcf791b2d46c7261988442ab7a84921355fd85827ef726adc60d9,
   0x1e0252802bf3b3ab3b27b500715e8b9c607fa4b4972ffcf2e4ff0658e7cfcf6081da5165da69f5ecd76eca924825918d763ddc19f79835de1af0b15d9d525a64ae2,
   by decide +kernel⟩

/-! ## The primes and group orders of P-384 and P-521 -/

/-- Some `0 ≤ g < f` coprime to `f` has `f ≠ ±1` after `n` steps, for each `n` of the list. -/
def Misses (r : Rule) (f : Int) (l : List Nat) : Prop :=
  ∃ g : Int, 0 ≤ g ∧ g < f ∧ Int.gcd f g = 1 ∧ ∀ n ∈ l, (run r (start f g) n).f.natAbs ≠ 1

/-- STATUS: half-delta rule, `f` the prime of P-384: some input has `f ≠ ±1` after 832, 840 and 843 steps. -/
theorem halfDelta_misses_p384 : Misses halfDelta params384.p [832, 840, 843] :=
  ⟨0xe78d769420e38941eed14e0f6bd8e59adef7befd1c0d619377bb1b7dbbae143145165c42bddbbbd2022136ec3e7a483c,
   by decide +kernel⟩

/-- STATUS: half-delta rule, `f` the group order of P-384: some input has `f ≠ ±1` after 832 and 842 steps. -/
theorem halfDelta_misses_n384 : Misses halfDelta params384.n [832, 842] :=
  ⟨0xd56d322a9bfdd11306176dadaf5ce03cde0fcdbfdc7d4f84a9363e72c9cb7090982904754bcbf8dbfb52eb74f353f10c,
   by decide +kernel⟩

/-- STATUS: half-delta rule, `f` the group order of P-384: some input has `f ≠ ±1` after 832 and 840 steps. -/
theorem halfDelta_misses_n384_sixty : Misses halfDelta params384.n [832, 840] :=
  ⟨0xc22a916a99d8f633c89ee6bfca03f9d983f25ce40fe02a045cbf5d170a66988861a9488272c9539170072468f353f10c,
   by decide +kernel⟩

/-- STATUS: half-delta rule, `f` the prime of P-521: some input has `f ≠ ±1` after 1140 and 1141 steps. -/
theorem halfDelta_misses_p521 : Misses halfDelta params521.p [1140, 1141] :=
  ⟨0x1a12a33809f2eb9fc7dae36cdd64452c43b65aab24e4698c14c03ff43157577524d411935bc92d6d4c17a53fd2941ab9bce05134f00fe773afa409b7f283e7a483c,
   by decide +kernel⟩

/-- STATUS: half-delta rule, `f` the group order of P-521: some input has `f ≠ ±1` after 1140 steps. -/
theorem halfDelta_misses_n521 : Misses halfDelta params521.n [1140] :=
  ⟨0x1d070cf14657aff3e72d751fb4f452a4d9fba041f4a663293e927c3f547ec4fc53e1038d367c48d881db256b89890be7c63cf78bfc09cc2068f655990cd25dc05e4,
   by decide +kernel⟩

/-- STATUS: rule of period three, `f` the prime of P-384: some input has `f ≠ ±1` after 904 steps. -/
theorem periodThree_misses_p384 : Misses periodThree params384.p [904] :=
  ⟨0x4b009c31dd7bfdc45f1389926e4bdff23e61d3849ed749b27ec3be83f043a78c1ffe05524a8a9df45543a53ac13863c8,
   by decide +kernel⟩

/-- STATUS: rule of period three, `f` the group order of P-384: some input has `f ≠ ±1` after 906 steps. -/
theorem periodThree_misses_n384 : Misses periodThree params384.n [906] :=
  ⟨0xed6b0ccafec8f0b3221fe53eac8a54341deafee07928da85275b5c2b7b48d60a8654157dfdfe64c285aa361902c82528,
   by decide +kernel⟩

/-- STATUS: rule of period three, `f` the prime of P-521: some input has `f ≠ ±1` after 1221 steps. -/
theorem periodThree_misses_p521 : Misses periodThree params521.p [1221] :=
  ⟨0x150407de96cffbbf9ce99260a3209d8060b08b06b8b55943a5756e34de5cb53a93394a22a583b0cc5e2d9256cb9fbc289e0f4c12883f556d75df206e502c13863c8,
   by decide +kernel⟩

/-- STATUS: rule of period three, `f` the group order of P-521: some input has `f ≠ ±1` after 1224 steps. -/
theorem periodThree_misses_n521 : Misses periodThree params521.n [1224] :=
  ⟨0x1fc8d32973357b1b08d6b323a4fa93b4c7be82ec8af0353718659b04bdfe737d66adde1326c5511ff4bd135a281fe5a3b6abb35b646b974d136d49a0123124a5df8,
   by decide +kernel⟩

end NistP.Inversion
