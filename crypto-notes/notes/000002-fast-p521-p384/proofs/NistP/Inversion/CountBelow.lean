import NistP.Inversion.CountLower

/-!
# No smaller number of steps gives `f = ±1`

Once `g = 0` it stays 0, so an input that is slow for one count is slow for all smaller ones.  For `f = ±1` this fails:
`|f|` can be 1 and grow again.  Here every smaller count gets a slow input.
-/
namespace NistP.Inversion
set_option maxRecDepth 100000

/-- `|f| ≠ 1` at `t` and after each of the next steps, `k` states in all. -/
def missesFrom (r : Rule) : Nat → Nat → State → Bool
  | _, 0, _ => true
  | m, k + 1, t => t.f.natAbs != 1 && missesFrom r (m + 1) k (step (r m) t)

/-- `|f| ≠ 1` after `m`, .., `m + k - 1` steps from `s`. -/
def misses (r : Rule) (s : State) (m k : Nat) : Bool := missesFrom r m k (run r s m)

theorem misses_sound {r : Rule} {s : State} {m k : Nat} (h : misses r s m k = true) :
    ∀ n, m ≤ n → n < m + k → (run r s n).f.natAbs ≠ 1 := by
  induction k generalizing m with
  | zero => intro n a b; omega
  | succ k ih =>
    simp only [misses, missesFrom, Bool.and_eq_true, bne_iff_ne] at h
    intro n a b
    rcases a.eq_or_lt with rfl | a
    · exact h.1
    · exact ih (m := m + 1) h.2 n a (by omega)

/-- STATUS: half-delta rule, 384 bits: no number of steps below 882 gives `f = ±1` for all coprime inputs. -/
theorem halfDelta_unit_384_below (n : Nat) (hn : n < 882) : SlowUnit halfDelta 384 n := by
  by_cases h : n < 879
  · exact ⟨0xc43b2f75adcd37bdcfda76150c8b4e5f869406fd60797f41089ab548d493ca077a97848c36622e40b0bb5fb5fa21e463,
      0xbf447e24b81983fbffb85091b8340b1a33ed7551a666d712c0fd7b7a7ff5b13cc1437870c7b7f2a3810942ef192214d6,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      misses_sound (by decide +kernel : misses halfDelta _ 0 879 = true) n (Nat.zero_le _) (by omega)⟩
  · exact ⟨0xc25b6259c6a07841003a94686619a59786563259960f829b4b333948d8e6acb3f95f5a6ca49b7cb5aba37d771ba6e5c5,
      0xc0d2b408a961fb9b15719153d5df892161730210ed8fedbdcc05d7d74e77ee5cf0aad6534ac23ce662f02cf555abbdd4,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      misses_sound (by decide +kernel : misses halfDelta _ 879 3 = true) n (by omega) (by omega)⟩

/-- STATUS: half-delta rule, 521 bits: no number of steps below 1198 gives `f = ±1` for all coprime inputs. -/
theorem halfDelta_unit_521_below (n : Nat) (hn : n < 1198) : SlowUnit halfDelta 521 n := by
  by_cases h : n < 1195
  · exact ⟨0x1d324280e54f3acb061f1b6704cc182b22ca53e13d744e26c5b7e961cd4862976025ed9dd22af7b59101417bb2f628c36251831dbcf13dd274eac377bdcbc9171e3,
      0x1d11c6fac8c14fcb6fa2dd26726aa4cadf7947241e0eb779a9db6fb58985e021a3387a92c2311de997e4956f34336120135490cad5905937ecbfaacc020adf677d6,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      misses_sound (by decide +kernel : misses halfDelta _ 0 1195 = true) n (Nat.zero_le _) (by omega)⟩
  · exact ⟨0x1ce6298c81ac036d22504a142331a2a2fd81593940b8e9a5b4bc09d326959567bed301400835ad52e22527254f8032395231d244e0c08bc26bf0ee36c0f3fbf1f0d,
      0x1c4edd4601a7d232cba29feee8c83a99db55e17a723b49662f5c153f0d19d7f5e8f955ed0038b90ca4825e1b0ebdccb87eaec813aa87e23fdbfd433de0a2d96f9f4,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      misses_sound (by decide +kernel : misses halfDelta _ 1195 3 = true) n (by omega) (by omega)⟩

/-- STATUS: rule of period three, 384 bits: no number of steps below 999 gives `f = ±1` for all coprime inputs. -/
theorem periodThree_unit_384_below (n : Nat) (hn : n < 999) : SlowUnit periodThree 384 n := by
  by_cases h : n < 500
  · exact ⟨0xc24e6bca9aac1ef3fb2ad6fdbfa830711f1d048571a7794d5dab05548b45db6694a03c6fd7254cbefcb49ef6a98aa3b1,
      0xbcbada676d7dae9447c0e0f262aba78b17cb586f10ef15b4073b8890a9a8dc64d86d1b3169553730bcc1adc31d655db8,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      misses_sound (by decide +kernel : misses periodThree _ 0 500 = true) n (Nat.zero_le _) (by omega)⟩
  · exact ⟨0xc24e6bca9aac1ef3fb2ad6fdbfa830711f1d048571a7794d5dab05548b45db6694a03c6fd7254cbefcb49ef6a98aa3b1,
      0xbcbada676d7dae9447c0e0f262aba78b17cb586f10ef15b4073b8890a9a8dc64d86d1b3169553730bcc1adc31d655db8,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      misses_sound (by decide +kernel : misses periodThree _ 500 499 = true) n (by omega) (by omega)⟩

/-- STATUS: rule of period three, 521 bits: no number of steps below 1357 gives `f = ±1` for all coprime inputs. -/
theorem periodThree_unit_521_below (n : Nat) (hn : n < 1357) : SlowUnit periodThree 521 n := by
  by_cases h : n < 500
  · exact ⟨0x1cf8ba18dd2a56ddc13517b3ed581c6b185745841f0e6ded02b5a7fc56801118a534d8434efd003c376cf4cdf5e4e9d6e44f38d48dcfe75aea353ba286d76740405,
      0x16de4a25d480a259aa456d65a213bcad292a8aae02869164f8936dcbc13e5cb4352f79efda553f108f6a5cabd79c7a216799fc314eec78ce2ebbce3a68d99b6ed18,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      misses_sound (by decide +kernel : misses periodThree _ 0 500 = true) n (Nat.zero_le _) (by omega)⟩
  · exact ⟨0x1cf8ba18dd2a56ddc13517b3ed581c6b185745841f0e6ded02b5a7fc56801118a534d8434efd003c376cf4cdf5e4e9d6e44f38d48dcfe75aea353ba286d76740405,
      0x16de4a25d480a259aa456d65a213bcad292a8aae02869164f8936dcbc13e5cb4352f79efda553f108f6a5cabd79c7a216799fc314eec78ce2ebbce3a68d99b6ed18,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      misses_sound (by decide +kernel : misses periodThree _ 500 857 = true) n (by omega) (by omega)⟩

theorem SlowZero.below {r b n m} (h : SlowZero r b n) (hm : m ≤ n) : SlowZero r b m := by
  obtain ⟨f, g, a, b, c, d, e⟩ := h
  exact ⟨f, g, a, b, c, d, fun z => e (run_of_g_zero _ _ hm z).1⟩

end NistP.Inversion
