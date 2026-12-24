import NistP.Protocol.RareNumbers
import NistP.Protocol.UndecidedSteps
import NistP.Protocol.VartimeTables
import NistP.Protocol.VartimeHalfOnly521
import NistP.Models.Vartime.SumDecides
import NistP.Models.Vartime.P384Ifma128Decides
import NistP.Models.Vartime.P521Ifma128Decides

/-!
# Honest inputs and the designs that sum lists of steps

The models of sums in plain coordinates (`makePortable`), of the signed design on P-384, of the sum of two multiples in two IFMA lanes on P-384 and of the sum of four in
two IFMA lanes on P-521. The steps are those of `recode`: sliding windows in the widths of the design, with steps of one position ordered
by their tables. The bounds rest on this order, which the check of the steps does not ask for.

The numbers of a proposal for the short pair may have up to 370 or 505 bits if their product has at most 420 or 560, so a
reduction that stalls half way is covered if its result is right. The reduction of `NistP.Vartime.Lattice` gives such
proposals, in lowest terms, for every challenge (`NistP.Vartime.Lattice.Share`). The bound for verification with a guess of an even `y` is about the chance that an x-coordinate
is `n` or more. Shorter digests have larger bounds (`p384Adx_rare_short`).
-/
set_option exponentiation.threshold 600

namespace NistP.Vartime
open Curve Models Models.Vartime

theorem tableSummer_decides {C : Curve} {make : C.F → C.F → C.F → List C.F} {w ng nh : ℕ} {g h : ℕ → C.F × C.F}
    (hm : MakesTables make) (hc : Constants w ng nh g h) (signed two : Bool) (most top : ℕ)
    (recode : List ℤ → List PosStep) (side) : (tableSummer hm hc signed two most top recode).Decides false side := by
  intro ks steps P₀ P₁ h₀ h₁ hne ha _ hx _
  have := coreSum_decides hm (isAff_coords h₀) (fun _ => isAff_coords h₁) hc ha.2.2 hne hx
  cases signed
  exacts [this.1, this.2]

theorem room_fitted {C : Curve} {l s : ℕ} (h : l ≤ s) :
    Fitted (C := C) plainSetup (·.Short l s) (roomDom l (s + 1)) := by
  intro x e hx ⟨hf, hs⟩
  obtain ⟨k₀, k₁, τ, hτ, ⟨a, b⟩, r⟩ := plain_fitted l x e hx hf
  refine ⟨k₀, k₁, τ, ⟨hτ, ?_⟩, ⟨a, b⟩, r⟩
  obtain ⟨-, -, -, rfl⟩ := hτ
  have hv := hx.1
  have e0 : k₀.natAbs = x.u := by simp only [Hint.sign] at a; split at a <;> omega
  have e1 : k₁.natAbs.size ≤ x.v.size := Nat.size_le_size (by simp only at b; omega)
  rw [Room, e0]
  rcases Nat.eq_zero_or_pos x.u with h0 | h0
  · have := Nat.size_le.2 hf.2.1
    rw [h0, Nat.size_zero]; omega
  have h1 := Nat.lt_size.1 (Nat.sub_one_lt (Nat.size_pos.2 h0).ne')
  have h2 := Nat.lt_size.1 (Nat.sub_one_lt (Nat.size_pos.2 hv).ne')
  have h3 := (Nat.mul_le_mul h1 h2).trans_lt hs
  rw [← pow_add, Nat.pow_lt_pow_iff_right one_lt_two] at h3
  omega

theorem odd_in_roomDom {l s a b : ℕ} (ha : a ≤ l) (hb : b ≤ l) (hs : a + b + 2 ≤ s) (k₀ k₁ : ℤ) (h₀ : k₀ % 2 = 1)
    (h₁ : k₁ % 2 = 1) (b₀ : |k₀| ≤ 2 ^ a) (b₁ : |k₁| ≤ 2 ^ b) : ∃ τ, roomDom l s k₀ k₁ τ := by
  have up {k : ℤ} {a : ℕ} (hk : |k| ≤ 2 ^ a) : k.natAbs.size ≤ a + 1 := by
    have : k.natAbs ≤ 2 ^ a := by rw [Int.abs_eq_natAbs] at hk; exact_mod_cast hk
    exact Nat.size_le.2 (this.trans_lt (Nat.pow_lt_pow_right one_lt_two a.lt_succ_self))
  obtain ⟨τ, h⟩ := odd_in_plainDom ha hb k₀ k₁ h₀ h₁ b₀ b₁
  exact ⟨τ, h, by have := up b₀; have := up b₁; unfold Room; omega⟩

/-- The discrete logarithm of a point that leaves `a G + b P` inconclusive is among `N` scalars that are computed from the steps. -/
def YieldsKey {C : Curve} {h : ℕ} (sm : Summer C h) (N : ℕ) : Prop := ∀ a b : C.S, b ≠ 0 →
  let keys := candidates C (sm.recode [shorter b, 0, shorter a, 0])
  keys.length ≤ N ∧ ∀ P, P ≠ 0 → (sm.sum2 a b P).2.2 = 0 → ∃ d ∈ keys, P = d • C.G

theorem two384 {sm : Summer P384 192} {w₀ : ℕ} (hw : w₀ = 6 ∨ w₀ = 7)
    (hd : sm.Decides false fun l => (l.map (·.table / 2)).sum ≤ 120) (hz : sm.sizes = [2 ^ (w₀ - 1) / 2, 0, 256, 0])
    (hr : sm.recode = recode [w₀, 1, 10, 1]) (ht : sm.top = 384) (hm : sm.most = 120) :
    YieldsKey sm 240 ∧ ∀ l ≥ 48, RareTwo sm.sum2 l (1 / 2 ^ 370) := by
  rcases hw with rfl | rfl <;>
    have H := hd.two_key (w₂ := 10) hz hr (by decide) ht.ge (by rw [hm]; decide) (by decide) (by decide +kernel) <;>
    rw [hm] at H <;>
    exact ⟨H.2, fun l hl => H.1.rareTwo sm.isSum.1 383 (by decide +kernel) (digest384 hl)⟩

theorem two521 {sm : Summer P521 260} {cap w₀ : ℕ} (hw : w₀ = 6 ∨ w₀ = 7)
    (hd : sm.Decides false fun l => (l.map (·.table / 2)).sum ≤ cap) (hc : 70 ≤ cap)
    (hz : sm.sizes = [2 ^ (w₀ - 1) / 2, 0, 128, 0]) (hr : sm.recode = recode [w₀, 1, 9, 1]) (ht : sm.top = 521)
    (hm : sm.most = 176) : YieldsKey sm 352 ∧ ∀ l ≥ 64, RareTwo sm.sum2 l (1 / 2 ^ 500) := by
  rcases hw with rfl | rfl <;>
    have H := hd.two_key (w₂ := 9) hz hr (by decide) ht.ge (by rw [hm]; decide) (le_trans (by decide) hc)
      (by decide +kernel) <;>
    rw [hm] at H <;>
    exact ⟨H.2, fun l hl => H.1.rareTwo sm.isSum.1 512 (by decide +kernel) (digest521 hl)⟩

theorem four384 {sm : Summer P384 192} {paired : Bool} {w₂ : ℕ} (hw : w₂ = 9 ∨ w₂ = 10)
    (hd : sm.Decides paired fun l => (l.map (·.table / 2)).sum ≤ 120) (hz : sm.sizes = [16, 16, 2 ^ (w₂ - 1) / 2, 128])
    (hr : sm.recode = recode [6, 6, w₂, 9]) (ht : sm.top = 384) (hm : sm.most = 120) :
    (∀ l ≥ 48, RareFour sm.sum4 plainSetup (·.Short 370 420) 16 l (1 / 2 ^ 330) (1 / 2 ^ 190) (1 / 2 ^ 160)) ∧
      ∀ l ≥ 32, RareFour sm.sum4 plainSetup (·.Short 370 420) 16 l (1 / 2 ^ 200) (1 / 2 ^ 190) (1 / 2 ^ 160) := by
  rcases hw with rfl | rfl <;>
    have H := fun d k hn l => NearRel'.rareFour_of (C := P384) (k := k) (k' := 190) (k'' := 160) (l := l)
      (hd.four (w₀ := 6) (w₃ := 9) (l := 370) (s := 421) hz hr (by decide) ht (by decide) (by decide)
      (by rw [hm]; decide) (by decide)) one_ne_zero sm.isSum.2 (room_fitted (by decide))
      (fun _ _ _ h => plainDom_ok _ _ _ h.1) (odd_in_roomDom (by decide) (by decide) (by decide))
      (Finset.card_singleton _).le 16 91 2 d hn <;>
    exact ⟨fun l hl => H 383 330 (by decide +kernel) l (digest384 hl),
      fun l hl => H 256 200 (by decide +kernel) l (le_min (by omega) (by decide))⟩

theorem four521 {sm : Summer P521 260} {paired : Bool} {cap w₀ w₃ : ℕ} (hw : (w₀ = 5 ∨ w₀ = 6) ∧ (w₃ = 8 ∨ w₃ = 9))
    (hd : sm.Decides paired fun l => (l.map (·.table / 2)).sum ≤ cap) (hc : 70 ≤ cap)
    (hz : sm.sizes = [2 ^ (w₀ - 1) / 2, 2 ^ (w₀ - 1) / 2, 128, 2 ^ (w₃ - 1) / 2])
    (hr : sm.recode = recode [w₀, w₀, 9, w₃]) (ht : sm.top = 521) (hm : sm.most = 176) :
    ∀ l ≥ 64, RareFour sm.sum4 plainSetup (·.Short 505 560) 16 l (1 / 2 ^ 460) (1 / 2 ^ 257) (1 / 2 ^ 229) := by
  intro l hl
  obtain ⟨rfl | rfl, rfl | rfl⟩ := hw <;>
    exact NearRel'.rareFour_of (C := P521) (hd.four (w₂ := 9) (l := 505) (s := 561) hz hr (by decide) ht (by decide)
      (by decide) (by rw [hm]; decide) (le_trans (by decide) hc)) one_ne_zero sm.isSum.2 (room_fitted (by decide))
      (fun _ _ _ h => plainDom_ok _ _ _ h.1) (odd_in_roomDom (by decide) (by decide) (by decide))
      (Finset.card_singleton _).le 16 126 2 512 (by decide +kernel) (digest521 hl)

/-- STATUS: P-384, the formulas of `makePortable`, with right constant tables and the steps of `recode`. A point that leaves
`a G + b P`, `b ≠ 0`, inconclusive has its logarithm among 240 scalars that are computed from `a` and `b`. For independent uniform
scalars, points, keys, nonces and digests of at least 48 bytes the models need the complete sum with probability at most:
`2^-370` for `mul2` and `ecdsaVerify`; `2^-330` with a prepared point, and for `schnorrCheck` with a challenge fixed
beforehand whose proposal is right, has numbers below `2^370` with a product below `2^420`, and is in lowest terms with a number from
`2^16` on (`2^-160` if its numbers are only not both even). The chance is at most `2^-190` that the proposal is such and
verification with a guess of an even `y`, for a signer who makes the y-coordinate even, still needs it.

Remark: `p384Portable_found` gives the bound for `schnorrCheck` with proposals as `Hint.Found` says. -/
theorem p384Portable_rare {g h g₄ h₄} (hc₂ : Constants (C := P384) 192 256 0 g h) (hc : Constants (C := P384) 192 128 128 g₄ h₄) :
    let hm := makePortable_ok (C := P384) (mul_inv_cancel₀ P384.two_ne_zero_F)
    let two := tableSummer hm hc₂ false false 120 384 (recode [6, 1, 10, 1])
    let four := tableSummer hm hc false true 120 384 (recode [6, 6, 9, 9])
    (YieldsKey two 240 ∧ ∀ l ≥ 48, RareTwo two.sum2 l (1 / 2 ^ 370)) ∧
      ∀ l ≥ 48, RareFour four.sum4 plainSetup (·.Short 370 420) 16 l (1 / 2 ^ 330) (1 / 2 ^ 190) (1 / 2 ^ 160) :=
  ⟨two384 (.inl rfl) (tableSummer_decides _ _ _ _ _ _ _ _) rfl rfl rfl rfl,
    (four384 (.inl rfl) (tableSummer_decides _ _ _ _ _ _ _ _) rfl rfl rfl rfl).1⟩

/-- STATUS: P-384, the signed design, with the stored tables and the steps of `recode`: the statements and numbers of
`p384Portable_rare`. -/
theorem p384Adx_rare :
    let hc := P384Adx.constants
    let hc₂ : Constants 192 256 0 (P384Adx.pair 0) (P384Adx.pair 1) := ⟨hc.g, nofun⟩
    let two := tableSummer makeSteps_ok hc₂ true false 120 384 (recode [6, 1, 10, 1])
    let four := tableSummer makeSteps_ok hc true true 120 384 (recode [6, 6, 10, 9])
    (YieldsKey two 240 ∧ ∀ l ≥ 48, RareTwo two.sum2 l (1 / 2 ^ 370)) ∧
      ∀ l ≥ 48, RareFour four.sum4 plainSetup (·.Short 370 420) 16 l (1 / 2 ^ 330) (1 / 2 ^ 190) (1 / 2 ^ 160) :=
  ⟨two384 (.inl rfl) (tableSummer_decides _ _ _ _ _ _ _ _) rfl rfl rfl rfl,
    (four384 (.inr rfl) (tableSummer_decides _ _ _ _ _ _ _ _) rfl rfl rfl rfl).1⟩

/-- STATUS: P-384, the signed design, for digests of at least 32 bytes: the bounds on probabilities of `p384Portable_rare` hold with `2^-243` in place of
`2^-370` and `2^-200` in place of `2^-330`. -/
theorem p384Adx_rare_short :
    let hc := P384Adx.constants
    let hc₂ : Constants 192 256 0 (P384Adx.pair 0) (P384Adx.pair 1) := ⟨hc.g, nofun⟩
    let two := tableSummer makeSteps_ok hc₂ true false 120 384 (recode [6, 1, 10, 1])
    let four := tableSummer makeSteps_ok hc true true 120 384 (recode [6, 6, 10, 9])
    ∀ l ≥ 32, RareTwo two.sum2 l (1 / 2 ^ 243) ∧
      RareFour four.sum4 plainSetup (·.Short 370 420) 16 l (1 / 2 ^ 200) (1 / 2 ^ 190) (1 / 2 ^ 160) := fun l hl =>
  ⟨((tableSummer_decides _ _ _ _ _ _ _ _).two (cap := 120) (w₀ := 6) (w₂ := 10) rfl rfl (by decide) le_rfl (by decide)
      (by decide) (by decide +kernel)).rareTwo (Summer.isSum _).1 256 (by decide +kernel) (le_min (by omega) (by decide)),
    (four384 (.inr rfl) (tableSummer_decides _ _ _ _ _ _ _ _) rfl rfl rfl rfl).2 l hl⟩

/-- STATUS: P-384, two IFMA lanes, with the stored tables and the steps of `recode`: the statements and numbers of
`p384Portable_rare` on `a G + b P`, `mul2` and `ecdsaVerify`. -/
theorem p384Ifma128_rareTwo : let two := p384Ifma128Steps (recode [7, 1, 10, 1])
    YieldsKey two 240 ∧ ∀ l ≥ 48, RareTwo two.sum2 l (1 / 2 ^ 370) := by
  refine two384 (.inr rfl) ?_ rfl rfl rfl rfl
  intro ks steps P₀ P₁ h₀ _ hne ha _ hx _
  have h4 : (4 : P384.F) ≠ 0 := by exact_mod_cast P384.natCast_ne_zero (m := 4) (by omega) (by norm_num)
  exact P384Ifma128.coreSum_decides (two := false) (mul_inv_cancel₀ P384.three_ne') (mul_inv_cancel₀ h4)
    (isAff_coords h₀) (fun h => absurd h Bool.false_ne_true) P384Ifma128.constants (checkSteps.withH ha.2.2) hne ha.1 hx

/-- STATUS: P-521, the formulas of `makePortable`, with right constant tables and the steps of `recode`. A point that leaves
`a G + b P`, `b ≠ 0`, inconclusive has its logarithm among 352 scalars that are computed from `a` and `b`. For independent uniform
scalars, points, keys, nonces and digests of at least 64 bytes the models need the complete sum with probability at most:
`2^-500` for `mul2` and `ecdsaVerify`; `2^-460` with a prepared point, and for `schnorrCheck` with a challenge fixed
beforehand whose proposal is right, has numbers below `2^505` with a product below `2^560`, and is in lowest terms with a number from
`2^16` on (`2^-229` if its numbers are only not both even). The chance is at most `2^-257` that the proposal is such and
verification with a guess of an even `y`, for a signer who makes the y-coordinate even, still needs it.

Remark: `p521Portable_found` gives the bound for `schnorrCheck` with proposals as `Hint.Found` says. -/
theorem p521Portable_rare {g h g₄ h₄} (hc₂ : Constants (C := P521) 260 128 0 g h) (hc : Constants (C := P521) 260 128 128 g₄ h₄) :
    let hm := makePortable_ok (C := P521) (mul_inv_cancel₀ P521.two_ne_zero_F)
    let two := tableSummer hm hc₂ false false 176 521 (recode [6, 1, 9, 1])
    let four := tableSummer hm hc false true 176 521 (recode [6, 6, 9, 9])
    (YieldsKey two 352 ∧ ∀ l ≥ 64, RareTwo two.sum2 l (1 / 2 ^ 500)) ∧
      ∀ l ≥ 64, RareFour four.sum4 plainSetup (·.Short 505 560) 16 l (1 / 2 ^ 460) (1 / 2 ^ 257) (1 / 2 ^ 229) :=
  ⟨two521 (cap := 176) (.inl rfl) (tableSummer_decides _ _ _ _ _ _ _ _) (by decide) rfl rfl rfl rfl,
    four521 (cap := 176) ⟨.inr rfl, .inr rfl⟩ (tableSummer_decides _ _ _ _ _ _ _ _) (by decide) rfl rfl rfl rfl⟩

/-- STATUS: P-521, two IFMA lanes, with the stored tables and the steps of `recode`: the statements and numbers of
`p521Portable_rare` on prepared points, `schnorrCheck` and verification with a guess of an even `y`, for the model, which has the method's values where
its guesses of carries are right.

Remark: wrong guesses are not bounded here. -/
theorem p521Ifma128_rare : ∀ l ≥ 64, RareFour (p521Ifma128Steps (recode [6, 6, 9, 8])).sum4 plainSetup (·.Short 505 560) 16 l
    (1 / 2 ^ 460) (1 / 2 ^ 257) (1 / 2 ^ 229) := by
  refine four521 (cap := 176) (paired := false) ⟨.inr rfl, .inl rfl⟩ ?_ (by decide) rfl rfl rfl rfl
  intro ks steps P₀ P₁ h₀ h₁ hne ha _ hx _
  exact P521Ifma128.coreSum_decides (two := true)
    (mul_inv_cancel₀ (by exact_mod_cast P521.natCast_ne_zero (m := 18) (by omega) (by norm_num)))
    (fun _ => inv_mul_cancel₀) (isAff_coords h₀) (fun _ => isAff_coords h₁) P521Ifma128.constants ha.2.2 hne ha.1 hx

/-- Proposals that fit half the length of `n`, as those of Euclid's algorithm do, are short. -/
example (x : Hint) : (x.Fits 192 → x.Short 370 420) ∧ (x.Fits 261 → x.Short 505 560) :=
  ⟨fun h => ⟨⟨h.1.trans (by decide +kernel), h.2.1.trans (by decide +kernel), h.2.2⟩,
      (Nat.mul_lt_mul'' h.1 h.2.1).trans (by decide +kernel)⟩,
    fun h => ⟨⟨h.1.trans (by decide +kernel), h.2.1.trans (by decide +kernel), h.2.2⟩,
      (Nat.mul_lt_mul'' h.1 h.2.1).trans (by decide +kernel)⟩⟩

end NistP.Vartime
