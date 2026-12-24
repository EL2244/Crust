import Common.Standard.Forms
import Mathlib.Data.Nat.Digits.Defs
/-! # The decoder of signatures in closed form -/
namespace Common.Standard
open Standards Standards.Fips204 Agree.MlDsa Classical

section
variable (ω : ℕ) (y : ℕ → ℕ)
/-- Where the places of row `i` start. -/
def first (i : ℕ) : ℕ := if i = 0 then 0 else y (ω + (i - 1))
def Rows (m : ℕ) : Prop := (∀ i < m, first ω y i ≤ y (ω + i) ∧ y (ω + i) ≤ ω) ∧
  ∀ i < m, ∀ j, first ω y i < j → j < y (ω + i) → y (j - 1) < y j
noncomputable def row (i : ℕ) : R₂ := .ofFn fun c => decide (∃ j, first ω y i ≤ j ∧ j < y (ω + i) ∧ y j = c)
end

theorem row_loop (y : ℕ → ℕ) (s a n : ℕ) (r : R₂) : ((List.range' a n).foldlM (init := r) fun r i =>
    if i > s ∧ y (i - 1) ≥ y i then none else some (r.setIfInBounds (y i) true)) =
    if ∀ j, a ≤ j → j < a + n → s < j → y (j - 1) < y j then
      some (.ofFn fun c => r[c] || decide (∃ j, a ≤ j ∧ j < a + n ∧ y j = c)) else none := by
  induction n generalizing a r with
  | zero =>
    rw [if_pos fun _ _ _ => by omega]
    exact congrArg some (Vector.ext fun c _ => by
      rw [Vector.getElem_ofFn, decide_eq_false fun ⟨_, _, _, _⟩ => by omega]; simp)
  | succ n ih =>
    rw [List.range'_succ, List.foldlM_cons]
    by_cases bad : a > s ∧ y (a - 1) ≥ y a
    · rw [if_pos bad, if_neg fun g => absurd (g a le_rfl (by omega) bad.1) (by omega)]; rfl
    · rw [if_neg bad]
      refine (ih ..).trans (if_congr ⟨fun g j u v w => ?_, fun g j u v w => g j (by omega) (by omega) w⟩
        (congrArg some (Vector.ext fun c hc => ?_)) rfl)
      · rcases u.eq_or_lt with rfl | u
        · omega
        · exact g j u (by omega) w
      · rw [Bool.eq_iff_iff]
        simp only [Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_setIfInBounds, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (h | ⟨j, u, v, w⟩)
          · split at h
            next e => exact .inr ⟨a, le_rfl, by omega, e⟩
            next => exact .inl h
          · exact .inr ⟨j, by omega, by omega, w⟩
        · rintro (h | ⟨j, u, v, w⟩)
          · left; split <;> simp [h]
          · rcases u.eq_or_lt with rfl | u
            · exact .inl (if_pos w)
            · exact .inr ⟨j, u, by omega, w⟩

theorem hintRows_eq (ω k : ℕ) (y : ℕ → ℕ) : hintRows ω k y =
    if Rows ω y k ∧ ∀ j, first ω y k ≤ j → j < ω → y j = 0 then some ((List.range k).map (row ω y)) else none := by
  have rows (m : ℕ) : ((List.range m).foldlM (init := (([] : List R₂), 0)) fun (h, s) i => do
      if y (ω + i) < s ∨ y (ω + i) > ω then none
      let r ← hintRow y s s (y (ω + i)) 0
      pure (h ++ [r], y (ω + i))) = if Rows ω y m then some ((List.range m).map (row ω y), first ω y m) else none := by
    induction m with
    | zero => rw [if_pos ⟨by simp, by simp⟩]; rfl
    | succ m ih =>
      have e : Rows ω y (m + 1) ↔ Rows ω y m ∧ (first ω y m ≤ y (ω + m) ∧ y (ω + m) ≤ ω) ∧
          ∀ j, first ω y m < j → j < y (ω + m) → y (j - 1) < y j := by
        simp only [Rows, Nat.forall_lt_succ_right]; tauto
      rw [List.range_succ, List.foldlM_append, ih]
      by_cases g : Rows ω y m
      · simp only [g, if_true, e, true_and, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil]
        by_cases c : y (ω + m) < first ω y m ∨ y (ω + m) > ω
        · rw [if_pos c, if_neg (by omega)]; rfl
        · rw [if_neg c, hintRow, row_loop, Nat.add_sub_cancel' (by omega)]
          by_cases d : ∀ j, first ω y m < j → j < y (ω + m) → y (j - 1) < y j
          · rw [if_pos fun j _ v w => d j w v, if_pos ⟨by omega, d⟩, List.map_append]
            refine congrArg some (Prod.ext (congrArg (_ ++ [·]) (Vector.ext fun c _ => ?_)) rfl)
            simp only [row, Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_zero]; rfl
          · rw [if_neg fun x => d fun j u v => x j u.le v u, if_neg fun x => d x.2]; rfl
      · simp [g, e]
  rw [hintRows, rows]
  by_cases g : Rows ω y k
  · simp only [g, if_true, true_and, Option.bind_eq_bind, Option.bind_some, List.any_eq_true, List.mem_range'_1,
      decide_eq_true_eq]
    by_cases z : ∀ j, first ω y k ≤ j → j < ω → y j = 0
    · rw [if_pos z, if_neg fun ⟨j, u, v⟩ => v (z j u.1 (by omega))]; rfl
    · rw [if_neg z, if_pos]
      push Not at z
      obtain ⟨j, u, v, w⟩ := z
      exact ⟨j, ⟨u, by omega⟩, w⟩
  · simp [g]

/-- HintBitUnpack (Algorithm 21) with its loops written as conditions. -/
noncomputable def hints (ω k : ℕ) (y : Common.Bytes) : Option (Fin (k * 256) → Bool) :=
  let b (j : ℕ) : ℕ := (y.getD j 0).val
  if Rows ω b k ∧ ∀ j, first ω b k ≤ j → j < ω → b j = 0
  then some fun c => decide (∃ j, first ω b c.divNat ≤ j ∧ j < b (ω + c.divNat) ∧ b j = c.modNat) else none

theorem hintBitUnpack_eq (P : ParameterSet) (y : 𝔹 (P.ω + P.k)) :
    (HintBitUnpack y).map flat = hints P.ω P.k (toBytes y.toList) := by
  have e := HintBitUnpack_eq y
  have b : (fun j => ((toBytes y.toList).getD j 0).val) = fun i => (y.toList.getD i 0).toNat :=
    funext fun j => by
      rw [toBytes, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases y.toList[j]? <;> rfl
  rw [← b, hintRows_eq] at e
  simp only [hints]
  split at e
  next g =>
    obtain ⟨h, e1, e2⟩ := Option.map_eq_some_iff.1 e
    rw [if_pos g, e1]
    refine congrArg some (funext fun c => ?_)
    have : h[c.divNat] = row P.ω (fun j => ((toBytes y.toList).getD j 0).val) c.divNat := by
      simpa using List.getElem_of_eq e2 (i := c.divNat) (Vector.length_toList ▸ c.divNat.isLt)
    rw [flat, this]; exact Vector.getElem_ofFn ..
  next g => rw [if_neg g, Option.map_eq_none_iff.1 e]; rfl

theorem testBit_ofDigits (Y : Common.Bytes) (k : ℕ) :
    (Nat.ofDigits 256 (Y.map Fin.val)).testBit k = (Y[k / 8]?.getD 0).val.testBit (k % 8) := by
  induction Y generalizing k with
  | nil => simp
  | cons b Y ih =>
    rw [List.map_cons, Nat.ofDigits_cons, Nat.add_comm]
    refine (Nat.testBit_two_pow_mul_add (i := 8) _ b.isLt k).trans ?_
    split
    next c => simp [show k / 8 = 0 by omega, show k % 8 = k by omega]
    next c => rw [ih]; simp [show k / 8 = (k - 8) / 8 + 1 by omega, show (k - 8) % 8 = k % 8 by omega]

theorem field_part (c s n : ℕ) (y : Common.Bytes) (i : Fin (n * 256)) :
    field c (part (ofBytes y) (s + 32 * c * i.divNat) (32 * c)) i.modNat =
      Nat.ofDigits 256 (((y.drop s).take (n * (32 * c))).map Fin.val) / 2 ^ (c * i) % 2 ^ c := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, testBit_ofDigits, field, testBit_natOfBitsLsb, List.getElem?_take]
  by_cases ht : t < c
  · have a := Nat.mul_le_mul_right c i.modNat.isLt
    have b := @piece_le (32 * c) _ i.divNat
    have e : c * i = 8 * (32 * c * i.divNat) + i.modNat * c := by
      conv_lhs => rw [← Nat.div_add_mod i 256]
      rw [Fin.coe_divNat, Fin.coe_modNat]; ring
    rw [Nat.succ_mul] at a
    rw [if_pos ht, List.getElem?_drop, getElem_bits, e, decide_eq_true ht, Bool.true_and]
    generalize i.modNat * c = u at *
    generalize 32 * c * i.divNat = v at *
    rw [part, List.getElem?_take, List.getElem?_take, if_pos (by omega), if_pos (by omega), List.getElem?_drop,
      List.getElem?_drop, ofBytes, List.getElem?_map, show s + (t + (8 * v + u)) / 8 = s + v + (u + t) / 8 by omega,
      show (t + (8 * v + u)) % 8 = (u + t) % 8 by omega]
    cases y[s + v + (u + t) / 8]? <;> rfl
  · simp [ht]

theorem toBytes_ofBytes (y : Common.Bytes) : toBytes (ofBytes y) = y := by simp [toBytes, ofBytes, Function.comp_def]

theorem sigDecode_eq (P : ParameterSet) {c : ℕ} (hc : c = 1 + bitlen (P.γ₁ - 1)) (y : Common.Bytes) : sigDecode P y =
    if y.length = P.lam / 4 + P.ℓ * (32 * c) + P.ω + P.k then
      (hints P.ω P.k (y.drop (P.lam / 4 + P.ℓ * (32 * c)))).map fun h => (y.take (P.lam / 4), fun i => (P.γ₁ : Fq) -
        (Nat.ofDigits 256 (((y.drop (P.lam / 4)).take (P.ℓ * (32 * c))).map Fin.val) / 2 ^ (c * i.val) % 2 ^ c : ℕ), h)
    else none := by
  subst hc
  rw [sigDecode, Seal.wrap_eq, ← Nat.mul_assoc]
  split
  next l =>
    generalize e : Standards.first _ (ofBytes y) _ = σ
    have e : σ.toList = ofBytes y := by rw [← e, toList_first, List.take_of_length_le (by simp [ofBytes, l])]
    obtain ⟨h1, h2, x, h3, h4⟩ := Agree.MlDsa.sigDecode_eq σ
    rw [bitlen_γ₁, e] at h2 h3
    have h5 : toBytes x.toList = y.drop (P.lam / 4 + P.ℓ * 32 * (1 + bitlen (P.γ₁ - 1))) := by
      rw [h3, toBytes, List.map_drop, Nat.mul_assoc]; exact congrArg _ (toBytes_ofBytes y)
    dsimp only
    rw [h1, h2, h4, e, ← h5, ← hintBitUnpack_eq, Option.map_map]
    refine congrArg (Option.map · _) (funext fun h => Prod.ext ?_ (Prod.ext (funext fun i => ?_) rfl))
    · exact (List.map_take ..).trans (congrArg _ (toBytes_ofBytes y))
    · simp only [flat, Fin.getElem_fin, Vector.getElem_ofFn, Function.comp, Nat.mul_assoc P.ℓ, ← field_part]
      push_cast; rfl
  next => rfl

end Common.Standard
