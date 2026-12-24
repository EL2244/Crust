import MoulinMajority.Sealed.Identify.Proof.AuditForms
/-! # One false value makes a pair far -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure.Audit
open Classical Finset Common Moulin
variable {G : Setup}

theorem sum_bump (t : Task G) (h : Record G) (i : Party G) (n₀ : ℕ) (δ : Fq) (hi : i ∈ t.rounders) (long : 2 < h.log.rounds.length) :
    (bump h i n₀ δ).log.roundingSum t n₀ = h.log.roundingSum t n₀ + δ := by
  simp only [RoundLog.roundingSum, bump, List.getElem?_modify, List.getElem?_eq_getElem long, Option.map_eq_map, Option.map_some, if_true, Option.elim_some]
  rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi, Function.update_self]
  rw [sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
  simp only [ofQ, Pi.add_apply, Prod.snd_add, if_true]
  ring
theorem slip_small {σ : ℤ} {a r : ℕ} (ha : a ≤ 32) (hr : r ≤ 128) (h : ¬ 4 * (8027 * (2816 * a * r) * (Moulin.P : ℤ) ^ 2) < 500 * σ ^ 2) : |σ| ≤ 27300 * (Moulin.P : ℤ) := by
  have e : (2816 * a * r : ℤ) ≤ 2816 * 32 * 128 := by exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hr
  have p : (0 : ℤ) < Moulin.P ^ 2 := by simp only [Moulin.P]; positivity
  have p' : (0 : ℤ) ≤ 27300 * Moulin.P := by positivity
  apply abs_le_of_sq_le_sq' _ p' |> abs_le.2
  nlinarith [not_lt.1 h]
theorem oneFalseValue : OneFalseValue := fun G S key K h o T c i hG ok hi long one => by
  set t : Task G := .batch S key K
  have hb : t.Batch := ⟨ok, _, _, _, rfl⟩
  have a := Find.audits_le32 t (Row.attempts_le hb)
  have r : #t.rounders ≤ 128 := (card_le_card fun j hj => Find.mem_old_of_rounder hj).trans ((card_le_card ok.1).trans (Linking.Count.card_on hG _))
  by_contra no
  obtain ⟨n₁, n₂⟩ := not_or.1 no
  obtain ⟨u, n₁⟩ := not_forall.1 n₁
  obtain ⟨m₁, n₁⟩ := Classical.not_imp.1 n₁
  obtain ⟨u', n₂⟩ := not_forall.1 n₂
  obtain ⟨m₂, n₂⟩ := Classical.not_imp.1 n₂
  have e : ∑ j ∈ t.rounders, (T j c (u' j)).2 = ∑ j ∈ t.rounders, (T j c (u j)).2 := sum_congr rfl fun j hj => one u' u m₂ m₁ j hj
  rw [e] at n₂
  have s₁ := slip_small a r fun b => n₁ ⟨0, by omega, b⟩
  have s₂ := slip_small a r fun b => n₂ ⟨0, by omega, b⟩
  unfold slip at s₁ s₂
  dsimp only at s₁ s₂
  rw [sum_bump t h i _ _ hi long] at s₂
  generalize h.log.roundingSum t (2816 * c + 0) = R at s₁ s₂
  generalize (maskAt t o (2816 * c + 0)).2.val = y at s₁ s₂
  generalize ((if 0 < 1280 then (t.row.lift1 : Fp) else t.row.lift2) * (maskAt t o (2816 * c + 0)).1).val = X at s₁ s₂
  generalize flat (∑ j ∈ t.rounders, (T j c (u j)).2) 0 = d at s₁ s₂
  have : NeZero (Moulin.P * q) := ⟨by simp only [Moulin.P, q]; omega⟩
  have f (b : ℤ) : ((Moulin.P * q : ℕ) : ℤ) ∣ (b : ZMod (Moulin.P * q)).valMinAbs - b := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.coe_valMinAbs]
  obtain ⟨j, hj⟩ : (q : ℤ) ∣ ((R + ((2 ^ 20 : ℕ) : Fq)).val : ℤ) - (R.val + 2 ^ 20) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨j₁, e₁⟩ := f ((Moulin.P : ℤ) * (R.val + y) - q * X - d)
  obtain ⟨j₂, e₂⟩ := f ((Moulin.P : ℤ) * ((R + ((2 ^ 20 : ℕ) : Fq)).val + y) - q * X - d)
  generalize (((Moulin.P : ℤ) * (R.val + y) - q * X - d : ℤ) : ZMod (Moulin.P * q)).valMinAbs = σ₁ at *
  generalize (((Moulin.P : ℤ) * ((R + ((2 ^ 20 : ℕ) : Fq)).val + y) - q * X - d : ℤ) : ZMod (Moulin.P * q)).valMinAbs = σ₂ at *
  have key : σ₂ - σ₁ = Moulin.P * (2 ^ 20 + q * (j + j₂ - j₁)) := by push_cast at e₁ e₂; linear_combination e₂ - e₁ + (Moulin.P : ℤ) * hj
  generalize j + j₂ - j₁ = w at key
  rw [abs_le] at s₁ s₂
  simp only [Moulin.P, q] at key s₁ s₂
  push_cast at key s₁ s₂
  omega
theorem sameCode : SameCode := fun G V D dec n z => by
  rw [coordCode, auditedCode, whole_eq, StateT.run_map, Functor.map_map, Functor.map_map, Functor.map_map]
  rfl
end MoulinMajority.Sealed.Identify.Sure.Audit
