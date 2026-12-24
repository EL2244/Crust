import ExactSeeds.Proof.LinesFill
/-! # The distributions of nonces and digits from open tops -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset ExactSeeds.Lines
open Common hiding shown
open scoped BigOperators ENNReal

theorem window_whole (k : ℕ) (h1 : 8191 ≤ k) (h2 : k ≤ 2 ^ 20) : Whole (window k) (· ≠ 0)
    (fun s => (⟨(s.val + k) % 2 ^ 20, Nat.mod_lt _ (by norm_num)⟩ : Fin (1048575 + 1)))
    fun h c => ((2 ^ 20 * h + c.val - k : ℕ) : Fq) := by
  have hq : q = 8380417 := rfl
  refine ⟨fun s hs => ?_, fun s c hs => ?_, fun s c hs => ?_⟩
  · have := ZMod.val_lt s
    have e : 2 ^ 20 * window k s + (s.val + k) % 2 ^ 20 - k = s.val := by unfold window at hs ⊢; omega
    simp only [e, ZMod.natCast_val, ZMod.cast_id', id]
  · have := c.2
    have b : window k s < 8 := Nat.mod_lt _ (by norm_num)
    generalize window k s = h at hs b
    unfold window
    rw [ZMod.val_cast_of_lt (by omega)]; omega
  · have := c.2
    have b : window k s < 8 := Nat.mod_lt _ (by norm_num)
    generalize window k s = h at hs b
    refine Fin.ext ?_
    show (((2 ^ 20 * h + c.val - k : ℕ) : Fq).val + k) % 2 ^ 20 = c.val
    rw [ZMod.val_cast_of_lt (by omega)]; omega

theorem nonceLaw : NonceLaw := fun k h1 h2 => by
  have hq : q = 8380417 := rfl
  have W := window_whole k h1 h2
  have hval : ∀ s, window k s ≠ 0 → nonceOf k s = (fun v : Fin (1048575 + 1) => (-524287 : ℤ) + v.val)
      ⟨(s.val + k) % 2 ^ 20, Nat.mod_lt _ (by norm_num)⟩ := fun s _ => by
    simp only [nonceOf]; ring
  refine ⟨?_, fun h ha hb => ?_, fun n N => ?_⟩
  · have e : ∀ s : Fq, window k s ≠ 0 ↔ 2 ^ 20 ≤ s.val + k ∧ s.val + k < 2 ^ 23 := fun s => by
      have := ZMod.val_lt s
      unfold window; omega
    simp only [e]
    rw [unif_event, card_shift q k (2 ^ 20) (2 ^ 23) h2 (by omega), ZMod.card]
    norm_num
  · refine W.given _ _ hval h (by omega) ((2 ^ 20 * h - k : ℕ) : Fq) ?_
    unfold window
    rw [ZMod.val_cast_of_lt (by omega)]; omega
  · rw [W.fill (fun v : Fin (1048575 + 1) => (-524287 : ℤ) + v.val) _ hval n (N * 256)]
    refine ext_mean fun g => ?_
    simp only [boxInt, mean_map, mean_map', mean_bind, mean_bind', mean_pure']
    refine congrArg _ (funext fun a => congrArg _ (funext fun y => ?_))
    congr

theorem shown_whole (b : ℕ) (hb : b ≤ 6) : Whole (fun s : Fp => shown b (s.val + 3)) (· ≠ none)
    (fun s => (⟨(s.val + 3) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ b)))
    fun h c => ((2 ^ b * h.getD 0 + c.val - 3 : ℕ) : Fp) := by
  have key : ∀ s : Fp, shown b (s.val + 3) ≠ none → shown b (s.val + 3) = some ((s.val + 3) / 2 ^ b) ∧ 64 ≤ s.val + 3 :=
    fun s hs => by
      unfold shown at hs ⊢
      split_ifs at hs ⊢ with h
      · exact absurd rfl hs
      · exact ⟨rfl, by omega⟩
  have val : ∀ (s : Fp) (c : Fin (2 ^ b)), 64 ≤ s.val + 3 →
      ((2 ^ b * ((s.val + 3) / 2 ^ b) + c.val - 3 : ℕ) : Fp).val + 3 = 2 ^ b * ((s.val + 3) / 2 ^ b) + c.val ∧
        64 ≤ 2 ^ b * ((s.val + 3) / 2 ^ b) := fun s c h => by
    have := ZMod.val_lt s
    have := c.2
    generalize c.val = c at *
    interval_cases b <;> (rw [ZMod.val_cast_of_lt (by omega)]; omega)
  have pos : 0 < 2 ^ b := by positivity
  refine ⟨fun s hs => ?_, fun s c hs => ?_, fun s c hs => ?_⟩
  · simp only [(key s hs).1, Option.getD_some, Nat.div_add_mod, Nat.add_sub_cancel, ZMod.natCast_val, ZMod.cast_id', id]
  · obtain ⟨e, h⟩ := key s hs
    simp only [e, Option.getD_some, (val s c h).1]
    have := (val s c h).2
    unfold shown
    rw [if_neg (by omega), Nat.mul_add_div pos, Nat.div_eq_of_lt c.2, add_zero]
  · obtain ⟨e, h⟩ := key s hs
    refine Fin.ext ?_
    simp only [e, Option.getD_some, (val s c h).1]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]

theorem digitLaw : DigitLaw := fun b hb => by
  have W := shown_whole b hb
  refine ⟨?_, fun h ha hc => ?_, fun n N => ?_⟩
  · have e : ∀ s : Fp, shown b (s.val + 3) ≠ none ↔ 64 ≤ s.val + 3 ∧ s.val + 3 < 1024 := fun s => by
      have := ZMod.val_lt s
      unfold shown
      split_ifs <;> simp <;> omega
    simp only [e]
    rw [unif_event, card_shift 1021 3 64 1024 (by omega) (by omega), ZMod.card]
    norm_num
  · refine W.given Fin.val _ (fun _ _ => rfl) (some h) (by simp) ((2 ^ b * h - 3 : ℕ) : Fp) ?_
    have e : ((2 ^ b * h - 3 : ℕ) : Fp).val + 3 = 2 ^ b * h ∧ 64 ≤ 2 ^ b * h := by
      interval_cases b <;> (rw [ZMod.val_cast_of_lt (by omega)]; omega)
    have := e.2
    unfold shown
    rw [e.1, if_neg (by omega), Nat.mul_div_cancel_left _ (by positivity)]
  · rw [W.fill Fin.val _ (fun _ _ => rfl) n N]
    refine ext_mean fun g => ?_
    simp only [mean_map, mean_bind, mean_bind', mean_pure']
    refine congrArg _ (funext fun a => congrArg _ (funext fun y => ?_))
    congr
end ExactSeeds.Proof
