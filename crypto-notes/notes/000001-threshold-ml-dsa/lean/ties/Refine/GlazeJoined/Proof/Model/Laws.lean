import Refine.GlazeJoined.Proof.Model.Form
/-! # The laws of the text are those of the model -/
noncomputable section
namespace Refine.GlazeJoined.Model
open Classical Finset
open _root_.Glaze.Game.Joined (Kind Form spot Line Spoken KeyClaim keyForm kappaForm bitWeight valueAt)
open Glaze (F)
open Glaze.Argument (eval)

theorem rel_range {α β : Type} {R : α → β → Prop} (n : ℕ) (f : ℕ → α) (g : Fin n → β) (h : ∀ i : Fin n, R (f i) (g i)) :
    List.Forall₂ R ((List.range n).map f) ((List.finRange n).map g) := by
  rw [List.forall₂_iff_get]
  exact ⟨by simp, fun i h1 h2 => by simpa using h ⟨i, by simpa using h2⟩⟩
theorem rel_ofFn {α β : Type} {R : α → β → Prop} (n : ℕ) (f : Fin n → α) (g : Fin n → β) (h : ∀ i, R (f i) (g i)) :
    List.Forall₂ R (List.ofFn f) ((List.finRange n).map g) := by
  rw [List.forall₂_iff_get]
  exact ⟨by simp, fun i h1 h2 => by simpa using h ⟨i, by simpa using h2⟩⟩
theorem smul_int {κ} (a : ℤ) (x : Form κ) : (a : F) • x = a * x := by rw [MvPolynomial.smul_eq_C_mul, map_intCast]
theorem smul_nat {κ} (a : ℕ) (x : Form κ) : (a : F) • x = a * x := by rw [MvPolynomial.smul_eq_C_mul, map_natCast]
theorem form_ranged {κ pairs} (bit : ℕ → Law) (β : ℕ → Form κ) (first n : ℕ) (R : ℕ) (R' : ℤ) (hR : R' = R)
    (h : ∀ i < n, formL κ pairs (bit (first + i)) = β (first + i)) :
    formL κ pairs (ranged bit first n R) = Glaze.Game.Joined.ranged β first n R' := by
  rw [ranged, map_sum, Glaze.Game.Joined.ranged]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul, h i (mem_range.1 hi), smul_nat, bitWeight, hR, weight]
  congr 1
theorem zeta_eq (j : ℕ) : zeta j = Glaze.Game.Joined.zeta j := rfl
theorem eval_c (p : Fips204.R) (c' : Fin 256 → ℤ) (h : ∀ k : Fin 256, p[k.val] = c' k) (x : F) :
    eval (residues p.toList) x = valueAt (fun k => (c' k : F)) x := by
  rw [eval, valueAt, residues, List.length_map, Vector.length_toList, sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_comm, ← h k]; simp [List.getD_eq_getElem?_getD]

theorem ofFn_get {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → α) (i : Fin n) : (List.ofFn f)[i.val]! = f i := by
  rw [getElem!_pos _ _ (by simp), List.getElem_ofFn]
theorem ofFn_getD {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) : (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem key_laws (s : KeyClaim) : (keyLaws (List.ofFn fun j => List.ofFn (s.Υ j)) s.t).map (form .key keyPairs) =
    ((List.finRange 1286).map Sum.inl ++ (List.finRange 4).map Sum.inr).map (keyForm s) := by
  have nd : keyPairs.Nodup := (List.nodup_range).map fun a b e => (Prod.mk.inj e).1
  have kap (t : Fin 128) : formL .key keyPairs (ranged entry (reach t).1 (reach t).2.1 (2 * (reach t).2.2) - const (reach t).2.2) = kappaForm t := by
    have := t.isLt
    rw [map_sub, form_const, kappaForm, form_ranged entry (at' .key) _ _ _ (2 * (Glaze.Game.Joined.reach t).1)]
    · by_cases h : t = 0
      · subst h; simp [reach, Glaze.Game.Joined.reach, map_ofNat]
      · have : t.val ≠ 0 := fun e => h (Fin.ext e)
        simp [reach, Glaze.Game.Joined.reach, h, this, map_ofNat]
    · by_cases h : t = 0
      · subst h; simp [reach, Glaze.Game.Joined.reach]
      · have : t.val ≠ 0 := fun e => h (Fin.ext e)
        simp [reach, Glaze.Game.Joined.reach, h, this]
    · intro i hi
      refine form_entry _ _ (show _ < 1292 from ?_)
      unfold reach at *; split_ifs at * <;> simp only at * <;> omega
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff, keyLaws]
  refine List.rel_append ?_ (rel_ofFn 4 _ _ fun j => ?_)
  · rw [List.range'_eq_map_range, List.map_map]
    refine rel_range 1286 _ _ fun i => ?_
    have := i.isLt
    rw [← formL_apply, Function.comp, map_sub, form_entry _ _ (show _ < 1292 by omega), form_times _ _ nd rfl (by simp [keyPairs]; omega), keyForm, sq]
  · have := j.isLt
    rw [← formL_apply, keyForm, map_sub, map_add, form_const, form_entry _ _ (show _ < 1292 by omega), map_sum, sum_range]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl (sum_congr rfl fun i _ => ?_)) rfl
    rw [map_smul, map_add, map_sum, Fin.sum_univ_succ, smul_add, smul_sum, sum_Ico_eq_sum_range, sum_range]
    have u : ((List.ofFn fun j => List.ofFn (s.Υ j))[j.val]!).getD i 0 = s.Υ j i := by rw [ofFn_get, ofFn_getD]
    rw [u, ← kap 0]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp
    · refine sum_congr rfl fun t _ => ?_
      rw [map_smul, smul_smul, if_neg (Fin.succ_ne_zero t), ← kap t.succ, Fin.val_succ, add_comm 1]; rfl

end Refine.GlazeJoined.Model
