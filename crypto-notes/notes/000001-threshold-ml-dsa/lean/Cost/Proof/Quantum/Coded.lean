import Cost.Statement.QuantumUsual
import Cost.Proof.Table
import Cost.Proof.Control.Size
/-! # Codes of short answers in one finite group, and the lack of them for answers of each length -/
noncomputable section
namespace Cost.Superposed
open Classical Common Quantum
open Data (code)

/-- The path of a value, filled up with zeros. -/
def padded (n : ℕ) (v : Val) : Fin n → ZMod 2 := fun i => if v.path.getD i false then 1 else 0
theorem getD_fill {l : List Bool} {n i : ℕ} (hi : i < (l ++ List.replicate (n - l.length) false).length) :
    (l ++ List.replicate (n - l.length) false)[i] = l.getD i false := by
  rw [List.getElem_append]
  split_ifs with h
  · exact (List.getD_eq_getElem _ _ h).symm
  · rw [List.getElem_replicate, List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
theorem padded_inj {m : ℕ} {v w : Val} (hv : v.size ≤ m) (hw : w.size ≤ m) (h : padded (2 * m) v = padded (2 * m) w) : v = w := by
  have lv := v.length_path; have lw := w.length_path
  refine (path_inj (l := List.replicate (2 * m - v.path.length) false) (l' := List.replicate (2 * m - w.path.length) false) ?_).1
  refine List.ext_getElem (by simp only [List.length_append, List.length_replicate]; omega) fun i hi hi' => ?_
  have li : i < 2 * m := by simp only [List.length_append, List.length_replicate] at hi; omega
  have e : (if v.path.getD i false then 1 else 0 : ZMod 2) = if w.path.getD i false then 1 else 0 := congrFun h ⟨i, li⟩
  rw [getD_fill hi, getD_fill hi']
  revert e
  cases v.path.getD i false <;> cases w.path.getD i false <;> decide
theorem coded : Coded := fun _ R' _ _ _ _ _ hc =>
  ⟨fun | .inl x, r => padded _ (code (α := R' x) r.1) | .inr _, r => padded _ r.1, fun
    | .inl x, hx, r, r', e => Subtype.ext (hc x hx (padded_inj (le_max_of_le_left r.2) (le_max_of_le_left r'.2) e))
    | .inr _, hz, r, r', e => Subtype.ext (padded_inj (le_max_of_le_right (of_decide_eq_true hz _ r.2))
      (le_max_of_le_right (of_decide_eq_true hz _ r'.2)) e)⟩
theorem wide : Wide := fun _ V R' _ _ E ρ enc hE => by
  let v : Val := .pair (.num 0) (.num (Fintype.card V))
  refine ⟨v, fun h => ?_⟩
  let f (i : Fin (2 ^ Fintype.card V)) : Fit R' E ρ (.inr (1, v)) := ⟨.num i, by
    show _ ∈ (E.law 1 v).support
    rw [hE]; exact (PMF.mem_support_map_iff ..).2 ⟨i, PMF.mem_support_uniformOfFintype i, rfl⟩⟩
  have := Fintype.card_le_of_injective (fun i => enc _ (f i)) fun i j e => Fin.ext (Val.num.inj (congrArg Subtype.val (h e)))
  rw [Fintype.card_fin] at this
  exact absurd Nat.lt_two_pow_self (Nat.not_lt.2 this)
end Cost.Superposed
