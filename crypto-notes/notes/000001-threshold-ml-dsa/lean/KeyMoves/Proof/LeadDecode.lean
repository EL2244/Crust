import KeyMoves.Proof.Algebra
import KeyMoves.Statement.LeadRows

/-! # The decoder finds each polynomial that meets enough values -/
namespace KeyMoves
open Finset
variable {T : Sorts} {M : Type} [AddCommGroup M] [Module T.A M] {R : Rings T} {e₁ e₂ e₃ : ℝ} {f n : ℕ} {S Q : Finset ℕ} {x : ℕ → M} {c : List M}

theorem Rings.length_fit (l : List ℕ) (y : ℕ → M) : (R.fit l y).length = l.length := by
  induction l generalizing y with
  | nil => rfl
  | cons j l ih => simp [Rings.fit, ih]
theorem poly_scaled (a x : T.A) (c : List M) : poly (c.map (a • ·) ++ [0]) x = a • poly c x := by
  induction c with
  | nil => simp [poly_cons, poly_nil]
  | cons b c ih => rw [List.map_cons, List.cons_append, poly_cons, ih, poly_cons, smul_add, smul_comm]
theorem Rings.Ok.poly_fit (h : R.Ok e₁ e₂ e₃) {l : List ℕ} (nd : l.Nodup) (room : ∀ j ∈ l, j ≤ R.room) (y : ℕ → M) : ∀ i ∈ l, poly (R.fit l y) (R.pt i) = y i := by
  induction l generalizing y with
  | nil => nofun
  | cons j l ih =>
    intro i hi
    rw [Rings.fit, poly_zipWith_sub (by simp), poly_cons, poly_scaled, add_sub_assoc, ← sub_smul]
    rcases List.mem_cons.1 hi with rfl | h'
    · simp
    · rw [ih (List.nodup_cons.1 nd).2 (fun i hi => room i (.tail _ hi)) _ i h', smul_smul, mul_comm,
        h.units i (room i hi) j (room j (.head _)) (fun e => (List.nodup_cons.1 nd).1 (e ▸ h')), one_smul, add_sub_cancel]
theorem rising_sublist (h : Q ⊆ S) : (rising Q).Sublist (rising S) :=
  List.sublist_of_subperm_of_pairwise (r := (· < ·)) (List.subperm_of_subset (rising_nodup Q) fun _ a => mem_rising.2 (h (mem_rising.1 a)))
    (rising_sorted Q) (rising_sorted S)

variable [DecidableEq M]
theorem decode_some (h : decode R f n S x = some c) : c.length = f + 1 ∧ ∃ Q ⊆ S, n ≤ #Q ∧ ∀ j ∈ Q, x j = poly c (R.pt j) := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
  exact ⟨(Rings.length_fit ..).trans (List.mem_sublistsLen.1 hl).2, _, filter_subset _ _, of_decide_eq_true (List.find?_some h :), fun j hj => (mem_filter.1 hj).2⟩
theorem decode_all (h : decode R f #S S x = some c) : c.length = f + 1 ∧ ∀ j ∈ S, x j = poly c (R.pt j) :=
  let ⟨a, _, b, c, d⟩ := decode_some h; ⟨a, eq_of_subset_of_card_le b c ▸ d⟩
theorem decode_none (hR : R.Ok e₁ e₂ e₃) {F} (h : decode R f n S x = none) (deg : Deg f F) (sub : Q ⊆ S) (room : R.Points Q) (more : f < #Q) (many : n ≤ #Q)
    (fits : ∀ j ∈ Q, x j = F (R.pt j)) : False := by
  obtain ⟨Z, hZ, size⟩ := exists_subset_card_eq more
  refine List.find?_eq_none.1 h _ (List.mem_map.2 ⟨rising Z, List.mem_sublistsLen.2 ⟨rising_sublist (hZ.trans sub), (length_rising Z).trans size⟩, rfl⟩)
    (decide_eq_true (many.trans (card_le_card fun j hj => mem_filter.2 ⟨sub hj, (fits j hj).trans ?_⟩)))
  exact hR.deg_unique (room.mono hZ) size.ge deg (.poly (by rw [Rings.length_fit, length_rising, size])) (fun i hi =>
    (fits i (hZ hi)).symm.trans (hR.poly_fit (rising_nodup Z) (fun j hj => room j (hZ (mem_rising.1 hj))) x i (mem_rising.2 hi)).symm) _

end KeyMoves
