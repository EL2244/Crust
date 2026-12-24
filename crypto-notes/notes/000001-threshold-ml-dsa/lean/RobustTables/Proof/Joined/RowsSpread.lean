import RobustTables.Proof.Joined.RowsPlan
import RobustTables.Proof.Both.RowsMaps

/-! # The joined account of a run: the value of a row over the places of the key -/
noncomputable section
namespace RobustTables.Knots
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (Quad Claim Checks)
open Groups (Row Grouped)
open Rowing (sum_range')
namespace Values

section General
variable {η K : Type} [CommRing K]
/-- The value of a row whose shared factors are numbered by a range. -/
theorem eval_range (q : Row η K) (n : ℕ) (φ : ℕ → η → K) (v : η) :
    (q.spread ((List.range n).map φ)).eval v = ∑ g ∈ range n, q.other g v * φ g v + q.toQuad.eval v := by
  have e : ((List.range n).map φ).mapIdx (fun g ψ => (q.other g, ψ)) = (List.range n).map fun g => (q.other g, φ g) :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  simp only [Row.spread, Quad.eval, e, List.map_append, List.sum_append, List.map_map, comp_def, sum_range', add_assoc]
/-- A sum over the numbers of places is a sum over blocks of places. -/
theorem sum_blocks {M : Type} [AddCommMonoid M] (n B : ℕ) (hB : 0 < B) (F : ℕ → ℕ → M) :
    ∑ g ∈ range (n * B), F (g / B) (g % B) = ∑ i ∈ range n, ∑ k ∈ range B, F i k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    rw [add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hk, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
theorem sum_getD {α M : Type} [AddCommMonoid M] (l : List α) (d : α) (F : α → M) : ∑ i ∈ range l.length, F (l.getD i d) = (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, add_comm]; simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
theorem sum_list_comm {α β : Type} (l : List α) (s : Finset β) (F : α → β → K) : ∑ g ∈ s, (l.map fun y => F y g).sum = (l.map fun y => ∑ g ∈ s, F y g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
end General

variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] (b : Name) (j : p.Party) (u : J.R.Sight)
omit [Fintype X.R.Slot] in
/-- A sum over the numbers of the shared factors is a sum over slots and places. -/
theorem sum_places {M : Type} [AddCommMonoid M] (F : X.R.Slot → ℕ → M) :
    ∑ g ∈ range (#(J.R.zone b) * 2816), F (placeOf J b g).1 (placeOf J b g).2 = ∑ s ∈ J.R.zone b, ∑ k ∈ range 2816, F s k := by
  simp only [placeOf]
  rw [sum_blocks _ _ (by norm_num) fun i k => F ((J.R.zone b).toList.getD i default) k, ← length_toList,
    sum_getD _ _ fun s => ∑ k ∈ range 2816, F s k, sum_map_toList]
omit [Fintype X.R.Slot] in
/-- The value of a row on a hand. -/
theorem eval_keys (q : Row J.Held J.Y.Λ) (F : X.R.Slot → ℕ → J.Y.Λ) (v : J.Held) (h : ∀ g < #(J.R.zone b) * 2816, q.other g v = F (placeOf J b g).1 (placeOf J b g).2) :
    (q.spread (keyPlaces J b)).eval v = ∑ s ∈ J.R.zone b, ∑ k ∈ range 2816, F s k * (startOn b u v).Y s k + q.toQuad.eval v := by
  rw [keyPlaces, eval_range, ← sum_places b fun s k => F s k * (startOn b u v).Y s k]
  refine congrArg (· + _) (sum_congr rfl fun g hg => ?_)
  simp only [h g (mem_range.1 hg), startOn, entryAt]
omit [Fintype X.R.Slot] in
/-- A row on the hand alone, read on a hand with inputs. -/
theorem eval_lifted (q : Row J.Held J.Y.Λ) (none : q.prods = []) (v : J.Held) (z : ℕ → J.Y.Λ) :
    (Row.spread ⟨⟨[], q.rest ∘ Prod.fst⟩, fun g => q.other g ∘ Prod.fst⟩ ((keyPlaces J b).map (· ∘ Prod.fst))).eval (v, z) = (q.spread (keyPlaces J b)).eval v := by
  rw [keyPlaces, List.map_map, eval_range, eval_range]
  simp only [Quad.eval, none, comp_apply, List.map_nil]
omit [Fintype X.R.Slot] in
/-- A row with no shared factor. -/
theorem eval_alone (q : Quad (J.Held × (ℕ → J.Y.Λ)) J.Y.Λ) (v : J.Held × (ℕ → J.Y.Λ)) :
    (Row.spread ⟨q, 0⟩ ((keyPlaces J b).map (· ∘ Prod.fst))).eval v = q.eval v := by
  rw [keyPlaces, List.map_map, eval_range]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
/-- The row for a sum of elements has the sum of their values. -/
theorem eval_onSum (beside : BesideKey) {C : Finset p.Party} {ε : ℝ} (hX : X.Ok ε) (ok : J.Ok C) (m : J.R.Msg) (B : List (J.Y.Λ × J.R.Pos)) (v : J.Held) :
    ((onSum b j u m B).spread (keyPlaces J b)).eval v = (B.map fun y => y.1 * (onElement b j u m y.2).eval v).sum := by
  rw [eval_keys b u _ (fun s k => (B.map fun y => y.1 * besideKey b j u y.2 s k v).sum) v fun _ h => if_pos h]
  simp only [← List.sum_map_mul_right, sum_list_comm, Quad.eval, onSum, List.map_nil, List.sum_nil, zero_add, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  rw [← beside p X J C ε b j u m y.2 v hX ok, mul_add]
  simp only [mul_sum, mul_assoc]

end Values
end RobustTables.Knots
