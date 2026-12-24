import Refine.Pingo.Proof.Seeds.Bits
import Refine.Pingo.Proof.Seeds.Acc
/-! # From sums over the listed sets to the model's points and values -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

theorem testBit_word {n : ℕ} (U : Finset (Fin n)) (p : Fin n) : (word U).testBit p.val = true ↔ p ∈ U := by
  have := Finset.toFinset_bitIndices_sum_two_pow (U.map Fin.valEmbedding)
  rw [sum_map] at this
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, word]
  simp only [Fin.valEmbedding_apply] at this
  rw [this]; simp [Fin.val_inj]
theorem and_word {n : ℕ} (U : Finset (Fin n)) (p : Fin n) : word U &&& 2 ^ p.val = 0 ↔ p ∉ U := by
  rw [Nat.and_two_pow, ← testBit_word]
  cases (word U).testBit p.val <;> simp

variable {T f : ℕ} {π : Places T F} {s : seeds.Seeds} {j : Fin T} {g : Sets T f → ℕ} {σ : Sets T f → Bytes}
/-- What s holds at each place of the list l of sets. -/
structure Listed (π : Places T F) (s : seeds.Seeds) (j : Fin T) (g : Sets T f → ℕ) (σ : Sets T f → Bytes) (l : List (Sets T f)) : Prop where
  len : s.sets.length = l.length
  set : ∀ i (h : i < l.length), setOf s i = word l[i].1
  flow : ∀ i (h : i < l.length) t x, flowOf s t x i = seeded t (σ l[i]) (g l[i]) x
  weight : ∀ i (h : i < l.length), (weightOf s i : F) * fe s.unscale = π.phi l[i].1 (π.x j)
  sum : ∀ (R : Type) [AddCommMonoid R] (φ : Sets T f → R) (u : ℕ → R), (∀ i (h : i < l.length), u i = φ l[i]) →
    ∑ i ∈ range s.sets.length, u i = ∑ U with j ∉ U.1, φ U

theorem map_get {α β γ : Type} [Inhabited α] {a : List α} {b : List β} {u : α → γ} {v : β → γ} (h : a.map u = b.map v) (i : ℕ)
    (hi : i < b.length) : u a[i]! = v b[i] := by
  have l : a.length = b.length := by simpa using congrArg List.length h
  rw [getElem!_pos a i (by omega), ← List.getElem_map u (h := by simpa [l] using hi), ← List.getElem_map v (h := by simpa using hi)]
  simp only [h]
theorem sum_range_get {α R : Type} [Inhabited α] [AddCommMonoid R] (l : List α) (φ : α → R) :
    ∑ i ∈ range l.length, φ l[i]! = (l.map φ).sum := by
  rw [← Fin.sum_univ_getElem, sum_range, ← Fin.sum_congr' _ (List.length_map φ)]
  exact sum_congr rfl fun i _ => by rw [getElem!_pos _ _ (by simpa using i.2)]; simp
theorem _root_.Refine.Pingo.IsSeeds.listed (h : IsSeeds π s j g σ) : Wf s ∧ ∃ l, Listed π s j g σ l := by
  obtain ⟨-, -, -, -, hT, l, nd, mem, h1, h2, h3, h4, h5, h6⟩ := h
  have e1 : s.sets.length = l.length := by simpa using congrArg List.length h1
  have e2 : s.groups.length = l.length := by simpa using congrArg List.length h2
  have e3 : s.seeds.length = l.length := by simpa using congrArg List.length h3
  have e4 : s.weights.length = l.length := by simpa using congrArg List.length h4
  have fin : l.toFinset = univ.filter fun U : Sets T f => j ∉ U.1 := by ext U; simp [mem]
  refine ⟨⟨by omega, by omega, by omega, ?_, ?_, h5⟩, l, e1, map_get h1, fun i hi t x => ?_, fun i hi => ?_, fun R _ φ u hu => ?_⟩
  · have := sum_range_get s.weights.val fun w => |w.val|
    rw [e1, ← e4]
    refine this.trans_lt ?_
    have c : ∀ w : List I64, (w.map fun x => |x.val|).sum = (((ints w).map Int.natAbs).sum : ℕ) := fun w => by
      induction w with
      | nil => rfl
      | cons a w ih => simp only [ints, List.map_cons, List.sum_cons, Nat.cast_add, Int.natCast_natAbs] at ih ⊢; rw [ih]
    rw [c]; exact_mod_cast h6
  · rw [e1, ← List.toFinset_card_of_nodup nd, fin]
    refine (card_le_card_of_injOn (t := (univ.erase j).powerset) (·.1) (fun U hU => ?_) fun U _ V _ e => Subtype.ext e).trans ?_
    · exact mem_coe.2 (mem_powerset.2 (subset_erase.2 ⟨subset_univ _, (mem_filter.1 (mem_coe.1 hU)).2⟩))
    · rw [card_powerset, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [flowOf, map_get h3 i hi, map_get h2 i hi]
  · have : s.weights.val.map (fun w : I64 => (w.val : F) * fe s.unscale) = l.map fun U => π.phi U.1 (π.x j) :=
      Eq.trans (by simp [ints, Function.comp_def, List.flatMap_map, ← List.map_eq_flatMap]) h4
    exact map_get this i hi
  · rw [← fin, List.sum_toFinset _ nd, ← Fin.sum_univ_getElem, e1, sum_range, ← Fin.sum_congr' _ (List.length_map φ)]
    exact sum_congr rfl fun i _ => by rw [hu _ (by simpa using i.2)]; simp

variable {l : List (Sets T f)} (h : Listed π s j g σ l) {p : ℕ → Prop} {q : Sets T f → Prop} (hp : ∀ i (hi : i < l.length), p i ↔ ¬ q l[i])
include h hp
/-- A weighed sum over the listed sets, times unscale, is the signer's point. -/
theorem Listed.point (t x) (H : Flow → ℤ) :
    ((∑ i ∈ range s.sets.length with p i, weightOf s i * H (flowOf s t x i) : ℤ) : F) * fe s.unscale =
      π.point (fun U => if q U then 0 else (H (seeded t (σ U) (g U) x) : F)) j := by
  rw [sum_filter, Int.cast_sum, sum_mul]
  refine h.sum F _ _ fun i hi => ?_
  by_cases c : q l[i]
  · simp [c, hp i hi]
  · simp only [if_pos ((hp i hi).2 c), if_neg c, ← h.weight i hi, h.flow i hi]; push_cast; ring
/-- A plain sum over the listed sets. -/
theorem Listed.plain (t x) (H : Flow → ℤ) :
    ∑ i ∈ range s.sets.length with p i, 1 * H (flowOf s t x i) = ∑ U with j ∉ U.1, if q U then 0 else H (seeded t (σ U) (g U) x) := by
  rw [sum_filter]
  refine h.sum ℤ _ _ fun i hi => ?_
  by_cases c : q l[i]
  · simp [c, hp i hi]
  · rw [if_pos ((hp i hi).2 c), if_neg c, h.flow i hi, one_mul]
omit h hp
theorem value_without {R : Type} [AddCommMonoid R] (P : Sets T f → R) : value (without j P) = ∑ U with j ∉ U.1, P U := by
  rw [value, sum_filter]; exact sum_congr rfl fun U _ => by simp [without]
theorem point_without (P : Sets T f → F) : π.point (without j P) j = π.point P j :=
  sum_congr rfl fun U hU => by rw [without, if_neg (mem_filter.1 hU).2]
theorem number_element (f : Flow) (m : List ℕ) (k : ℕ) : ((Masks.number (bitsOf f) (64 * span m k) 255 : ℤ) : F) = element f m k := by
  rw [Int.cast_natCast, element, ← number_drawF]; congr 2; unfold span; ring

end Sd
end Refine.Pingo
