import Refine.GlazeLasting.Statement.Streams
import Refine.GlazeProof.Proof.Runs
/-! # The two ends of a pair -/
noncomputable section
namespace Refine.GlazeLasting.Streams
open Finset Classical
open Common (Bytes)
open Glaze (Flow)

section
variable {α : Type} [AddCommGroup α] {draw : Flow → ℕ → Option (List α)} (len : ∀ f n x, draw f n = some x → x.length = n)
include len
theorem folded (f : ℕ → Flow) (p n t : ℕ) (os : List ℕ) : ∀ v y : List α, v.length = n →
    os.foldlM (fun v o => (draw (f o) v.length).map fun x => List.zipWith (fun a b => if p < o then a + b else a - b) v x) v = some y →
    y.getD t 0 = v.getD t 0 + (os.map fun o => if p < o then ((draw (f o) n).getD []).getD t 0 else -((draw (f o) n).getD []).getD t 0).sum := by
  induction os with
  | nil => intro v y _ h; cases h; simp
  | cons o os ih =>
    intro v y hv h
    rw [List.foldlM_cons, hv] at h
    cases e : draw (f o) n with
    | none => simp [e] at h
    | some x =>
      have lx := len _ _ _ e
      rw [e] at h
      rw [ih _ y (by simp [hv, lx]) h, List.map_cons, List.sum_cons, e, ← add_assoc]
      congr 1
      by_cases c : t < n
      · rw [List.getD_eq_getElem _ _ (by simp [hv, lx, c]), List.getElem_zipWith, List.getD_eq_getElem v _ (by omega), Option.getD_some, List.getD_eq_getElem x _ (by omega)]
        split <;> simp [sub_eq_add_neg]
      · rw [List.getD_eq_default _ _ (by simp [hv, lx]; omega), List.getD_eq_default v _ (by omega), Option.getD_some, List.getD_eq_default x _ (by omega)]
        simp
theorem cancels (l parts) : Pairs.Cancels fun π => π.padded draw l parts := by
  intro π set n v y J h t
  let D (i o : ℕ) : α := ((draw ((π i).stream o l (min set[i]! set[o]!) (max set[i]! set[o]!) parts) n).getD []).getD t 0
  have one (i) (hi : i ∈ range set.length) : (y i).getD t 0 = (v i).getD t 0 +
      ((∑ o ∈ range set.length, if i < o then D i o else 0) - ∑ o ∈ range set.length, if o < i then D i o else 0) := by
    obtain ⟨e1, e2, -⟩ := J i (mem_range.1 hi)
    have := folded len (fun o => (π i).stream o l (min (π i).party (π i).set[o]!) (max (π i).party (π i).set[o]!) parts) _ n t _ _ _ (h i (mem_range.1 hi)).1
      (h i (mem_range.1 hi)).2
    rw [this, Pairs.party, e1, e2, ← sum_sub_distrib, ← sum_erase (range set.length) (a := i) (by simp), ← List.sum_toFinset _ (List.nodup_range.erase i)]
    congr 1
    refine sum_congr (by ext; simp [List.nodup_range.mem_erase_iff]) fun o ho => ?_
    have := ne_of_mem_erase ho
    split_ifs <;> first | omega | simp [D]
  rw [sum_congr rfl one, sum_add_distrib, sum_sub_distrib, sum_comm (s := range set.length) (f := fun i o => if o < i then D i o else 0), add_eq_left, sub_eq_zero]
  refine sum_congr rfl fun i hi => sum_congr rfl fun o ho => ?_
  split
  · simp only [D, Pairs.stream, (J i (mem_range.1 hi)).2.2 o (mem_range.1 ho) (by omega), min_comm set[o]!, max_comm set[o]!]
  · rfl
end

theorem meaning : Streams.Meaning := by
  have len {α : Type} (d : Flow → ℕ → Option (α × ℕ)) (f n x) (h : (Glaze.draws (d f) n 0).map (·.1) = some x) : x.length = n := by
    obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact Glaze.draws_length e
  refine ⟨fun μ set nd h i hi => ?_, fun l parts => ⟨cancels (len _) l parts, cancels (len _) l parts⟩, fun π set J i hi j hj ne step ctx m => ?_⟩
  · have at' (k) (hk : k < set.length) : set[k]! = set[k] := getElem!_pos set k hk
    have key (a b) (ha : a < set.length) (hb : b < set.length) (c : b ≠ a) : ((μ a).keysOn "glaze-lasting/pair" set)[b]! =
        Mldsa.read (Glaze.stream Glaze.cshake "glaze-lasting/pair" [(μ a).pairs[set[b]!]!]) 0 32 := by
      rw [Member.keysOn, getElem!_pos (List.map _ _) b (by simpa using hb), List.getElem_map, (h a ha).1, at' a ha, at' b hb, if_neg fun e => c (nd.getElem_inj_iff.1 e)]
    refine ⟨rfl, ?_, fun j hj ne => ?_⟩
    · show set.idxOf (μ i).party = i
      rw [(h i hi).1, at' i hi, nd.idxOf_getElem]
    · show ((μ i).keysOn _ set)[j]! = ((μ j).keysOn _ set)[i]!
      rw [key i j hi hj ne, key j i hj hi ne.symm, (h i hi).2 j hj]
  · obtain ⟨a1, a2, a3⟩ := J i hi
    obtain ⟨b1, b2, -⟩ := J j hj
    have l : ((π i).tag j true step ctx m).length = 32 := by simp [Pairs.tag, Mldsa.read]
    have t : (π j).tag i false step ctx m = (π i).tag j true step ctx m := by simp only [Pairs.tag, Pairs.stream, Pairs.party, a1, a2, b1, b2, a3 j hj ne]; simp
    simp [Pairs.handed, Pairs.hand, l, t]

end Refine.GlazeLasting.Streams
