import Refine.MoulinMajorityFull.Proof.PackedDealCoordinatorDefs
open MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed

theorem flatMap_at {α β : Type} (l : List α) (f : α → List β) {a : ℕ} (ha : a < l.length) {k : ℕ} :
    (l.flatMap f)[((l.take a).map fun x => (f x).length).sum + k]? = if k < (f l[a]).length then (f l[a])[k]? else
      (l.flatMap f)[((l.take a).map fun x => (f x).length).sum + k]? := by
  split_ifs with hk
  · have hs : l = l.take a ++ [l[a]] ++ l.drop (a + 1) := by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons ha, List.take_append_drop]
    have e : l.flatMap f = (l.take a).flatMap f ++ f l[a] ++ (l.drop (a + 1)).flatMap f := by
      conv_lhs => rw [hs]
      simp only [List.flatMap_append, List.flatMap_singleton]
    rw [e, List.append_assoc, List.getElem?_append_right (by simp [List.length_flatMap]), List.getElem?_append_left (by
      simp [List.length_flatMap]; omega)]
    simp [List.length_flatMap]
  · rfl

theorem filter_range_at (P : ℕ → Prop) [DecidablePred P] {g D : ℕ} (hg : g < D) (hP : P g) :
    ((List.range D).filter P)[((List.range g).filter P).length]? = some g := by
  have e : List.range D = List.range g ++ [g] ++ (List.range (D - (g + 1))).map ((g + 1) + ·) := by
    rw [List.append_assoc, List.singleton_append]
    rw [show D = g + (D - g) by omega, List.range_add]
    congr 1
    rw [show D - g = (D - (g + 1)) + 1 by omega, List.range_succ_eq_map]
    simp only [List.map_map, Function.comp_def, List.map_cons]
    first | rfl | (congr 1; rw [show g + (D - (g + 1) + 1) - (g + 1) = D - (g + 1) by omega]; apply List.map_congr_left; intro x _; omega)
  rw [e, List.filter_append, List.filter_append, List.append_assoc, List.getElem?_append_right (le_refl _)]
  simp [hP]

variable {G : Setup} (t : MoulinMajority.Task G)

theorem toldAt_at (i : Party G) (x : Bool × Bool × ℕ) {jj : ℕ} (hj : jj < (holders t x.1).length) {g : ℕ}
    (hg : g < ceilDiv x.2.2 (Packed.width t)) (htd : (holders t x.1)[jj] ∈ toldParties t x.1 i g) :
    (toldAt t i x)[(((holders t x.1).take jj).map fun j' => ((List.range (ceilDiv x.2.2 (Packed.width t))).filter
        fun g' => decide (j' ∈ toldParties t x.1 i g')).length).sum +
      ((List.range g).filter fun g' => decide ((holders t x.1)[jj] ∈ toldParties t x.1 i g')).length]? =
      some ((holders t x.1)[jj], g) := by
  unfold toldAt
  have := flatMap_at (holders t x.1) (fun j => ((List.range (ceilDiv x.2.2 (Packed.width t))).filter
    fun g' => decide (j ∈ toldParties t x.1 i g')).map (j, ·)) hj
    (k := ((List.range g).filter fun g' => decide ((holders t x.1)[jj] ∈ toldParties t x.1 i g')).length)
  simp only [List.length_map] at this
  rw [this]
  have hf := filter_range_at (fun g' => (holders t x.1)[jj] ∈ toldParties t x.1 i g') hg htd
  have hk : ((List.range g).filter fun g' => decide ((holders t x.1)[jj] ∈ toldParties t x.1 i g')).length <
      ((List.range (ceilDiv x.2.2 (Packed.width t))).filter fun g' => decide ((holders t x.1)[jj] ∈ toldParties t x.1 i g')).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hf; cases hf
  rw [if_pos hk, List.getElem?_map, hf]; rfl

theorem toldAt_length' (i : Party G) (x : Bool × Bool × ℕ) : (toldAt t i x).length =
    ((holders t x.1).map fun j' => ((List.range (ceilDiv x.2.2 (Packed.width t))).filter fun g' => decide (j' ∈ toldParties t x.1 i g')).length).sum := by
  unfold toldAt; rw [List.length_flatMap]; simp

theorem startsN_at (ds ss : List ℕ) (dg D : ℕ) {a jj : ℕ} (ha : a < ds.length) (hj : jj ≤ ss.length) :
    (startsN ds ss dg D).getD ((ss.length + 1) * a + jj) 0 =
      ((List.range a).map fun a' => ((List.range ss.length).map fun b => tellsN ds ss dg D a' b).sum).sum +
        ((List.range jj).map fun b => tellsN ds ss dg D a b).sum := by
  have hlt : (ss.length + 1) * a + jj < (ss.length + 1) * ds.length := by
    have : (ss.length + 1) * (a + 1) ≤ (ss.length + 1) * ds.length := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  unfold startsN
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range]
  have e1 : ((ss.length + 1) * a + jj) / (ss.length + 1) = a := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have e2 : ((ss.length + 1) * a + jj) % (ss.length + 1) = jj := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simp only [e1, e2]

theorem toldValues_at (ht : Ok t) (B : Party G → Message G) (x : Bool × Bool × ℕ) {a : ℕ} (ha : a < t.partyList.length)
    {jj : ℕ} (hj : jj < (holders t x.1).length) {g : ℕ} (hg : g < ceilDiv x.2.2 (Packed.width t))
    (htd : (holders t x.1)[jj] ∈ toldParties t x.1 (t.partyList[a]) g) :
    (toldValues t (fun i => some (B i)) x)[(startsN (sPts t) ((holders t x.1).map G.point) (degree t x.1)
        (ceilDiv x.2.2 (Packed.width t))).getD ((((holders t x.1).map G.point).length + 1) * a + jj) 0 +
      ((List.range g).filter fun g' => decide ((holders t x.1)[jj] ∈ toldParties t x.1 (t.partyList[a]) g')).length]? =
      some ((B (t.partyList[a])).deal x.1 ((holders t x.1)[jj]) g) := by
  have hr : ((holders t x.1).map G.point).length = (holders t x.1).length := List.length_map _
  have hsl : (sPts t).length = t.partyList.length := by simp [sPts, holders, Task.partyList]
  have hpt : ∀ a' (h : a' < t.partyList.length), (sPts t).getD a' 0 = G.point (t.partyList[a']) := by
    intro a' h
    rw [List.getD_eq_getElem _ _ (by omega)]; simp [sPts, holders, Task.partyList]
  have hmem : ∀ a' (h : a' < t.partyList.length), t.partyList[a'] ∈ t.parties := fun a' h => (Finset.mem_sort _).1 (List.getElem_mem h)
  have sum_take : ∀ {α : Type} (l : List α) (d : α) (n : ℕ) (hn : n ≤ l.length) (f : α → ℕ),
      ((l.take n).map f).sum = ((List.range n).map fun k => f (l.getD k d)).sum := by
    intro α l d n hn f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append, ih (by omega),
        List.range_succ, List.map_append, List.sum_append]
      simp [List.getElem?_eq_getElem (show n < l.length by omega)]
  have hlen0 : 0 < (holders t x.1).length := by omega
  set D := ceilDiv x.2.2 (Packed.width t) with hD
  set sp := (holders t x.1).map G.point with hsp
  have hjs : ∀ b < (holders t x.1).length, ∀ k (hk : k < t.partyList.length), tellsN (sPts t) sp (degree t x.1) D k b =
      ((List.range D).filter fun g' => decide ((holders t x.1).getD b ((holders t x.1)[jj]) ∈ toldParties t x.1 (t.partyList[k]) g')).length := by
    intro b hb k hk
    rw [hsp, tellsN_count ht x.1 (hmem k hk) (hpt k hk) hb D, List.countP_eq_length_filter, List.getD_eq_getElem _ _ hb]
  have hrow : ∀ k (hk : k < t.partyList.length), ((List.range sp.length).map fun b => tellsN (sPts t) sp (degree t x.1) D k b).sum =
      (toldAt t (t.partyList[k]) x).length := by
    intro k hk
    rw [toldAt_length', ← List.take_length (l := holders t x.1),
      sum_take (holders t x.1) ((holders t x.1)[jj]) _ (le_refl _), hr]
    apply congrArg; apply List.map_congr_left; intro b hb
    exact hjs b (List.mem_range.1 hb) k hk
  have hpre : ((List.range a).map fun a' => ((List.range sp.length).map fun b => tellsN (sPts t) sp (degree t x.1) D a' b).sum).sum =
      ((t.partyList.take a).map fun i => (toldAt t i x).length).sum := by
    rw [sum_take t.partyList (t.partyList[a]) a (by omega)]
    apply congrArg; apply List.map_congr_left; intro k hk
    have hk' : k < t.partyList.length := by have := List.mem_range.1 hk; omega
    rw [hrow k hk', List.getD_eq_getElem _ _ hk']
  have hin : ((List.range jj).map fun b => tellsN (sPts t) sp (degree t x.1) D a b).sum =
      (((holders t x.1).take jj).map fun j' => ((List.range D).filter fun g' => decide (j' ∈ toldParties t x.1 (t.partyList[a]) g')).length).sum := by
    rw [sum_take (holders t x.1) ((holders t x.1)[jj]) jj (by omega)]
    apply congrArg; apply List.map_congr_left; intro b hb
    exact hjs b (by have := List.mem_range.1 hb; omega) a ha
  rw [startsN_at (sPts t) sp (degree t x.1) D (by rw [hsl]; exact ha) (by rw [hsp, List.length_map]; omega), hpre, hin,
    Nat.add_assoc]
  have hat := toldAt_at t (t.partyList[a]) x hj hg htd
  unfold toldValues
  have := flatMap_at t.partyList (fun i => (toldAt t i x).map fun y => (some (B i)).elim 0 fun b => b.deal x.1 y.1 y.2) ha
    (k := (((holders t x.1).take jj).map fun j' => ((List.range D).filter fun g' => decide (j' ∈ toldParties t x.1 (t.partyList[a]) g')).length).sum +
      ((List.range g).filter fun g' => decide ((holders t x.1)[jj] ∈ toldParties t x.1 (t.partyList[a]) g')).length)
  simp only [List.length_map] at this
  rw [this]
  have hk : (((holders t x.1).take jj).map fun j' => ((List.range D).filter fun g' => decide (j' ∈ toldParties t x.1 (t.partyList[a]) g')).length).sum +
      ((List.range g).filter fun g' => decide ((holders t x.1)[jj] ∈ toldParties t x.1 (t.partyList[a]) g')).length < (toldAt t (t.partyList[a]) x).length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hat; cases hat
  rw [if_pos hk, List.getElem?_map, hat]; rfl
end Refine.MoulinMajorityFull.Packed
