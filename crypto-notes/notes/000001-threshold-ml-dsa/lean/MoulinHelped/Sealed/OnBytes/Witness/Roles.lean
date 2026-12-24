import MoulinHelped.Sealed.OnBytes.WitnessRoles
import Common.Hops.Proof.Eval
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Role
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sessions
open Moulin.Engine (nth)
open Shared.Games Moulin.Proof Common.Hop
variable {G : Setup} {V : Type}
theorem helper_free (a : Proc G) (i : Party G) (D : Form G V) l k r (live : a.live) (rd : ready a.memory) (h : i ∉ a.t.signers) :
    a.take i D l [] (.sign k r) = a.sign i D l k r := by simp [Proc.take, live, rd, h]
theorem helper_deaf (a : Proc G) (i : Party G) (D : Form G V) l armed k r (h : i ∉ a.t.signers) :
    a.take i D l armed (.fast k r) = pure none := by unfold Proc.take; split <;> simp [h]
theorem signer_needs (a : Proc G) (i : Party G) (D : Form G V) l armed k r (h : i ∈ a.t.signers) (n : r ∉ armed) :
    a.take i D l armed (.sign k r) = pure none ∧ a.take i D l armed (.fast k r) = pure none := by
  unfold Proc.take; constructor <;> split <;> simp [h, n]
/-- The deposit asks for its pad over the holders alone. -/
theorem deposit_set (a : Proc G) (i : Party G) (D : Form G V) :
    Law.Calls (fun | Want.deposit _ _ s => decide (s ≠ a.t.holders) | _ => false) (a.deposit i D) 0 := by
  unfold Proc.deposit
  split
  · exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩
  · trivial
/-- Over one set, on one context and with one key for each pair, the pads cancel. -/
theorem cancel (s : Finset (Party G)) (y : Party G × Party G → Lane) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, (if i < j then (nth (y (pairOf i j)) : Vals) else -nth (y (pairOf i j))) = 0 := by
  have e (i : Party G) : ∑ j ∈ s.erase i, (if i < j then (nth (y (pairOf i j)) : Vals) else -nth (y (pairOf i j))) =
      ∑ j ∈ s, (if i < j then (nth (y (pairOf i j)) : Vals) else if j < i then -nth (y (pairOf i j)) else 0) := by
    rw [← Finset.sum_erase (s := s) (a := i) (by simp)]
    refine sum_congr rfl fun j hj => ?_
    have := (mem_erase.1 hj).1
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · exact absurd h.symm this
    · simp [h, h.not_gt]
  simp only [e]
  have sw : ∑ i ∈ s, ∑ j ∈ s, (if i < j then (nth (y (pairOf i j)) : Vals) else if j < i then -nth (y (pairOf i j)) else 0) =
      ∑ i ∈ s, ∑ j ∈ s, (if i < j then (nth (y (pairOf i j)) : Vals) else 0) - ∑ i ∈ s, ∑ j ∈ s, (if j < i then (nth (y (pairOf i j)) : Vals) else 0) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_; rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  rw [sw, sum_comm (f := fun i j => if j < i then (nth (y (pairOf i j)) : Vals) else 0)]
  simp only [pairOf, min_comm, max_comm, sub_self]
theorem roles : Roles := fun _ _ a i D l armed k r => ⟨fun h => ⟨fun u v => helper_free a i D l k r u v h, helper_deaf a i D l armed k r h⟩, signer_needs a i D l armed k r⟩
theorem cancels : Cancel := fun G _ => ⟨deposit_set, fun g K hedge rid v s => by
  have m (l : List (Party G)) (f : Party G → Vals) (q : Party G → Prog (Oracle G) (Oracle.Ans G) Vals) (h : ∀ j, fixed g (q j) = .pure (f j)) :
      fixed g (l.mapM q) = .pure (l.map f) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.mapM_cons, fixed_bind, h, PMF.pure_bind, fixed_bind, ih, PMF.pure_bind]; rfl
  let y (p : Party G × Party G) : Lane := g (.inr (.keyed (K p) (.pad v p)))
  refine ⟨fun i => ((others s i).map fun j => if i < j then nth (y (pairOf i j)) else -nth (y (pairOf i j))).sum, fun i => ?_, ?_, fun i j e lt => ?_⟩
  · show fixed g (padOf i s _) = _
    unfold padOf
    rw [map_eq_pure_bind, fixed_bind, m _ _ _ fun j => rfl, PMF.pure_bind]; rfl
  · rw [← cancel s y]
    exact sum_congr rfl fun i _ => by dsimp only; rw [others, ← List.sum_toFinset _ (Finset.sort_nodup ..), Finset.sort_toFinset]
  · have p : pairOf i j = (i, j) := Prod.ext (min_eq_left lt.le) (max_eq_right lt.le)
    simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, if_pos lt]
    exact congrArg (fun q => (nth (y q) : Vals)) p⟩
end MoulinHelped.Sealed.OnBytes.Role
