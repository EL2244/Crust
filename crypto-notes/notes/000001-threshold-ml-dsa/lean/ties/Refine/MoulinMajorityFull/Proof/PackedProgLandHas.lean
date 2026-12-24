import Refine.MoulinMajorityFull.Proof.CircuitStart
import Refine.MoulinMajorityFull.Proof.PackedProgHidden
import Refine.MoulinMajorityFull.Proof.PackedProgLandLaterBase
open Moulin MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {pts : Bool → ℕ → Fp}

theorem hiddenVal (ht : Ok t) {V : Dealt} {m : Prog} (hfine : m.Fine (ptsS t V))
    (hdl : m.dealt false = 0 ∧ m.dealt true = (count t true).1) {covers : List ℕ}
    (hc : ∀ x ∈ covers, Packed.width t * mixing t ≤ x ∧ x < Packed.width t * (mixing t + tied t))
    (y : ℕ) (hy : y < t.slots * covers.length) :
    m.Val ((hiddenWires t covers).getD y 0)
      fun _ => V true (tieAt t (covers.getD (y / t.slots) 0 - Packed.width t * mixing t) (y % t.slots)) := by
  have hz := sized ht
  have hk0 : 0 < t.slots := by have := hz.sizes.2.1; omega
  have hcnt : (count t true).1 ≤ 2 ^ 21 := hz.counts.2.1
  have hrest : rest t true ≤ (count t true).1 := by simp only [count, if_true]; omega
  have hq : y / t.slots < covers.length := by
    rw [Nat.div_lt_iff_lt_mul hk0]; rw [Nat.mul_comm] at hy; exact hy
  have hr : y % t.slots < t.slots := Nat.mod_lt _ hk0
  obtain ⟨hx, hx'⟩ := hc _ (List.getElem_mem hq)
  obtain ⟨hlo, hhi, hsub⟩ := hiddenAt_lt ht hx hx' hr
  have hyl : y < (hiddenWires t covers).length := by rw [hiddenWires_length]; exact hy
  have hget : (hiddenWires t covers).getD y 0 = hiddenAt t covers[y / t.slots] (y % t.slots) := by
    have hyl' : y < (hiddenWires t covers).length := hyl
    simp [hiddenWires, List.getD_eq_getElem?_getD, hiddenAt, List.getElem?_eq_getElem hq, hy]
  rw [hget]
  have hone : m.one = (count t true).1 := by simp [Prog.one, hdl.1, hdl.2]
  have hwl := hfine.one
  refine ⟨by omega, fun ys => ?_⟩
  rw [(hfine.dealt _ (by omega)).2 ys]
  simp only [Prog.dealtVal, hdl.1, hdl.2, ptsS, if_true, List.getD_eq_getElem _ _ hq]
  rw [if_neg (by omega), if_pos (by omega), lastFirst, if_neg (by omega), Nat.sub_zero, hsub]

theorem rootsStep_has (seat : Bool) (m : Prog) (at' cnt : ℕ) (toS : List field.Fp) :
    (rootsStep seat m at' cnt toS).2.Has (rootsStep seat m at' cnt toS).1 cnt
      fun _ j => (if seat then (partW toS at' cnt).map fpOf else []).getD j 0 :=
  Prog.node_has m cnt _ false

theorem keptStep_has {m : Prog} (hf : m.Fine pts) {covers : List ℕ} {cnt : ℕ} {g : ℕ → Fp} (at' : ℕ)
    (toW : List field.Fp) (hl : (hiddenWires t covers).length = cnt)
    (hh : ∀ i < cnt, m.Val ((hiddenWires t covers).getD i 0) fun _ => g i) :
    (keptStep t m at' cnt covers toW).2.Has (keptStep t m at' cnt covers toW).1 cnt
      fun _ i => g i + (keptPts toW at' cnt).getD i 0 := by
  simp only [keptStep]
  have a1 := Prog.node_adds hf cnt (fun _ j => (keptPts toW at' cnt).getD j 0) false
  have hg1 := Prog.node_has m cnt (fun _ j => (keptPts toW at' cnt).getD j 0) false
  have a2 := Prog.list_adds a1.fine (hiddenWires t covers)
  have hl1 := Prog.list_has (m := (m.given cnt (keptPts toW at' cnt)).2) (f := fun _ i => g i) hl
    fun i hi => (hh i hi).grows a1.grows
  have := Prog.combine_has hl1 (hg1.grows a2.grows) 1 1
  exact this.congr fun ys i hi => by simp

theorem clearStep_has {m : Prog} (hf : m.Fine pts) {covers : List ℕ} {cnt : ℕ} {g : ℕ → Fp} (at' : ℕ)
    (clr : List field.Fp) (hl : (hiddenWires t covers).length = cnt)
    (hh : ∀ i < cnt, m.Val ((hiddenWires t covers).getD i 0) fun _ => g i) :
    (clearStep t m at' cnt covers clr).2.Has (clearStep t m at' cnt covers clr).1 cnt
      fun _ i => g i + if m.follows then 0 else (clearPts clr at' cnt).getD i 0 := by
  simp only [clearStep]
  have a1 := Prog.keep_adds hf (clearPts clr at' cnt)
  have a2 := Prog.list_adds a1.fine (hiddenWires t covers)
  have hl1 := Prog.list_has (m := (m.keep (clearPts clr at' cnt)).2) (f := fun _ i => g i) hl
    fun i hi => (hh i hi).grows a1.grows
  have hone := a2.fine.val_one
  have := Prog.lanes_has ((m.keep (clearPts clr at' cnt)).2.list (hiddenWires t covers)).2
    (l := [(((m.keep (clearPts clr at' cnt)).2.list (hiddenWires t covers)).1, By.one),
      (Wv.rep ((m.keep (clearPts clr at' cnt)).2.list (hiddenWires t covers)).2.one cnt, By.kept 1 (m.keep (clearPts clr at' cnt)).1)])
    (n := cnt) (by simp [Prog.list, hl])
  refine this.congr fun ys i hi => ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, By.lane, By.one]
  rw [(hl1.val i hi).2 ys]
  have hr : (Wv.rep ((m.keep (clearPts clr at' cnt)).2.list (hiddenWires t covers)).2.one cnt).get
      ((m.keep (clearPts clr at' cnt)).2.list (hiddenWires t covers)).2.lists i =
      ((m.keep (clearPts clr at' cnt)).2.list (hiddenWires t covers)).2.one := by simp [Wv.get, Wv.rep]
  rw [hr, hone.2 ys]
  have hk : ((m.keep (clearPts clr at' cnt)).2.list (hiddenWires t covers)).2.kept = (m.keep (clearPts clr at' cnt)).2.kept := rfl
  rw [hk]
  simp only [Prog.keep]
  split_ifs with hfo
  · simp [List.getD_eq_getElem?_getD]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
end Refine.MoulinMajorityFull.Packed
