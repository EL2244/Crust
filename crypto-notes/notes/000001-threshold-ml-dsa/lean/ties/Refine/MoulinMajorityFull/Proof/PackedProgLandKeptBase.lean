import Refine.MoulinMajorityFull.Proof.CircuitStart
import Refine.MoulinMajorityFull.Proof.PackedProgHidden
import Refine.MoulinMajorityFull.Proof.PackedProgLandAdv
open Moulin
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

def kc1 (e : LEntry) : ℕ :=
  match e.1 with
  | .Kept _ => e.2.2.1
  | .Clear _ => e.2.2.1
  | _ => 0
theorem keptCount_eq (L : List LEntry) : keptCount L = (L.map kc1).sum := rfl
theorem keptCount_take_succ (L : List LEntry) {j : ℕ} (hj : j < L.length) :
    keptCount (L.take (j + 1)) = keptCount (L.take j) + kc1 (L.getD j (.Receives, 0, 0, 0)) := by
  rw [keptCount_eq, keptCount_eq, List.map_take, List.map_take, List.take_add_one, List.getElem?_map,
    List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]
  simp
theorem keptCount_take_le (L : List LEntry) (j : ℕ) : keptCount (L.take j) ≤ keptCount L := by
  rw [keptCount_eq, keptCount_eq, List.map_take]
  have := List.sum_take_add_sum_drop (L.map kc1) j
  omega

theorem keptStep_bounds {pts : Bool → ℕ → Fp} {m : Prog} (hf : m.Fine pts) (at' cnt : ℕ) (covers : List ℕ)
    (toW : List field.Fp) (hc : t.slots * covers.length = cnt) :
    let m' := (keptStep t m at' cnt covers toW).2
    m'.Fine pts ∧ m.Grows m' (2 * cnt) ∧ m'.wires = m.wires + 2 * cnt ∧ m'.lists.length = m.lists.length + cnt ∧
      m'.kept = m.kept := by
  simp only [keptStep]
  set g := m.given cnt (keptPts toW at' cnt) with hg
  set l := g.2.list (hiddenWires t covers) with hl
  have a1 : Prog.Adds pts m g.2 cnt := Prog.node_adds hf _ _ _
  have a2 := Prog.list_adds a1.fine (hiddenWires t covers)
  have hlen : (hiddenWires t covers).length = cnt := by rw [hiddenWires_length, hc]
  rw [hlen] at a2
  have e3 : ([(l.1, By.num 1), (g.1, By.num 1)].headD (⟨0, 0, 0, 0⟩, .one)).1.len = cnt := by
    simp [hl, Prog.list, hlen]
  have a3 := Prog.lanes_adds a2.fine e3
  have hw : (l.2.combine l.1 1 g.1 1).2.wires = m.wires + 2 * cnt := by
    simp [Prog.combine, Prog.lanes, Prog.node, hl, hg, Prog.given, Prog.list, hlen]; omega
  have hls : (l.2.combine l.1 1 g.1 1).2.lists.length = m.lists.length + cnt := by
    simp [Prog.combine, Prog.lanes, Prog.node, hl, hg, Prog.given, Prog.list, hlen]
  have hk : (l.2.combine l.1 1 g.1 1).2.kept = m.kept := by
    simp [Prog.combine, Prog.lanes, Prog.node, hl, hg, Prog.given, Prog.list]
  have gr := (a1.trans a2).trans a3
  refine ⟨a3.fine, { gr.grows with wires := ⟨gr.grows.wires.1, by omega⟩, lists := ⟨gr.grows.lists.1, by omega⟩ }, hw, hls, hk⟩
theorem clearStep_bounds {pts : Bool → ℕ → Fp} {m : Prog} (hf : m.Fine pts) (at' cnt : ℕ) (covers : List ℕ)
    (clr : List field.Fp) (hc : t.slots * covers.length = cnt) :
    let m' := (clearStep t m at' cnt covers clr).2
    m'.Fine pts ∧ m.Grows m' (2 * cnt) ∧ m'.wires = m.wires + cnt ∧ m'.lists.length = m.lists.length + cnt ∧
      m'.kept.length ≤ m.kept.length + cnt := by
  simp only [clearStep]
  set kp := m.keep (clearPts clr at' cnt) with hkp
  set l := kp.2.list (hiddenWires t covers) with hl
  have a1 : Prog.Adds pts m kp.2 0 := Prog.keep_adds hf _
  have a2 := Prog.list_adds a1.fine (hiddenWires t covers)
  have hlen : (hiddenWires t covers).length = cnt := by rw [hiddenWires_length, hc]
  rw [hlen] at a2
  have e3 : ([(l.1, By.one), (Wv.rep l.2.one cnt, By.kept 1 kp.1)].headD (⟨0, 0, 0, 0⟩, .one)).1.len = cnt := by
    simp [hl, Prog.list, hlen]
  have a3 := Prog.lanes_adds a2.fine e3
  have hpl : (clearPts clr at' cnt).length ≤ cnt := by simp [clearPts]
  have hkw : kp.2.wires = m.wires ∧ kp.2.lists = m.lists ∧ kp.2.kept.length ≤ m.kept.length + cnt := by
    simp only [hkp, Prog.keep]
    split_ifs
    · simp
    · simp; omega
  have hw : (l.2.lanes [(l.1, By.one), (Wv.rep l.2.one cnt, By.kept 1 kp.1)]).2.wires = m.wires + cnt := by
    simp only [Prog.lanes, Prog.node, hl, Prog.list, hlen, hkw.1]; simp [hlen]
  have hls : (l.2.lanes [(l.1, By.one), (Wv.rep l.2.one cnt, By.kept 1 kp.1)]).2.lists.length = m.lists.length + cnt := by
    simp only [Prog.lanes, Prog.node, hl, Prog.list, hkw.2.1]; simp [hlen]
  have hk : (l.2.lanes [(l.1, By.one), (Wv.rep l.2.one cnt, By.kept 1 kp.1)]).2.kept.length ≤ m.kept.length + cnt := by
    simp only [Prog.lanes, Prog.node, hl, Prog.list]; exact hkw.2.2
  have gr := (a1.trans a2).trans a3
  refine ⟨a3.fine, { gr.grows with wires := ⟨gr.grows.wires.1, by omega⟩, lists := ⟨gr.grows.lists.1, by omega⟩ }, hw, hls, hk⟩
theorem laterModels_summed {pts : Bool → ℕ → Fp} (seat : Bool) (toS toW clr : List field.Fp) (cov : ℕ → List ℕ)
    (L : List LEntry) (mw ms : Prog) (hf : ms.Fine pts)
    (hcnt : ∀ j < L.length, ∀ q, qOf (L.getD j (.Receives, 0, 0, 0)).1 = some q →
      t.slots * (cov (L.getD j (.Receives, 0, 0, 0)).2.2.2).length = (L.getD j (.Receives, 0, 0, 0)).2.2.1)
    (j : ℕ) (hj : j ≤ L.length) :
    (laterModels t seat toS toW clr cov L mw ms j).2.Fine pts ∧
      ms.Grows (laterModels t seat toS toW clr cov L mw ms j).2 (2 * keptCount (L.take j)) ∧
      (laterModels t seat toS toW clr cov L mw ms j).2.wires ≤ ms.wires + 2 * keptCount (L.take j) ∧
      (laterModels t seat toS toW clr cov L mw ms j).2.lists.length ≤ ms.lists.length + keptCount (L.take j) ∧
      (laterModels t seat toS toW clr cov L mw ms j).2.kept.length ≤ ms.kept.length + keptCount (L.take j) := by
  induction j with
  | zero => exact ⟨hf, by simp [laterModels, keptCount]; exact Prog.Grows.refl ms 0, by simp [laterModels, keptCount],
      by simp [laterModels, keptCount], by simp [laterModels, keptCount]⟩
  | succ j ih =>
    have hjl : j < L.length := by omega
    obtain ⟨f0, g0, w0, l0, k0⟩ := ih (by omega)
    rw [laterModels_succ, keptCount_take_succ L hjl]
    unfold kc1
    split
    · rename_i e; simp only [e]; exact ⟨f0, g0, w0, l0, k0⟩
    · rename_i q e
      simp only [e]
      obtain ⟨f1, g1, w1, l1, k1⟩ := keptStep_bounds (t := t) f0 (L.getD j (.Receives, 0, 0, 0)).2.1
        (L.getD j (.Receives, 0, 0, 0)).2.2.1 (cov (L.getD j (.Receives, 0, 0, 0)).2.2.2) toW
        (hcnt j hjl q.val (by rw [e]; rfl))
      refine ⟨f1, by have := g0.trans g1; rw [Nat.mul_add]; exact this, by omega, by omega, by rw [k1]; omega⟩
    · rename_i q e
      simp only [e]
      obtain ⟨f1, g1, w1, l1, k1⟩ := clearStep_bounds (t := t) f0 (L.getD j (.Receives, 0, 0, 0)).2.1
        (L.getD j (.Receives, 0, 0, 0)).2.2.1 (cov (L.getD j (.Receives, 0, 0, 0)).2.2.2) clr
        (hcnt j hjl q.val (by rw [e]; rfl))
      refine ⟨f1, by have := g0.trans g1; rw [Nat.mul_add]; exact this, by omega, by omega, by omega⟩
    · rename_i e1 e2 e3
      split
      · rename_i q hq; exact absurd hq (e2 q)
      · rename_i q hq; exact absurd hq (e3 q)
      · simp only [Nat.add_zero]; exact ⟨f0, g0, w0, l0, k0⟩
end Refine.MoulinMajorityFull.Packed
