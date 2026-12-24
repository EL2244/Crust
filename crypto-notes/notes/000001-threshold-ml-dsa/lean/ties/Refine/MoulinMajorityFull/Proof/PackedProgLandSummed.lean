import Refine.MoulinMajorityFull.Proof.CircuitSteps
import Refine.MoulinMajorityFull.Proof.PackedProgLandAdv
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem node_nowait {m : Prog} (h : ∀ w, m.wait w = false) (n f) {flag : Bool} (hf : flag = false) :
    ∀ w, (m.node n f flag).2.wait w = false := by
  intro w; simp only [Prog.node]; split_ifs <;> simp_all
theorem waits_none {m : Prog} (h : ∀ w, m.wait w = false) (v : Wv) : ¬ m.Waits v := fun ⟨i, _, e⟩ => by rw [h] at e; cases e
theorem lanes_nowait {m : Prog} (h : ∀ w, m.wait w = false) (l : List (Wv × By)) (hr : ∀ z ∈ l, ∀ n, z.2.reads n = none) :
    ∀ w, (m.lanes l).2.wait w = false := by
  unfold Prog.lanes
  refine node_nowait h _ _ ?_
  rw [List.any_eq_false]
  intro z hz
  simp [hr z hz, waits_none h]

theorem keptStep_quiet (m : Prog) (at' cnt : ℕ) (covers : List ℕ) (toW : List field.Fp) :
    m.Quiet (keptStep t m at' cnt covers toW).2 := by
  constructor <;> simp [keptStep, Prog.given, Prog.node, Prog.list, Prog.combine, Prog.lanes]
theorem clearStep_quiet (m : Prog) (at' cnt : ℕ) (covers : List ℕ) (clr : List field.Fp) :
    m.Quiet (clearStep t m at' cnt covers clr).2 := by
  constructor <;> simp only [clearStep, Prog.keep, Prog.node, Prog.list, Prog.lanes] <;> split_ifs <;> rfl
theorem keptStep_nowait {m : Prog} (h : ∀ w, m.wait w = false) (at' cnt : ℕ) (covers : List ℕ) (toW : List field.Fp) :
    ∀ w, (keptStep t m at' cnt covers toW).2.wait w = false := by
  simp only [keptStep, Prog.combine]
  have h1 := node_nowait h cnt (fun _ j => (keptPts toW at' cnt).getD j 0) (flag := false) rfl
  have h2 : ∀ w, ((m.given cnt (keptPts toW at' cnt)).2.list (hiddenWires t covers)).2.wait w = false := h1
  exact lanes_nowait h2 _ (by simp [By.reads])
theorem clearStep_nowait {m : Prog} (h : ∀ w, m.wait w = false) (at' cnt : ℕ) (covers : List ℕ) (clr : List field.Fp) :
    ∀ w, (clearStep t m at' cnt covers clr).2.wait w = false := by
  simp only [clearStep]
  have h1 : ∀ w, (m.keep (clearPts clr at' cnt)).2.wait w = false := by
    intro w; simp only [Prog.keep]; split_ifs <;> exact h w
  have h2 : ∀ w, ((m.keep (clearPts clr at' cnt)).2.list (hiddenWires t covers)).2.wait w = false := h1
  exact lanes_nowait h2 _ (by simp [By.reads, By.one])

theorem laterModels_quiet (seat : Bool) (toS toW clr : List field.Fp) (cov : ℕ → List ℕ) (L : List LEntry)
    (mw ms : Prog) (j : ℕ) : ms.Quiet (laterModels t seat toS toW clr cov L mw ms j).2 := by
  induction j with
  | zero => exact Prog.Quiet.refl ms
  | succ j ih =>
    rw [laterModels_succ]
    split
    · exact ih
    · exact ih.trans (keptStep_quiet _ _ _ _ _)
    · exact ih.trans (clearStep_quiet _ _ _ _ _)
    · exact ih
theorem laterModels_nowait (seat : Bool) (toS toW clr : List field.Fp) (cov : ℕ → List ℕ) (L : List LEntry)
    (mw ms : Prog) (h : ∀ w, ms.wait w = false) (j : ℕ) : ∀ w, (laterModels t seat toS toW clr cov L mw ms j).2.wait w = false := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [laterModels_succ]
    split
    · exact ih
    · exact keptStep_nowait ih _ _ _ _
    · exact clearStep_nowait ih _ _ _ _
    · exact ih
end Refine.MoulinMajorityFull.Packed
