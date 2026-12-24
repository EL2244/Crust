import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedProgLandKeptBase
import Refine.MoulinMajorityFull.Proof.PackedShapeLayout
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem laterModels_grows_from {pts : Bool → ℕ → Moulin.Fp} (seat : Bool) (toS toW clr : List field.Fp)
    (cov : ℕ → List ℕ) (L : List LEntry) (mw ms : Prog) (hf : ms.Fine pts)
    (hcnt : ∀ j < L.length, ∀ q, qOf (L.getD j (.Receives, 0, 0, 0)).1 = some q →
      t.slots * (cov (L.getD j (.Receives, 0, 0, 0)).2.2.2).length = (L.getD j (.Receives, 0, 0, 0)).2.2.1)
    (i : ℕ) : ∀ J, i ≤ J → J ≤ L.length → ∃ m, (laterModels t seat toS toW clr cov L mw ms i).2.Grows
      (laterModels t seat toS toW clr cov L mw ms J).2 m := by
  intro J hiJ hJ
  induction J with
  | zero => have : i = 0 := by omega
            subst this; exact ⟨0, Prog.Grows.refl _ 0⟩
  | succ J ih =>
    rcases Nat.lt_or_ge J i with hl | hl
    · have : i = J + 1 := by omega
      subst this; exact ⟨0, Prog.Grows.refl _ 0⟩
    · obtain ⟨m0, g0⟩ := ih hl (by omega)
      have hJl : J < L.length := by omega
      obtain ⟨fJ, -⟩ := laterModels_summed (t := t) seat toS toW clr cov L mw ms hf hcnt J (by omega)
      rw [laterModels_succ]
      split
      · exact ⟨m0, g0⟩
      · rename_i q e
        obtain ⟨-, g1, -⟩ := keptStep_bounds (t := t) fJ (L.getD J (.Receives, 0, 0, 0)).2.1
          (L.getD J (.Receives, 0, 0, 0)).2.2.1 (cov (L.getD J (.Receives, 0, 0, 0)).2.2.2) toW
          (hcnt J hJl q.val (by rw [e]; rfl))
        exact ⟨_, g0.trans g1⟩
      · rename_i q e
        obtain ⟨-, g1, -⟩ := clearStep_bounds (t := t) fJ (L.getD J (.Receives, 0, 0, 0)).2.1
          (L.getD J (.Receives, 0, 0, 0)).2.2.1 (cov (L.getD J (.Receives, 0, 0, 0)).2.2.2) clr
          (hcnt J hJl q.val (by rw [e]; rfl))
        exact ⟨_, g0.trans g1⟩
      · exact ⟨m0, g0⟩

theorem outNumber_two {l : List (Usize × Reveal × packed.program.Ends)}
    (hnd : (l.filterMap fun e => outNumber e.2.2).Nodup) {i i' : ℕ} (hi : i < l.length) (hi' : i' < l.length)
    (hlt : i < i') {q : ℕ} (hq : outNumber (l[i]).2.2 = some q) (hq' : outNumber (l[i']).2.2 = some q) : False := by
  rw [← List.take_append_drop i' l, List.filterMap_append, List.nodup_append] at hnd
  have h1 : q ∈ (l.take i').filterMap fun e => outNumber e.2.2 :=
    List.mem_filterMap.2 ⟨l[i], by
      rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩, hq⟩
  have h2 : q ∈ (l.drop i').filterMap fun e => outNumber e.2.2 :=
    List.mem_filterMap.2 ⟨l[i'], by
      rw [List.mem_iff_getElem]; exact ⟨0, by simp; omega, by simp⟩, hq'⟩
  exact hnd.2.2 q h1 q h2 rfl

theorem outNumber_inj {l : List (Usize × Reveal × packed.program.Ends)} {N : ℕ}
    (h : (l.filterMap fun e => outNumber e.2.2) = List.range N)
    {e e' : Usize × Reveal × packed.program.Ends} (he : e ∈ l) (he' : e' ∈ l) {q : ℕ}
    (hq : outNumber e.2.2 = some q) (hq' : outNumber e'.2.2 = some q) (hne : e.1 ≠ e'.1) : False := by
  have hnd : (l.filterMap fun e => outNumber e.2.2).Nodup := by rw [h]; exact List.nodup_range
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem he'
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · exact outNumber_two hnd hi hi' hlt hq hq'
  · subst heq; exact hne rfl
  · exact outNumber_two hnd hi' hi hgt hq' hq
end Refine.MoulinMajorityFull.Packed
