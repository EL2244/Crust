import Refine.MoulinMajorityFull.Proof.PackedProgLandInv
import Refine.MoulinMajorityFull.Proof.ProgramPackedForms
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem laterModels_succ (seat : Bool) (toS toW clr : List field.Fp) (cov : ℕ → List ℕ) (L : List LEntry) (mw ms : Prog)
    (j : ℕ) : laterModels t seat toS toW clr cov L mw ms (j + 1) =
      match (L.getD j (.Receives, 0, 0, 0)).1 with
      | .Roots => ((rootsStep seat (laterModels t seat toS toW clr cov L mw ms j).1 (L.getD j (.Receives, 0, 0, 0)).2.1
          (L.getD j (.Receives, 0, 0, 0)).2.2.1 toS).2, (laterModels t seat toS toW clr cov L mw ms j).2)
      | .Kept _ => ((laterModels t seat toS toW clr cov L mw ms j).1, (keptStep t (laterModels t seat toS toW clr cov L mw ms j).2
          (L.getD j (.Receives, 0, 0, 0)).2.1 (L.getD j (.Receives, 0, 0, 0)).2.2.1 (cov (L.getD j (.Receives, 0, 0, 0)).2.2.2) toW).2)
      | .Clear _ => ((laterModels t seat toS toW clr cov L mw ms j).1, (clearStep t (laterModels t seat toS toW clr cov L mw ms j).2
          (L.getD j (.Receives, 0, 0, 0)).2.1 (L.getD j (.Receives, 0, 0, 0)).2.2.1 (cov (L.getD j (.Receives, 0, 0, 0)).2.2.2) clr).2)
      | _ => laterModels t seat toS toW clr cov L mw ms j := rfl
theorem laterModels_same {seat : Bool} {toS toW clr : List field.Fp} {cov : ℕ → List ℕ} {L : List LEntry} {mw ms : Prog}
    {j : ℕ} (h : (L.getD j (.Receives, 0, 0, 0)).1 = .Receives ∨ (L.getD j (.Receives, 0, 0, 0)).1 = .Bits ∨
      ∃ m, (L.getD j (.Receives, 0, 0, 0)).1 = .Mixed m) :
    laterModels t seat toS toW clr cov L mw ms (j + 1) = laterModels t seat toS toW clr cov L mw ms j := by
  rw [laterModels_succ]
  rcases h with h | h | ⟨m, h⟩ <;> rw [h]

theorem OutAt_congr {seat : Bool} {toS toW clr : List field.Fp} {flying L mw ms cc first j} {r r' : packed.program.Packed}
    (h : r'.outputs.val.getD (first + (L.getD j (.Receives, 0, 0, 0)).2.2.2) default =
      r.outputs.val.getD (first + (L.getD j (.Receives, 0, 0, 0)).2.2.2) default) :
    OutAt t seat toS toW clr flying L mw ms cc r' first j ↔ OutAt t seat toS toW clr flying L mw ms cc r first j := by
  unfold OutAt
  simp only [h]

theorem LInv.advance {seat : Bool} {toS toW clr : List field.Fp} {flying L first cc mw ms} {j : ℕ}
    {r r' : packed.program.Packed} (h : LInv t seat toS toW clr flying L first cc mw ms j r) (hj : j < L.length)
    (hdist : (L.map (·.2.2.2)).Nodup)
    (honceR : ∀ j' < L.length, (L.getD j' (.Receives, 0, 0, 0)).1 = .Roots → (L.getD j (.Receives, 0, 0, 0)).1 = .Roots → j' = j)
    (honceQ : ∀ j' < L.length, ∀ q, qOf (L.getD j' (.Receives, 0, 0, 0)).1 = some q →
      qOf (L.getD j (.Receives, 0, 0, 0)).1 = some q → j' = j)
    (hr : r' = { r with wide := r'.wide, summed := r'.summed, delta := r'.delta, outs := r'.outs, outputs := r'.outputs })
    (hw : Prog.Is r'.wide (laterModels t seat toS toW clr (covOf flying) L mw ms (j + 1)).1)
    (hs : Prog.Is r'.summed (laterModels t seat toS toW clr (covOf flying) L mw ms (j + 1)).2)
    (he : Ext r.wide r'.wide ∧ Ext r.summed r'.summed)
    (hd : ((L.getD j (.Receives, 0, 0, 0)).1 ≠ .Roots → r'.delta = r.delta) ∧
      ((L.getD j (.Receives, 0, 0, 0)).1 = .Roots → IsW r'.wide r'.delta
        (rootsStep seat (laterModels t seat toS toW clr (covOf flying) L mw ms j).1
          (L.getD j (.Receives, 0, 0, 0)).2.1 (L.getD j (.Receives, 0, 0, 0)).2.2.1 toS).1))
    (ho : r'.outs.val.length = r.outs.val.length ∧
      (∀ q, qOf (L.getD j (.Receives, 0, 0, 0)).1 ≠ some q → outW r' q = outW r q) ∧
      (∀ q, (L.getD j (.Receives, 0, 0, 0)).1 = .Kept q →
        IsW r'.summed (outW r' q.val) (keptStep t (laterModels t seat toS toW clr (covOf flying) L mw ms j).2
          (L.getD j (.Receives, 0, 0, 0)).2.1 (L.getD j (.Receives, 0, 0, 0)).2.2.1 (covOf flying (L.getD j (.Receives, 0, 0, 0)).2.2.2) toW).1) ∧
      (∀ q, (L.getD j (.Receives, 0, 0, 0)).1 = .Clear q →
        IsW r'.summed (outW r' q.val) (clearStep t (laterModels t seat toS toW clr (covOf flying) L mw ms j).2
          (L.getD j (.Receives, 0, 0, 0)).2.1 (L.getD j (.Receives, 0, 0, 0)).2.2.1 (covOf flying (L.getD j (.Receives, 0, 0, 0)).2.2.2) clr).1))
    (hp : r'.outputs.val.length = r.outputs.val.length ∧
      (∀ idx, first + (L.getD j (.Receives, 0, 0, 0)).2.2.2 ≠ idx → r'.outputs.val.getD idx default = r.outputs.val.getD idx default) ∧
      OutAt t seat toS toW clr flying L mw ms cc r' first j ∧
      ((∀ o ∈ r.outputs.val, OkP o) → ∀ o ∈ r'.outputs.val, OkP o))
    (hcl : r'.wide.claims = r.wide.claims ∧ r'.wide.received = r.wide.received) :
    LInv t seat toS toW clr flying L first cc mw ms (j + 1) r' := by
  have hne : ∀ j' < j, (L.getD j' (.Receives, 0, 0, 0)).2.2.2 ≠ (L.getD j (.Receives, 0, 0, 0)).2.2.2 := by
    intro j' hj' e
    have h1 : j' < L.length := by omega
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hj] at e
    have := (List.Nodup.getElem_inj_iff hdist (i := j') (j := j) (hi := by simp; omega) (hj := by simp; omega)).1
      (by simpa using e)
    omega
  have hrest : r' = { cc with wide := r'.wide, summed := r'.summed, delta := r'.delta, outs := r'.outs, outputs := r'.outputs } := by
    have e2 := h.rest
    rcases r with ⟨⟩; rcases r' with ⟨⟩
    simp only [packed.program.Packed.mk.injEq] at hr e2 ⊢
    simp_all
  refine ⟨hrest, hw, hs, ⟨h.ext.1.trans he.1, h.ext.2.trans he.2⟩, ⟨fun hall => ?_, fun j' hj' hR => ?_⟩,
    ⟨ho.1.trans h.outs.1, fun q hq => ?_, fun j' hj' q hq => ?_⟩, fun j' hj' q hq => ?_,
    ⟨hp.1.trans h.outputs.1, fun idx hidx => ?_, fun j' hj' => ?_⟩, fun hc => hp.2.2.2 (h.ok hc),
    hcl.1.trans h.claims.1, hcl.2.trans h.claims.2⟩
  · rw [hd.1 (hall j (by omega))]
    exact h.delta.1 fun j'' hj'' => hall j'' (by omega)
  · by_cases e : j' = j
    · subst e; exact hd.2 hR
    · have hnr : (L.getD j (.Receives, 0, 0, 0)).1 ≠ .Roots := fun hR' => e (honceR j' (by omega) hR hR')
      rw [hd.1 hnr]
      exact (h.delta.2 j' (by omega) hR).ext_of he.1.1 he.1.2.1
  · rw [ho.2.1 q (hq j (by omega))]
    exact h.outs.2.1 q fun j'' hj'' => hq j'' (by omega)
  · by_cases e : j' = j
    · subst e; exact ho.2.2.1 q hq
    · have hq' : qOf (L.getD j (.Receives, 0, 0, 0)).1 ≠ some q.val := fun hq' =>
        e (honceQ j' (by omega) q.val (by rw [hq]; rfl) hq')
      rw [ho.2.1 q.val hq']
      exact (h.outs.2.2 j' (by omega) q hq).ext_of he.2.1 he.2.2.1
  · by_cases e : j' = j
    · subst e; exact ho.2.2.2 q hq
    · have hq' : qOf (L.getD j (.Receives, 0, 0, 0)).1 ≠ some q.val := fun hq' =>
        e (honceQ j' (by omega) q.val (by rw [hq]; rfl) hq')
      rw [ho.2.1 q.val hq']
      exact (h.outsClear j' (by omega) q hq).ext_of he.2.1 he.2.2.1
  · rw [hp.2.1 idx (hidx j (by omega))]
    exact h.outputs.2.1 idx fun j'' hj'' => hidx j'' (by omega)
  · by_cases e : j' = j
    · subst e; exact hp.2.2.1
    · have hj'' : j' < j := by omega
      rw [OutAt_congr (hp.2.1 _ (fun e' => hne j' hj'' (by omega)))]
      exact h.outputs.2.2 j' hj''
theorem later_idx_ne {L : List LEntry} (hdist : (L.map (·.2.2.2)).Nodup) {j j' : ℕ} (hj : j < L.length) (hj' : j' < L.length)
    (hne : j' ≠ j) : (L.getD j' (.Receives, 0, 0, 0)).2.2.2 ≠ (L.getD j (.Receives, 0, 0, 0)).2.2.2 := by
  intro e
  rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj] at e
  exact hne ((List.Nodup.getElem_inj_iff hdist (i := j') (j := j) (hi := by simp; omega) (hj := by simp; omega)).1
    (by simpa using e))
theorem LInv.output_at {seat : Bool} {toS toW clr : List field.Fp} {flying L first cc mw ms} {j : ℕ}
    {r : packed.program.Packed} (h : LInv t seat toS toW clr flying L first cc mw ms j r) (hj : j < L.length)
    (hdist : (L.map (·.2.2.2)).Nodup) :
    r.outputs.val.getD (first + (L.getD j (.Receives, 0, 0, 0)).2.2.2) default =
      cc.outputs.val.getD (first + (L.getD j (.Receives, 0, 0, 0)).2.2.2) default :=
  h.outputs.2.1 _ fun j' hj' e => by
    have hne := later_idx_ne hdist hj (show j' < L.length by omega) (show j' ≠ j by omega)
    omega

theorem LInv.advance_out {seat : Bool} {toS toW clr : List field.Fp} {flying L first cc mw ms} {j : ℕ}
    {r r' : packed.program.Packed} (h : LInv t seat toS toW clr flying L first cc mw ms j r) (hj : j < L.length)
    (hdist : (L.map (·.2.2.2)).Nodup)
    (hkind : (L.getD j (.Receives, 0, 0, 0)).1 = .Receives ∨ (L.getD j (.Receives, 0, 0, 0)).1 = .Bits ∨
      ∃ m, (L.getD j (.Receives, 0, 0, 0)).1 = .Mixed m)
    (hr : r' = { r with outputs := r'.outputs })
    (hp : r'.outputs.val.length = r.outputs.val.length ∧
      (∀ idx, first + (L.getD j (.Receives, 0, 0, 0)).2.2.2 ≠ idx → r'.outputs.val.getD idx default = r.outputs.val.getD idx default) ∧
      OutAt t seat toS toW clr flying L mw ms cc r' first j ∧
      ((∀ o ∈ r.outputs.val, OkP o) → ∀ o ∈ r'.outputs.val, OkP o)) :
    LInv t seat toS toW clr flying L first cc mw ms (j + 1) r' := by
  have hnR : (L.getD j (.Receives, 0, 0, 0)).1 ≠ .Roots := by rcases hkind with e | e | ⟨m, e⟩ <;> rw [e] <;> simp
  have hnQ : qOf (L.getD j (.Receives, 0, 0, 0)).1 = none := by rcases hkind with e | e | ⟨m, e⟩ <;> rw [e] <;> rfl
  have hK : ∀ q, (L.getD j (.Receives, 0, 0, 0)).1 ≠ .Kept q := by
    intro q e'; rcases hkind with e | e | ⟨m, e⟩ <;> rw [e] at e' <;> cases e'
  have hC : ∀ q, (L.getD j (.Receives, 0, 0, 0)).1 ≠ .Clear q := by
    intro q e'; rcases hkind with e | e | ⟨m, e⟩ <;> rw [e] at e' <;> cases e'
  have hsame := laterModels_same (t := t) (seat := seat) (toS := toS) (toW := toW) (clr := clr) (cov := covOf flying)
    (L := L) (mw := mw) (ms := ms) hkind
  have hw' : r'.wide = r.wide := by rw [hr]
  have hs' : r'.summed = r.summed := by rw [hr]
  have hd' : r'.delta = r.delta := by rw [hr]
  have ho' : r'.outs = r.outs := by rw [hr]
  refine h.advance hj hdist (fun j' _ _ hR => absurd hR hnR) (fun j' _ q _ hq => by rw [hnQ] at hq; cases hq) ?_
    (by rw [hsame, hw']; exact h.wide) (by rw [hsame, hs']; exact h.summed) (by rw [hw', hs']; exact ⟨Ext.refl _, Ext.refl _⟩)
    ⟨fun _ => hd', fun hR => absurd hR hnR⟩
    ⟨by rw [ho'], fun q _ => by simp [outW, ho'], fun q hq => absurd hq (hK q), fun q hq => absurd hq (hC q)⟩ hp
    ⟨by rw [hw'], by rw [hw']⟩
  rw [hr]

theorem laterModels_wide (seat : Bool) (toS toW clr : List field.Fp) (cov : ℕ → List ℕ) (L : List LEntry) (mw ms : Prog)
    (j : ℕ) : (laterModels t seat toS toW clr cov L mw ms j).1.lists = mw.lists ∧
      mw.wires ≤ (laterModels t seat toS toW clr cov L mw ms j).1.wires ∧
      (laterModels t seat toS toW clr cov L mw ms j).1.follows = mw.follows := by
  induction j with
  | zero => simp [laterModels]
  | succ j ih =>
    rw [laterModels_succ]
    split
    · simp only [rootsStep, Prog.given, Prog.node]; exact ⟨ih.1, by omega, ih.2.2⟩
    · exact ih
    · exact ih
    · exact ih
theorem laterModels_made {seat : Bool} {toS toW clr : List field.Fp} {cov : ℕ → List ℕ} {L : List LEntry} {mw ms : Prog}
    {v : Wv} (h : mw.Made v) (j : ℕ) : (laterModels t seat toS toW clr cov L mw ms j).1.Made v := by
  obtain ⟨h1, h2, -⟩ := laterModels_wide (t := t) seat toS toW clr cov L mw ms j
  intro i hi
  rw [h1]; exact (h i hi).trans_le h2

theorem laterModels_noRoots {seat : Bool} {toS toW clr : List field.Fp} {cov : ℕ → List ℕ} {L : List LEntry} {mw ms : Prog}
    {j : ℕ} (h : ∀ j' < j, (L.getD j' (.Receives, 0, 0, 0)).1 ≠ .Roots) :
    (laterModels t seat toS toW clr cov L mw ms j).1 = mw := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [laterModels_succ]
    have hj := h j (by omega)
    have ih' := ih fun j' hj' => h j' (by omega)
    split
    · rename_i e; exact absurd e hj
    · exact ih'
    · exact ih'
    · exact ih'
theorem roots_le {L : List LEntry} {j : ℕ} (hj : j < L.length) (hR : (L.getD j (.Receives, 0, 0, 0)).1 = .Roots) :
    (L.getD j (.Receives, 0, 0, 0)).2.2.1 ≤ rootsCount L := by
  unfold rootsCount
  rw [List.getD_eq_getElem _ _ hj] at hR ⊢
  have hm : (match (L[j]).1 with | .Roots => L[j].2.2.1 | _ => 0) ∈
      L.map fun e => match e.1 with | .Roots => e.2.2.1 | _ => 0 := List.mem_map.2 ⟨L[j], List.getElem_mem hj, rfl⟩
  have := List.le_sum_of_mem hm
  rw [hR] at this
  exact this

theorem claims_of_forms {c c' : program.Program} (he : Ext c c')
    (hf : ∀ fs nl, Prog.FormsIs c fs nl → Prog.FormsIs c' fs nl) : c'.claims = c.claims ∧ c'.received = c.received := by
  obtain ⟨h1, h2⟩ := hf _ _ ⟨rfl, rfl⟩
  have hl := congrArg List.length h1
  simp only [List.length_map] at hl
  refine ⟨?_, UScalar.eq_of_val_eq h2⟩
  have e := (he.2.2.1.eq_of_length hl.symm).symm
  exact (alloc.vec.Vec.eq_iff _ _).2 e

abbrev LaSt := program.Program × program.Program × packed.program.Layout ×
  secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fq) ×
  secret.Secret (alloc.vec.Vec field.Fp) × Usize × Usize × alloc.vec.Vec U64 ×
  alloc.vec.Vec (Usize × Reveal × packed.program.Ends) × Usize ×
  alloc.vec.Vec (Usize × Reveal × packed.program.Ends) × Usize × alloc.vec.Vec Reveal ×
  secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fp) × program.Wires ×
  alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp) × alloc.vec.Vec program.Wires ×
  alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp) × alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp)) × Bool × Bool
def pkOfSt (x : LaSt) : packed.program.Packed := { wide := x.1, summed := x.2.1, layout := x.2.2.1, covers := x.2.2.2.1, kept_q := x.2.2.2.2.1, kept := x.2.2.2.2.2.1, zeros := x.2.2.2.2.2.2.1, ties := x.2.2.2.2.2.2.2.1, served := x.2.2.2.2.2.2.2.2.1, named := x.2.2.2.2.2.2.2.2.2.1, next := x.2.2.2.2.2.2.2.2.2.2.1, in_transit := x.2.2.2.2.2.2.2.2.2.2.2.1, places := x.2.2.2.2.2.2.2.2.2.2.2.2.1, reveals := x.2.2.2.2.2.2.2.2.2.2.2.2.2.1, given := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, given_kept := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, delta := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, clear := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, outs := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, reads := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, outputs := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, closed := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
def holdsOf (x : LaSt) : Bool := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end Refine.MoulinMajorityFull.Packed
