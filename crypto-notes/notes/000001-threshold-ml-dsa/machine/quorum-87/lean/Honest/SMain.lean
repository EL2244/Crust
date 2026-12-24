import Honest.SRun
/-! The engine is done. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {C : Crew}
/-- The coordinator keeps rid. -/
theorem rid_keep (g : C.Good o U) (m : Nat) : (session o U C (m + 1)).rs.rid = C.rid o U := by
  induction m with
  | zero => exact first_rid g
  | succ m ih =>
    have : (session o U C (m + 1 + 1)).rs =
        (coordinator o U C.hd C.name C.salt (m + 1 + 1) (session o U C (m + 1)).rs fun i => outOf ((session o U C (m + 1)).out i)).1 := rfl
    rw [this, coordinator, if_neg (by omega), coordinatorLater_eq]
    exact ih
theorem inner_pos (R : Par) : 0 < inner R := by unfold inner; split <;> omega
/-- **The engine is done**, if its replies pass. -/
theorem engine_done (g : C.Good o U) (wd : C.hd.kind = .batch → (U.par C.hd).WordP 1 ((C.side o U).wd 1))
    (ps : C.Passes o U) : Done o U C := by
  have pa : ∀ r, C.PassAt o U r := fun r i hi hr => ps r i hi hr
  have all : ∀ r, r < inner (U.par C.hd) → Follows o U C r := fun r => by
    induction r with
    | zero => exact fun _ => follows_zero g wd
    | succ r ih => exact fun h => follows_succ g wd (pa r) h (ih (by omega))
  have := inner_pos (U.par C.hd)
  exact done_of g (pa (inner (U.par C.hd) - 1)) (by omega) (all _ (by omega))
/-- The three kinds, from the premises of Stmt. -/
theorem done_keygen (e : TrueK) (g : C.Good o U) (hk : C.hd.kind = .keygen) (h : ¬ FewK (U.par C.hd) (C.lanes o U)) :
    Done o U C ∧ OutK (U.par C.hd) (C.mat o) (C.om o U) (C.key o U) (C.side o U) (keyK (U.par C.hd) (C.lanes o U)) :=
  have x := e (U.par C.hd) (C.mat o) (C.om o U) (C.key o U) (C.side o U) g.sound.1 hk h
  ⟨engine_done g (fun hb => by rw [hk] at hb; cases hb) x.1, x.2⟩
theorem done_batch (e : TrueP) (g : C.Good o U) (hk : C.hd.kind = .batch)
    (hw : (Hon.side o U C.hd C.salt (C.rid o U)).wd 1 ≠ .none) (h : ¬ FewP (U.par C.hd) (C.lanes o U)) :
    Done o U C ∧ ∃ d, OutB (U.par C.hd) (C.mat o) (C.om o U) (C.key o U) (C.side o U) d ∧
      Drawn (U.par C.hd) (C.lanes o U) (C.play o U 17).cs d :=
  have w := draw_ok g hk hw
  have x := e (U.par C.hd) (C.mat o) (C.om o U) (C.key o U) (C.side o U) g.sound.1 hk w.1 w.2 h
  ⟨engine_done g (fun _ => w.2) x.1, x.2⟩
theorem done_reshare (e : EngR) (g : C.Good o U) (hk : C.hd.kind = .reshare) {κ : Sec} (hl : ∀ i ∈ (U.par C.hd).S, (C.key o U i).Len (3968, 1792))
    (hf : FitS (U.par C.hd).f (U.par C.hd).S (fun i => (C.key o U i).sec) κ) : Done o U C ∧ FitS (U.par C.hd).f' (U.par C.hd).N
      (fun j => (E2E.stored .reshare (shr (U.par C.hd) (C.mat o) (C.om o U) (C.key o U) (C.side o U) j) ((C.play o U 5).cs.getD 2 .nil).sum).sec) κ :=
  have x := e (U.par C.hd) (C.mat o) (C.om o U) (C.key o U) (C.side o U) κ g.sound.1 hk hl hf
  ⟨engine_done g (fun hb => by rw [hk] at hb; cases hb) x.1, x.2⟩
end
end Threshold.Moulin.Hon
