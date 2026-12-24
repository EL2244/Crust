import LedgerRules.EitherVersionCredit
import LedgerRules.StaticMemoOneReading
/-! One reading an output, on calls named by a program, over versions of either kind. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.PD
open List Safe PS
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par)
/-- the r that the trial unmasks -/
def rIn (X : PD W) (ik ad : W) (e : List W) (g : Got W) : W :=
  X.s.rOf o (X.ks o (X.raw (X.sd o ik) ad (X.ct o e)).2 ad g.j (X.ek o ik g.j) (X.s.ct e)) (g.nt.cm o) e
/-- records with their r and hr; Sent is the stock memo's (no index is served) -/
def rds (V : Vs W) (ik : W) (pkOf : Nat → W → Option W) (vr : W) (b : Body W) : List (Got W × W × W) := match V with
  | .inl X => X.rds o P ik pkOf vr b
  | .inr X => (X.s.parse o b.memo).toList.flatMap (·.2.filterMap fun e => (X.recv o P ik pkOf (X.lab o b.toHd) b.pairs e).map fun g =>
      (g, rIn o X ik (X.lab o b.toHd) e g, hr o (X.s.tau o ik g.j g.nt.pk :: X.ek o ik g.j) g.nt.pk)) ++ X.s.rds o P ik (fun _ _ => none) vr b
def rdC (V : Vs W) (ik : W) (pkOf : Nat → W → Option W) (vr : W) (b : Body W) : List (Safe.Call W) := (rds o P V ik pkOf vr b).flatMap fun t => gotC o V.s t.1 t.2.1 t.2.2
variable {o P} (on : ∀ c, P.off c = false)
include on
theorem rds_opens {V : Vs W} {ik pkOf vr b g} (h : g ∈ V.incoming o P ik pkOf b ∨ g ∈ V.s.sent o P vr b) :
    ∃ t ∈ rds o P V ik pkOf vr b, t.1 = g ∧ Opens o V.s b.pairs g t.2.1 t.2.2 := by
  obtain X | X := V
  · exact PS.rds_opens on h
  obtain h | h := h
  · simp only [Vs.incoming, incoming, mem_eraseDups, mem_flatMap, mem_filterMap] at h
    obtain ⟨m, a, e, c, h⟩ := h
    refine ⟨_, mem_append_left _ (mem_flatMap.2 ⟨m, a, mem_filterMap.2 ⟨e, c, by rw [h]; rfl⟩⟩), rfl, ?_⟩
    simp only [recv, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or, beq_iff_eq, Bool.and_eq_true] at h
    obtain ⟨⟨j, u⟩, d, _, _, h⟩ := h
    obtain ⟨x, _, w⟩ := fin_some on h
    obtain rfl : g.j = j := x
    dsimp only [rIn]; rw [((dec_iff on).1 d).1]; exact w
  · exact let ⟨t, m, e⟩ := PS.rds_opens (ik := ik) (pkOf := fun _ _ => none) on (.inr h); ⟨t, mem_append_right _ m, e⟩
/-- any keys, versions and bodies -/
theorem once {D} {V V' : Vs W} {ik pkOf vr b g ik' pkOf' vr' b' g'} (c : NC o.H (zero o) D) (num : Safe.NumInj o) (k : rdC o P V ik pkOf vr b ⊆ D)
    (k' : rdC o P V' ik' pkOf' vr' b' ⊆ D) (h : g ∈ V.incoming o P ik pkOf b ∨ g ∈ V.s.sent o P vr b)
    (h' : g' ∈ V'.incoming o P ik' pkOf' b' ∨ g' ∈ V'.s.sent o P vr' b') (e : g.nt.cm o = g'.nt.cm o) : g = g' ∧ V.s.par o = V'.s.par o := by
  obtain ⟨t, m, rfl, a⟩ := rds_opens on h; obtain ⟨t', m', rfl, a'⟩ := rds_opens on h'
  exact (one_reading c num a a' (fun _ q => k (mem_flatMap.2 ⟨t, m, q⟩)) (fun _ q => k' (mem_flatMap.2 ⟨t', m', q⟩)) e).imp_right (·.2.2)
end LedgerRules.ChainCircuits.PD
#print axioms LedgerRules.ChainCircuits.PD.once
