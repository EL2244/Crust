import LedgerRules.StaticMemoBinding
/-! One reading an output, on calls named by a program: what Scan's trials and Sent list for one cm is one record. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.PS
open List Safe
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (X : PS W)
/-- the r that a trial unmasks -/
def rIn (ik : W) (e : List W) (i : Nat) (g : Got W) : W := let s := X.dk o ik i
  X.rOf o (pad o 5 0 [X.dec s (X.ct e), o.H DomainTagNumber.se (X.ek s), o.H DomainTagNumber.sc (X.ct e)]) (g.nt.cm o) e
/-- records with their r and hr: receipts under (ik, pkOf), then Sent under vr -/
def rds (ik : W) (pkOf : Nat → W → Option W) (vr : W) (b : Body W) : List (Got W × W × W) := let k := X.key o vr 1 0
  (X.parse o b.memo).toList.flatMap (·.2.flatMap fun e =>
    (range X.g).filterMap (fun i => (X.recv o P ik pkOf b.pairs e i).map fun g => (g, X.rIn o ik e i g, hr o (X.tau o ik g.j g.nt.pk :: X.ek (X.dk o ik i)) g.nt.pk)) ++
    (X.out o P k b.pairs e).toList.map fun g => (g, (X.told o k (g.nt.cm o) e).1, (X.told o k (g.nt.cm o) e).2.2))
def rdC (ik : W) (pkOf : Nat → W → Option W) (vr : W) (b : Body W) : List (Call W) := (X.rds o P ik pkOf vr b).flatMap fun t => gotC o X t.1 t.2.1 t.2.2
variable {o P X} (on : ∀ c, P.off c = false)
include on
theorem rds_opens {ik pkOf vr b g} (h : g ∈ X.incoming o P ik pkOf b ∨ g ∈ X.sent o P vr b) :
    ∃ t ∈ X.rds o P ik pkOf vr b, t.1 = g ∧ Opens o X b.pairs g t.2.1 t.2.2 := by
  simp only [incoming, sent, mem_eraseDups, mem_flatMap, mem_filterMap] at h
  obtain ⟨m, a, e, c, i, d, h⟩ | ⟨m, a, e, c, h⟩ := h
  · refine ⟨_, mem_flatMap.2 ⟨m, a, mem_flatMap.2 ⟨e, c, mem_append_left _ (mem_filterMap.2 ⟨i, d, by rw [h]; rfl⟩)⟩⟩, rfl, ?_⟩
    simp only [recv, on, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.false_or, beq_iff_eq, Bool.and_eq_true] at h
    obtain ⟨_, _, h⟩ := h
    exact (fin_some on h).2.2
  · refine ⟨_, mem_flatMap.2 ⟨m, a, mem_flatMap.2 ⟨e, c, mem_append_right _ (mem_map_of_mem (Option.mem_toList.2 h))⟩⟩, rfl, ?_⟩
    exact (out_some on h).2
/-- any keys, versions and bodies -/
theorem once {D X' ik pkOf vr b g ik' pkOf' vr' b' g'} (c : NC o.H (zero o) D) (num : NumInj o) (k : X.rdC o P ik pkOf vr b ⊆ D)
    (k' : rdC o P X' ik' pkOf' vr' b' ⊆ D) (h : g ∈ X.incoming o P ik pkOf b ∨ g ∈ X.sent o P vr b)
    (h' : g' ∈ incoming o P X' ik' pkOf' b' ∨ g' ∈ sent o P X' vr' b') (e : g.nt.cm o = g'.nt.cm o) : g = g' := by
  obtain ⟨t, m, rfl, a⟩ := rds_opens on h; obtain ⟨t', m', rfl, a'⟩ := rds_opens on h'
  exact (one_reading c num a a' (fun _ q => k (mem_flatMap.2 ⟨t, m, q⟩)) (fun _ q => k' (mem_flatMap.2 ⟨t', m', q⟩)) e).1
end LedgerRules.ChainCircuits.PS
#print axioms LedgerRules.ChainCircuits.PS.once
