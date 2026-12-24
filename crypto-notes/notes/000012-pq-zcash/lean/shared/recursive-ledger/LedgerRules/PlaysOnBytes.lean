import LedgerRules.ByteMachineImage
import LedgerRules.CoreWalletStrangers
import LedgerRules.ByteWordMachine
/-! Plays on terms run on bytes; the premise Hom of the end theorem. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Law.MachineLibrary
open LedgerRules.Criterion
/-- the machine that lets anyone write any word -/
@[reducible] def opn {W} (E : Env W) : Env W := { E with knows := fun _ _ => true }
/-- the design is a program over Ops -/
def Prog (D : Design) : Prop := ∀ S : Src, ∃ _ : CM (D Term S.o) fun t => D t.W t.o, Laws (D Term S.o)
variable {D : Design} {accts : List Acct} {roles : List Role}
/-- no honest stranger was stopped for want of words -/
def Open (p : Play D accts roles) : Prop := run (opn (symEnv accts roles p.lt)) (World.start _) p.ms = some p.w
theorem em (lt) : letI : Src := ⟨symOps lt⟩; EM (opn (symEnv accts roles lt)) fun t => envB accts roles t.o t.f :=
  let _ : Src := ⟨symOps lt⟩
  ⟨.rfl, .rfl, .rfl, .rfl, .cst, .cst, .cst, ProgramTerms.LedgerRules.Ops.lt, ProgramTerms.LedgerRules.Ops.H (xs := [_])⟩
/-- IMAGE. One finite list of pairs of terms serves every word type, hash and coding. -/
theorem image (h : Prog D) (p : Play D accts roles) (o : Open p) : letI : Src := ⟨symOps p.lt⟩; Box fun t => ∃ ms u, run (envB accts roles t.o t.f) (World.start (D t.W t.o)) ms = some u ∧
    u.ev = p.w.ev ∧ ms.map Move.disk = p.ms.map Move.disk ∧ ms.map Move.input = (p.ms.map Move.input).map (dmap t.f) ∧
    u.view.map (·.wire t.o.lt) = (p.w.view.map (·.wire p.lt)).map (dmap t.f) := by
  obtain ⟨lt, _, ms, w, _⟩ := p; let S : Src := ⟨symOps lt⟩
  obtain ⟨_, _⟩ := h S; have := em (accts := accts) (roles := roles) lt
  revert ms w; show ∀ (ms : List (Move (D Term S.o))) (w : World (D Term S.o)), _; intro ms w _ o
  have a : R (run (opn (symEnv accts roles lt)) (World.start (D Term S.o)) ms) fun t => run (envB accts roles t.o t.f) (World.start (D t.W t.o)) (mp t ms) := by par
  have b : R (ms.map Move.disk, ms.map Move.input, w.view.map (·.wire S.o.lt)) fun t =>
    ((mp t ms).map Move.disk, (mp t ms).map Move.input, (mp t w).view.map (·.wire t.o.lt)) := by par
  exact (Box.and a b).mono fun t z => ⟨mp t ms, mp t w, z.1.trans (congrArg (mp t) o), rfl, (congrArg (·.1) z.2).trans (Cst.eq t _), congrArg (·.2.1) z.2, congrArg (·.2.2) z.2⟩
/-- every step, refusals too -/
theorem step_image [S : Src] {c c'} [CM c c'] [Laws c] {E E'} [EM E E'] (w : World c) (m) :
    Box fun t => (step (E' t) (mp t w) (mp t m)).isSome = (step E w m).isSome := by show R (step E w m).isSome _; par
open ChainCircuits in
theorem progs {Z : Par} (hv : Z.vt = .empty) (two Kc) : Prog (design Z two Kc) ∧ Prog (designS Z two Kc) ∧ (∀ em, Prog (designV Z two Kc em)) ∧
    ∀ em cap, Prog (node Z (hGap Z two Kc) em cap) :=
  have : Emp Z := ⟨hv⟩; ⟨fun _ => ⟨_, lawsK⟩, fun _ => ⟨_, lawsS⟩, fun _ _ => ⟨_, lawsV⟩, fun _ _ _ => ⟨_, lawsN⟩⟩
#print axioms image
#print axioms progs
end LedgerRules.Law.MachineLibrary
