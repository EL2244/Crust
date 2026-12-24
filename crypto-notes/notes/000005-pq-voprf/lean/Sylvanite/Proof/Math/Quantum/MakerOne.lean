import Sylvanite.Proof.Math.Quantum.SeekFront
import Sylvanite.Proof.Math.Quantum.KeyStepDefs
/-! The reduction of a maker as a family on one key. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Seeding Bridge Function Sylvanite.Cost Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (d : (C.suite N).ServerKey) (J : Maker C N) {M' : Reg (Q₂ C N)} (F : Family C N (u + 1) M')

noncomputable def Maker.single : Family C N 1 M' := fun ks _ =>
  (key? ks 0).elim (pure false) fun k => J.among T d F k.1.1.pub

theorem Maker.sym_single (G k L) :
    ((((J.single T d F).after T d).restrict).sym k L).eval G = ((J.after T d F).sym k L).eval G := by
  have j := joined_joinTab (Z := C.seeding N) (Bq := Bytes) (A := Block) L.one k.pk k.π k.kid
  rw [Maker.after, TAfter.restrict_eval _ G k L _ j, TAfter.restrict_eval _ G k L _ j]
  congr 1; funext s
  refine out_congr_eval fun H => ?_
  have aw : TAfter.withSym (Z := C.seeding N) (A := Block)
      (fun k => (into C N).exp (J.among T d F k)) G k = ((into C N).exp (J.among T d F k)).with G := by
    simp only [TAfter.withSym, Exp.with]
    congr 2; funext x; cases x <;> rfl
  erw [aw, after_with, eval_den, eval_den, Into.evalAt_exp, Into.evalAt_exp, Quantum.evalAt_among]
  rw [show PMF.uniformOfFintype (Fin (0 + 1)) = PMF.pure 0 from by
    ext x; simp [Fin.fin_one_eq_zero x], PMF.pure_bind]
  exact PMF.pure_bind ..

theorem Maker.matches_single {G c} (h : Matches (Z := C.seeding N) G (J.after T d F) c) :
    Matches (Z := C.seeding N) G ((J.single T d F).after T d).restrict c := fun k L e =>
  (After.eval_sym _ G k L).symm.trans ((J.sym_single T d F G k L).trans
    ((After.eval_sym _ G k L).trans (h k L e)))

theorem Maker.realizes_single {ρ E Y c pub run} {F : Log _ T.β.SideR → Family C N (u + 1) M'}
    (h : (T.thin ρ E Y c pub).Realizes (fun L => J.after T d (F L)) run) :
    (T.thin ρ E Y c pub).Realizes (fun L => ((J.single T d (F L)).after T d).restrict) run :=
  let ⟨D, a, b⟩ := h; ⟨D, fun G L => J.matches_single T d _ (a G L), b⟩

end Sylvanite.Final.QPrf
