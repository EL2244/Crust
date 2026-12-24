import Sylvanite.Spec.Traced.Final.QRedClaims
import Sylvanite.Proof.Leak.Final.QClaims
import Sylvanite.Proof.Leak.Final.Most
import Sylvanite.Proof.Math.Leak.QExtraRed
/-! The claims for the traced API with reductions on lists (Spec/Leak/QExtraRed.lean). -/
open Aeneas Aeneas.Std sylvanite_core ENNReal
namespace Sylvanite.Impl.Code
open Final Bridge Leak Nizk Quantum Scheme Seeding QPrf
variable [Leak.Dict] {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {cl : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes cl k)) (cx : params_ctx.Ctx)
  (lo hi c : ℕ) (n : Numbers) (M : Reg Final.Bytes) (s : Count → ℕ) (U : Thin C (proofs C.hashes cl k))

theorem qbriskT {red} (h : U.Brisk (M := M) id red) : QBriskT cx lo hi c M U P red := fun _ _ n u a x y z k =>
  h _ (n.told c) u (within_srv (completesIn ..).cost a) x y z k

theorem qaddsT (P : Params) : QAddsT cx lo hi c M P := fun _ =>
  (completesIn ..).telling (completeIn_short _ _ _ _ _ _) M

theorem spares {cx} (h : Leak.Checked cx) (P lo hi c m) : Spares (completeIn cx P lo hi c m) :=
  ⟨completeIn_kinds h QPrfL.ofClient_le (fun _ _ _ => (mul_one _).ge)
      (.inr (.inr ⟨le_rfl, fun _ x => if_neg (by omega)⟩)) P lo hi c m,
    completeIn_kinds h QPrfL.ofQuery_le (fun _ _ _ => (mul_one _).ge)
      (.inr (.inl ⟨le_rfl, fun _ x y => if_neg (by omega)⟩)) P lo hi c m⟩

variable {D cx lo hi c n M U} (r : TracedRefines D cx lo hi c) (hc : Leak.Checked cx) (l : 2 ^ 18 ≤ c)
include r hc l

theorem qseekT {κ₁ κ₂ omu one}
    (a : U.UnforgeableAllH κ₁ κ₂ (D.specL.play D.good (Qrom M)) D.specL n omu)
    (b : U.GuessingOneH κ₁ κ₂ (D.specL.play D.good (Qrom M)) n one) :
    QSeekT D cx lo hi c n M (Count.heardAt c) U κ₁ κ₂ omu one := fun m => by
  rw [qtracedPlay, qplayMean_eq (r m)]
  exact ⟨a.addLeak (completesIn ..) (spares hc ..) l, b.addLeak (completesIn ..) (spares hc ..) l⟩

theorem qstopT {T π κ₁ κ₂ J prf pw Y} (hY : ∀ u V, QSim.Steady (Y u V))
    (a : U.PseudorandomH T π κ₁ κ₂ J (D.specL.play D.good (Qrom M)) D.specL n prf Y)
    (b : U.GuessingH T π κ₁ κ₂ J (D.specL.play D.good (Qrom M)) n pw) :
    QStopT D cx lo hi c n M (Count.heardAt c) U T π κ₁ κ₂ J prf pw Y := fun m => by
  rw [qtracedPlay, qplayMean_eq (r m)]
  exact ⟨a.addLeak (completesIn ..) (spares hc ..) l (completeIn_short _ _ _ _ _ _) (completeIn_aimless hc.tame _ _ _ _ _) hY,
    b.addLeak (completesIn ..) (spares hc ..) l (completeIn_aimless hc.tame _ _ _ _ _)⟩

end Sylvanite.Impl.Code
