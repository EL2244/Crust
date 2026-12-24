import Sylvanite.Proof.Math.Uc.QMixFinal
import Sylvanite.Proof.Math.Uc.QMixPeel
import Sylvanite.Proof.Math.Uc.QMixEmpty
import Sylvanite.Proof.Math.Uc.QMixLazy
import Sylvanite.Proof.Math.Quantum.PrfSpends
import Sylvanite.Proof.Math.Uc.InstSuites
/-! The empty POPRF simulator is `Fitted`, and the costs of dummy sessions and of their test in the lazy scheme. -/
namespace Sylvanite.Final.Uc
open Quantum Mix Wrap Bridge Nizk QF
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {T : Final.Setting C (Nz C c k)} {M : Reg Bytes}

theorem emptySim_fitted : Fitted T (QPrf.emptySim T M ℕ) :=
  ⟨⟨_, _, ⟨QPrf.emptySim_passes T M ℕ⟩⟩, ⟨_, QPrf.emptySim_tame T M ℕ⟩, fun _ => .pure rfl,
    fun _ => ⟨fun _ => True, trivial, fun _ _ => .pure _ ⟨trivial, nofun⟩⟩⟩

theorem Std.front (s : Std T) (ok : c.Ok) :
    FrontCosts (Dum T (lazyRead T.β) (twoCode ok C.hashes)) (2 ^ 30) (2 ^ 38) 32 := by
  have a := lazy_costs_le s.sizes (h := T.fits) (f := s.fits) T.W T.Good
  have b := dummyStart_cost ok T.fits s.fits s.sizes T.W
  rw [← s.β] at a b
  exact dummy_front T a.validate a.stored b a.finish

theorem Std.test_cost (s : Std T) (ck t xs) :
    ((testStart T.W T.Good ck t xs).subst (lazyRead T.β)).QBound (P.e * 64 + 1 + P.nMain) := by
  have p := lazy_prices T.fits s.fits
  rw [← s.β] at p
  unfold testStart; split
  swap; · exact .pure _ _
  refine asks_liftR (asks_lift ?_)
  unfold unfit; split_ifs
  swap; · exact .pure ..
  refine .bind (m := P.nMain * 1) (p.hHt ..) (fun r => ?_) (by simp)
  split
  exacts [.bind (m := 0) (.forFin fun _ => (p.hH1 ..).map _) (fun _ => .pure ..) le_rfl, .pure ..]

end Sylvanite.Final.Uc
