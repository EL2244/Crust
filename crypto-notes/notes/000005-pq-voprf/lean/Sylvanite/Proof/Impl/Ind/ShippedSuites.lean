import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Impl.Ind.ShippedShips
import Sylvanite.Proof.Impl.Ind.ShippedCode
import Sylvanite.Proof.Impl.Ind.ShippedTie
import Sylvanite.Proof.Impl.Ind.ShippedStops
import Sylvanite.Proof.Impl.Ind.ShippedCounts
import Sylvanite.Proof.Impl.Ind.ShippedLift
import Sylvanite.Proof.Impl.Ind.ShippedExchange
import Sylvanite.Proof.Leak.Final.IndSuites
import Sylvanite.Proof.Math.Final.CoresLower
import Sylvanite.Proof.Impl.Tokens.EngineSuites
import Sylvanite.Proof.Math.Tokens.SuiteLaws
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
import Sylvanite.Spec.Lemmas.Eqns.Spec.Encode
/-! The hypotheses of Proof/Impl/Ind/ShippedShips.lean for each scheme. -/
open Aeneas Aeneas.Std ENNReal sylvanite_core
namespace Sylvanite.Ind.Shipped
open Final Suites Consts Impl Impl.Code Impl.Tok Impl.Tok.Engine Headline
set_option maxRecDepth 8000

theorem led {Q R Leak} (short : Bytes → Comp Q R (Option Bytes)) : Led (Leak := Leak) short :=
  fun _ _ _ _ _ _ _ o e r s v l hM => follows ⟨r, e, o.limit, o.burst, o.period, s, v, l⟩ hM

theorem parts {Q R Leak} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (short : Bytes → Comp Q R (Option Bytes))
    {S : Scheme Q R Leak} (X : S.ClientSim) : Parts short X where
  cost _ _ _ _ _ _ _ _ _ _ _ _ c a b d h := play_cost _ _ _ _ c a b d (by
    rintro (⟨_, _ | _ | ⟨_, x, _⟩ | _ | _ | _⟩ | _ | (_ | _) | _) <;> try exact le_rfl
    cases x <;> exact le_rfl) h
  halts _ _ _ _ u w W _ _ h := play_halts_of (w := w) (W := W) (fun n i z => by
    by_cases a : u ≤ n
    · simp [outside, a] at z
    · exact ⟨not_le.1 a, by rintro t rfl; by_contra c; simp only [outside, if_neg a] at z; exact one_ne_zero ((if_neg c).symm.trans z)⟩) h
  kept _ _ _ _ _ A _ p h k := ideal_kept h (fun x => x) p k A
  hidden _ _ _ := private_holds ..
  re _ _ _ _ _ _ _ _ := play_re ..

theorem pins_of {Q R Leak n} {S : Scheme Q R Leak} (l : Tok.Laws S n) (H) : Pinning S H := ⟨l.validate H, l.stored H⟩

protected theorem _root_.Sylvanite.SuiteId.shippedPoints (s : SuiteId) : Points s.D s.rust.id where
  parts := parts _ _
  led := led _
  runs O h := (s.served s.D.Good false O).elim fun ρ _ => ⟨ρ⟩
  short O h pk ref key v := (s.served s.D.Good false O).elim fun _ x => (x.1 pk ref key v).imp fun _ y =>
    ⟨y.1, (((s.clientLaws.reads' O).shorten _).trans ((s.clientLaws.reads O).shorten _).symm).trans y.2⟩
  refines O h := by exact @SuiteId.code O h s s.D.Good
  pins := pins_of (Tok.Laws.mapLeak (show Tok.Laws s.D.spec (2 ^ 31) from Tok.plain_laws (T := s.setting) s.clientLaws) _)
  cost := (s.lazy_costs _).shorten
  known := by cases s <;> decide +kernel

end Sylvanite.Ind.Shipped
