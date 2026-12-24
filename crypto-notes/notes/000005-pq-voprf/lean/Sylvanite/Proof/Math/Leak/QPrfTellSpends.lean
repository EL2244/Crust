import Sylvanite.Proof.Math.Leak.QPrfTellIdeal
import Sylvanite.Spec.Math.Leak.QPrfTell
import Sylvanite.Proof.Math.Leak.QPrfDefs
import Sylvanite.Proof.Math.Leak.Laws
import Sylvanite.Proof.Math.Quantum.PrfSpends
/-! What the simulator with the leakage of the code spends. -/
namespace Sylvanite.Final
open Quantum Scheme
open Sylvanite.Comp hiding pure

theorem Retell.thrifty {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak Leak' : Type} {M : Reg Q}
    (ρ : Retell Q R Leak Leak') {X : QSim R R' M Leak} {a n} (h : X.Thrifty a n) {w : Q → ℕ}
    (hw : ∀ q s, (X.call (.inl q) s).Cost (wSpent R') (w q)) (hl : ∀ r t m, (ρ.look r t m).Cost w 0) :
    (ρ.sim X).Thrifty a n where
  wake _ := (h.wake _).map _
  query _ _ := (h.query ..).map _
  call q s := by
    rcases q with q | q
    · exact (Cost.sim h.call ((Cost.ask (w := wThrift n) _).map _) _).map _
    refine (Cost.sim (w := Sum.elim w fun q => wThrift (Q := Q) n (.inr q))
      (by rintro (q | q) s; exacts [hw q s, h.call _ s]) ?_ _).map _
    cases q
    case permit =>
      exact Cost.bind (m := 0) (Cost.subst (fun q => Cost.ask (Sum.inl q)) (ρ.cost_looked hl ..))
        fun _ => (Cost.ask _).map _
    all_goals exact (Cost.ask _).map _

namespace QPrfL
open Suite Suite.QPrf QPrf ProofSys.QExt Leak
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  {X : QExtractor C N u} {V : Par C N u} {Rel dl cm} (hS : X.Sound Rel dl cm)

/-- Zero on the tag hash. -/
def wTagZ : (C.seeding N).Q → ℕ | .inl (.inl (.ht ..)) => 0 | _ => 1
def wTag : TQ C N → ℕ := Sum.elim (fun _ => 1) wTagZ
theorem afterTag_free (r t n l) : (afterTag T.W r t n l).Cost wTag 0 := by
  unfold afterTag; split
  exacts [(Cost.liftR (Cost.ask (w := wTagZ) _)).map _, .pure ..]

end QPrfL
end Sylvanite.Final
