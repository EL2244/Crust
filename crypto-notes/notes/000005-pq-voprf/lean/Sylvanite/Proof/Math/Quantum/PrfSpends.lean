import Sylvanite.Proof.Math.Uc.QMixPass
import Sylvanite.Spec.Math.Quantum.PrfSimDefs
import Sylvanite.Proof.Math.Quantum.PrfGateDefs
import Sylvanite.Proof.Math.Quantum.PrfVal
import Sylvanite.Proof.Math.Quantum.PhysAlg
import Sylvanite.Proof.Math.Quantum.PrfServer
import Sylvanite.Spec.Math.Quantum.PrfTop
import Sylvanite.Proof.Math.Quantum.PrfExtCost
import Sylvanite.Proof.Math.Quantum.PrfOuterClosed
import Sylvanite.Spec.Final.QClaimsPrf
/-!
What a simulator extended by the scheme's front spends: the extension of a `Thrifty` simulator spends within the given
bounds, and `mapLeak` keeps the spending.
-/
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum
open Sylvanite.Comp hiding pure

namespace Final
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} {M : Reg Q}

/-- One for a hash call, `n` for a response. -/
def wThrift (n : ℕ) : Q ⊕ SimQ → ℕ
  | .inl _ => 1
  | .inr (.respond ..) => n
  | _ => 0

structure QSim.Thrifty (X : QSim R R' M Leak) (a n : ℕ) : Prop where
  wake : ∀ s, (X.wake s).Cost (wSpent R') 0
  query : ∀ q s, (X.query q s).Cost (wSpent R') a
  call : ∀ q s, (X.call q s).Cost (wSpent R') (wThrift n q)

namespace Scheme
variable {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {E : S.Echo X}
  {cKey cLoad cBlind cEval cFin cVal cReply cAgain cVerdict n : ℕ}

theorem thrift_boot (u mo) : (boot u mo : Front R Leak _).Cost (wThrift n) 0 := by
  cases mo with
  | some => exact .pure ..
  | none =>
    induction u with
    | zero => exact .pure ..
    | succ u ih => exact Cost.bind (m := 0) ih fun _ => (Cost.ask _).map _

theorem thrift_front (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal)
    (hP : PublicCosts L E cReply cAgain cVerdict) {c} (h₁ : n ≤ c) (h₂ : cVerdict ≤ c)
    (h₃ : cLoad + cBlind + cReply + (cAgain + cFin) ≤ c) (made q s) :
    (S.front L X E made (.inr q) s).Cost (wThrift n) c := by
  have hs : ∀ {γ} {p : Comp Q R γ} {m}, p.QBound m → (hashed p : Front R Leak γ).Cost (wThrift n) m :=
    fun h => Cost.subst (fun q => Cost.ask (w := wThrift n) (Sum.inl q)) h
  have inn : ∀ q, (inner q : Front R Leak _).Cost (wThrift n) c := fun q =>
    (Cost.ask (w := wThrift n) _).mono (by cases q <;> simp [wThrift, h₁])
  have pm : ∀ i t l, (permits i t l : Front R Leak _).Cost (wThrift n) 0 := fun i t l => by
    induction l with
    | nil => exact .pure ..
    | cons m l ih => exact Cost.bind (m := 0) (Cost.ask _) fun _ => ih.map _
  cases q <;> simp only [front]
  case key => exact .pure ..
  case corrupt => split; exacts [(inn _).map _, .pure ..]
  case respond => cases s.2; exacts [(inn _).map _, .pure ..]
  case start =>
    refine (hs (Cost.map ?_ _)).map _
    rcases s.1.key _ with _ | k
    exacts [.pure .., (cost_slimRequest hC hP ..).mono (by omega)]
  case finish =>
    refine (hs ?_).map _
    unfold slimFinish; split
    exacts [((hC.finish ..).map _).mono (by omega), .pure ..]
  all_goals rcases s.1.key _ with _ | k <;> try exact .pure ..
  case upkeep.some => exact (inn _).map _
  case permit.some => exact (inn _).map _
  case accept.some i t req =>
    dsimp only [Option.elim]
    rcases s.1.replies.lookup _ with _ | r
    exacts [(inn _).map _, ((hs (hP.again ..)).map _).mono (by omega)]
  case verdict.some => exact ((hs (hP.verdict ..)).map _).mono h₂
  case session.some i t lens =>
    refine (hs ?_).bind' (m := 0) ?_ h₃
    · refine (cost_slimRequest hC hP ..).bind (m := cAgain + cFin) ?_
      rintro ⟨⟨l, _ | ⟨req, st, resp⟩⟩, s⟩
      · exact .pure ..
      refine (hP.again ..).bind ?_
      rintro ⟨l, _ | resp⟩
      · exact .pure ..
      exact (hC.finish ..).bind (m := 0) fun _ => .pure ..
    rintro ⟨⟨l, req, resp, ok⟩, s⟩
    dsimp only; split
    exacts [.pure .., (pm ..).map _]

theorem spends_extend {X₀ : QSim R R' M Leak} {a} (h : X₀.Thrifty a n) (ha : 1 ≤ a)
    (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (hP : PublicCosts L E cReply cAgain cVerdict)
    {c} (h₁ : n ≤ c) (h₂ : cVerdict ≤ c) (h₃ : cLoad + cBlind + cReply + (cAgain + cFin) ≤ c) (u) :
    (S.extend L X E u X₀).Spends a c where
  wake _ := (Cost.sim h.call (thrift_boot ..) _).bind (m := 0) fun _ => (h.wake _).map _
  query _ _ := (Cost.sim h.call (thrift_boot ..) _).bind' (fun _ => (h.query ..).map _)
    (Nat.zero_add _).le
  hash _ _ := (Cost.sim h.call ((thrift_boot ..).bind' (m := 1)
    (fun _ => ((Cost.ask (w := wThrift n) _).map _).map _) (by omega)) _).map _
  call _ _ := (Cost.sim h.call ((thrift_boot ..).bind'
    (fun _ => (thrift_front hC hP h₁ h₂ h₃ ..).map _) (Nat.zero_add _).le) _).map _

end Scheme

theorem QSim.Spends.mapLeak {Leak'} (f : Leak → Leak') {X : QSim R R' M Leak} {a c}
    (h : X.Spends a c) : (X.mapLeak f).Spends a c :=
  ⟨h.wake, h.query, h.hash, fun _ _ => (h.call ..).map _⟩

end Final

end Sylvanite
