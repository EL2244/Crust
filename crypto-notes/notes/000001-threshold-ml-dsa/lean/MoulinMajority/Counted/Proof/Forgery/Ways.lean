import MoulinMajority.Counted.Proof.Forgery.Flat
import MoulinMajority.Counted.Proof.Forgery.Plan
import MoulinMajority.Counted.Proof.Programs.TopJoin
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Forgery
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Common (Layer)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

def OraRoutes (l : Lin) : Prop := Made (2 ^ 14) fun c => ∀ E β π [Lends E G k β π] g₀ [Tolls E g₀] g ζ,
  far β g₀ ≤ g → (l.z ≠ 0 → near g₀ ≤ ζ) → ∀ f,
  l.at π g ζ ≤ f → Routes E (oraPort β f) oraWay pieceAt pieceOf c
def FunRoutes (l l' : Lin) : Prop := Made (2 ^ 14) fun c => ∀ E β π [Lends E G k β π] g₀ [Tolls E g₀] g ζ,
  far β g₀ ≤ g → (l.z ≠ 0 → near g₀ ≤ ζ) → ∀ f f',
  l.at π g ζ ≤ f → l'.at π g ζ ≤ f' → Routes (V' := Parts Fun) E (funPort β f f') funWay funSpot (fun z => partOf z.2) c
def EvenRoutes (l l' : Lin) : Prop := Made (2 ^ 14) fun c => ∀ E β π [Lends E G k β π] g₀ [Tolls E g₀] g ζ,
  far β g₀ ≤ g → (l.z ≠ 0 → near g₀ ≤ ζ) → ∀ f f',
  l.at π g ζ ≤ f → l'.at π g ζ ≤ f' →
  Routes (V' := Parts (Fun ⊕ Place)) E (evenPort β f f') evenWay evenSpot (fun z => partOf z.2) c
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {E : Library} {δ : ℝ≥0∞} {M : Reduction} {o : Q → Bool}
  {L : Layer I R α I' R' α'} {U : Port Q R} {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {rI : _root_.Cost.Rep I} {rα : _root_.Cost.Rep α} {rI' : _root_.Cost.Rep I'} {rα' : _root_.Cost.Rep α'}
  {start N : ℕ} {out : α → ℕ} {next : α' → ℕ}
theorem _root_.Cost.CertTo'.void {S} (C : CertTo' E δ M o N L U J S rI rα rI' rα' start out next) (i : _root_.Cost.Rep I) :
    CertTo' E δ M o N L U J S i rα never rα' start out next := ⟨fun _ _ h => h.elim, C.ans, C.host, C.last⟩
theorem _root_.Cost.Cert'.void {S} (C : Cert' E δ M o L U J S rI rα rI' rα' start out next) (i : _root_.Cost.Rep I) :
    Cert' E δ M o L U J S i rα never rα' start out next := ⟨fun _ _ h => h.elim, C.ans, C.host, C.last⟩
end MoulinMajority.Counted.Forgery
