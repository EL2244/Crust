import Sylvanite.Spec.Final.Simulator
import Sylvanite.Spec.Final.Refine
import Sylvanite.Spec.Final.Password
/-! An adversary that expects the leakage `f l`, run against parties that leak `l`. -/
namespace Sylvanite.Final
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak Leak' : Type} (f : Leak → Leak')

/-- Forwards every call and applies `φ` to the answers of the game oracles. -/
def Model.seeing {M : Model Q R} {G α : Type} {RG RG' : G → Type} (φ : ∀ q, RG q → RG' q)
    (A : M.Adv G RG' α) : M.Adv G RG α :=
  A.subst fun
    | .inl q => Model.alone (Comp.ask q)
    | .inr q => φ q <$> Model.call q

/-! `f` applied to the leakage in each kind of answer. -/

def Srv.relabel : ∀ q : Srv, q.Ans Leak → q.Ans Leak'
  | .corrupt _, r => r
  | .upkeep _, r => (r.1.map f, r.2)
  | .key _, r | .eval .., r | .value .., r | .check .., r | .session .., r | .start .., r
  | .finish .., r => (r.1.map f, r.2)

def Cli.relabel {I : Type} : ∀ q : Cli I, q.Ans Leak → q.Ans Leak'
  | .load _, r | .start .., r | .finish .., r => (r.1.map f, r.2)

def SimQ.relabel : ∀ q : SimQ, q.Ans Leak → q.Ans Leak'
  | .corrupt _, r | .respond .., r => r
  | .verdict .., r => r.map f
  | .upkeep _, r => (r.1.map f, r.2)
  | .key _, r | .accept .., r | .permit .., r | .session .., r | .start .., r | .finish .., r =>
    (r.1.map f, r.2)

def Pw.relabel : ∀ q : Pw, q.Ans Leak → q.Ans Leak'
  | .srv q, r => q.relabel f r
  | .enrol _, r => r
  | .cli q, r => q.relabel f r
  | .steal .., r | .watch .., r | .start .., r => (r.1.map f, r.2)

def Scheme.Pop1.relabel : ∀ q : Scheme.Pop1, q.Ans Leak → q.Ans Leak'
  | .srv q, r => q.relabel f r
  | .trans .., r => r.map fun r => ((r.1.1.map f, r.1.2), (r.2.1.1.map f, r.2.1.2), r.2.2)

def Scheme.Pop2.relabel : ∀ q : Scheme.Pop2, q.Ans Leak → q.Ans Leak'
  | .load _, r | .fin .., r => (r.1.map f, r.2)
  | .req .., r => ((r.1.1.map f, r.1.2), (r.2.1.map f, r.2.2))

variable {S : Scheme Q R Leak}

@[reducible] def Scheme.ClientSim.mapLeak (X : S.ClientSim) : (S.mapLeak f).ClientSim :=
  { X with
    start := fun k t l => Prod.map f id <$> X.start k t l
    finish := fun st r => Prod.map (Prod.map f id) id <$> X.finish st r }

@[reducible] def Scheme.Last.mapLeak (L : S.Last) : (S.mapLeak f).Last :=
  { L with
    permit := fun r t n => Prod.map f id <$> L.permit r t n
    verdict := fun r t n m b => f <$> L.verdict r t n m b }

@[reducible] def Simulator.mapLeak {M : Model Q R} {M' : Model Q' R'} (X : Simulator M M' Leak) :
    Simulator M M' Leak' :=
  { X with
    step := fun
      | .inl q, s => X.step (.inl q) s
      | .inr q, s => Prod.map (q.relabel f) id <$> X.step (.inr q) s }

end Sylvanite.Final
