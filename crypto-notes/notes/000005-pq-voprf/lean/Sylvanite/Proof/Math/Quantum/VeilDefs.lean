import Sylvanite.Spec.Math.Quantum.VeilDefs
import Sylvanite.Proof.Math.Quantum.Equiv
/-!
Games with veiled points. In the real game every call reads the one oracle. In the ideal game a
hidden point gets a fresh value that the oracle shows only once the point is unveiled, and some
queries are replaced by others. The ideal game depends only on what its calls carry.
-/
open ENNReal
namespace Sylvanite.Quantum
variable {Q : Type} (R : Q → Type) (M : Reg Q) (Lab A K J B : Type)

/-- The extra calls. `alt` and `altAsk` carry the query that the ideal game makes. -/
inductive VeilQ
  | hide (l : Lab)
  | unveil (l : Lab) (x : Q) (e : R x ≃ A)
  | alt (k : K) (q : Query R M)
  | altAsk (j : J) (x : Σ x, R x → B)

/-- What the labels mean in the real game. -/
structure Veil where
  pt : Lab → Σ x, R x ≃ A
  qr : K → Query R M
  /-- The basis states on which the two queries may differ. -/
  p : K → M.W → Prop
  ar : J → Σ x, R x → B

abbrev VeilX := (Op R M ⊕ Q) ⊕ VeilQ R M Lab A K J B

variable {R M Lab A K J B}

abbrev VeilR : VeilQ R M Lab A K J B → Type
  | .hide _ => A
  | .unveil .. => Unit
  | .alt .. => Unit
  | .altAsk .. => B

abbrev VeilXR : VeilX R M Lab A K J B → Type := SumR (SumR OpR R) VeilR

variable (R M Lab A K J B) in
abbrev VeilGame := Comp (VeilX R M Lab A K J B) VeilXR

/-- Two queries preserve `p` and agree outside it. -/
structure Query.AgreeOff (q q' : Query R M) (p : M.W → Prop) : Prop where
  keep : ∀ H w, p (q.σ H w) ↔ p w
  keep' : ∀ H w, p (q'.σ H w) ↔ p w
  at_eq : ∀ w, ¬ p w → q.at' w = q'.at' w
  σ_eq : ∀ H w, ¬ p w → q.σ H w = q'.σ H w

namespace Veil
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Lab] [Fintype A]
  [Nonempty A] (I : Veil R M Lab A K J B) {α : Type}

def gop (x : Op R M ⊕ AP R) : Game R M (SumR OpR APR x) :=
  Comp.ask (Q := Op R M ⊕ AP R) (R := SumR OpR APR) x

/-- The call carries what its label means. -/
def Wf : VeilX R M Lab A K J B → Prop
  | .inr (.unveil l x e) => I.pt l = ⟨x, e⟩
  | .inr (.alt k q) => (I.qr k).AgreeOff q (I.p k)
  | _ => True

open Classical in
noncomputable def wBad (x : VeilX R M Lab A K J B) : ℕ := if I.Wf x then 0 else 1

def real : ∀ x : VeilX R M Lab A K J B, Game R M (VeilXR x)
  | .inl (.inl o) => gop (.inl o)
  | .inl (.inr q) => gop (.inr (.ask q))
  | .inr (.hide l) => (I.pt l).2 <$> gop (.inr (.ask (I.pt l).1))
  | .inr (.unveil ..) => pure ()
  | .inr (.alt k _) => gop (.inl (.query (I.qr k)))
  | .inr (.altAsk j _) => (I.ar j).2 <$> gop (.inr (.ask (I.ar j).1))

/-- The state lists the values that are still veiled. -/
noncomputable def ideal : ∀ x : VeilX R M Lab A K J B, List (Lab × A) →
    Game R M (VeilXR x × List (Lab × A))
  | .inl (.inl o), T => (·, T) <$> gop (.inl o)
  | .inl (.inr q), T => (·, T) <$> gop (.inr (.ask q))
  | .inr (.hide l), T => (fun a => (a, (l, a) :: T)) <$> Comp.coin (PMF.uniformOfFintype A)
  | .inr (.unveil l x e), T => match T.lookup l with
    | some a => (·, T.filter (·.1 ≠ l)) <$> gop (.inr (.prog x (e.symm a)))
    | none => pure ((), T)
  | .inr (.alt _ q), T => (·, T) <$> gop (.inl (.query q))
  | .inr (.altAsk _ x), T => (fun r => (x.2 r, T)) <$> gop (.inr (.ask x.1))

/-- The ideal game on the compressed oracle. -/
noncomputable def idealK (x : VeilX R M Lab A K J B) (s : List (Lab × A) × Log Q R) :
    KProg (Bas R M) (VeilXR x × (List (Lab × A) × Log Q R)) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (ideal x s.1).sim co s.2

/-- `c` is a veiled point. -/
def Veiled (T : List (Lab × A)) (c : Q) : Prop := ∃ e ∈ T, (I.pt e.1).1 = c

/-- The call, made in basis state `w`, meets a veiled point or a replaced query. -/
def Meets (T : List (Lab × A)) : VeilX R M Lab A K J B → M.W → Prop
  | .inl (.inl (.query q)), w => ∃ c, q.at' w = some c ∧ I.Veiled T c
  | .inl (.inr q), _ => I.Veiled T q
  | .inr (.alt k q), w => I.p k w ∨ ∃ c, q.at' w = some c ∧ I.Veiled T c
  | .inr (.altAsk j x), _ => I.ar j ≠ x ∨ I.Veiled T x.1
  | _, _ => False

/-- The point to be hidden is veiled already, or known. -/
def Knows (T : List (Lab × A)) : VeilX R M Lab A K J B → Part R → Prop
  | .inr (.hide l), v => I.Veiled T (I.pt l).1 ∨ v (I.pt l).1 ≠ none
  | _, _ => False

def wA : VeilX R M Lab A K J B → ℕ
  | .inl (.inl (.query _)) => 1
  | .inl (.inr _) => 1
  | .inr (.alt ..) => 1
  | .inr (.altAsk ..) => 1
  | _ => 0

def wC : VeilX R M Lab A K J B → ℕ
  | .inr (.hide _) => 1
  | _ => 0

noncomputable def totA (c : VeilGame R M Lab A K J B α) (L : Log Q R) : ℝ≥0∞ :=
  tot idealK (fun x s ψ => nsq (proj (fun b => I.Meets s.1 x b.1) ψ)) c ([], L) (start R M)

noncomputable def totC (c : VeilGame R M Lab A K J B α) (L : Log Q R) : ℝ≥0∞ :=
  tot idealK (fun x s ψ => nsq (proj (fun b => I.Knows s.1 x (view s.2 b.2)) ψ)) c ([], L) (start R M)

end Veil
end Sylvanite.Quantum
