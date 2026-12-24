import Quantum.Statement.Built
import Common.Prog
import Common.Oracle
/-! # Steps that the proofs of all rules share

These statements are tools of the proofs, and no claim names them. Bridge turns a relay's run on a shadow into a mean
over closed trees on the game's own calls, whose counts hold on every branch. -/
noncomputable section
namespace Quantum
open Classical Common Matrix MeasureTheory
open scoped ENNReal
variable {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} {S : Regs}

/-- A path of p inside the supports of its draws: the calls with their answers, and the call that waits, if any. -/
inductive Walk : Prog Q R α → List ((x : Q) × R x) → Option Q → Prop
  | stop (p : Prog Q R α) : Walk p [] none
  | wait (x : Q) (k : R x → Prog Q R α) : Walk (.ask x k) [] (some x)
  | ask (x : Q) (k : R x → Prog Q R α) (r l e) : Walk (k r) l e → Walk (.ask x k) (⟨x, r⟩ :: l) e
  | draw {β : Type} (p : PMF β) (k : β → Prog Q R α) (b l e) : b ∈ p.support → Walk (k b) l e → Walk (.draw p k) l e
/-- Each path of p' is a path of p, but for calls that a marks. -/
def Paths (a : Q → Bool) (p' p : Prog Q R α) : Prop :=
  ∀ l e, Walk p' l e → ∃ l', Walk p l' e ∧ l.filter (fun y => !a y.1) = l'.filter fun y => !a y.1
/-- For each value g of the side tables there is a tree on the game's calls alone. Its counts hold on every branch, its
branches follow paths of the player, and under each host the player's mean is the mean over g. -/
def Bridge : Prop := ∀ (Q G α : Type) (R : Q → Type) (RG : G → Type) [Nonempty α] (A : Attacker Unit Q R α) (W : Relay R RG) o a ok k q d h,
  Law.Pointwise o (Sum.elim a fun _ => true) k W.answer → A.Meets o ok q d h → (∀ f, ok f → ∃ j, Law.Plain o f j) →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (T : Ω → Tree A.S G RG α),
    (∀ g, (T g).Caps (fun _ => false) (fun f' => ∃ f s v, ok f ∧ f' = fixSide v (Prod.fst <$> f.serve W.answer s)) q d 0 ∧
      Paths a (T g).skel (W.run (A.shadow ())) ∧
      ∀ c n, W.Fits o a c (A.shadow ()) k n → Law.Calls c (T g).skel (n + k * h)) ∧
    ∀ (σ : Type) (host : (x : G) → σ → PMF (RG x × σ)) s φ,
      (Measurable fun g => mean host ((T g).shadow A.start) s φ) ∧
      mean host (W.run (A.shadow ())) s φ = ∫⁻ g, mean host ((T g).shadow A.start) s φ ∂μ
/-- A served routine makes at most j k calls, and counts on the skeleton are counts of the tree. -/
def BridgeCounts : Prop :=
  (∀ (Q G β : Type) (R : Q → Type) (RG : G → Type) (W : Relay R RG) o a j k (f : Prog Q R β) s v,
    Law.Pointwise o (Sum.elim a fun _ => true) k W.answer → Law.Plain o f j →
    Law.Plain a (fixSide v (Prod.fst <$> f.serve W.answer s)) (j * k)) ∧
  ∀ (Q α : Type) (R : Q → Type) (S : Regs) (t : Tree S Q R α) c ok q d n,
    t.Caps (fun _ => false) ok q d 0 → Law.Calls c t.skel n → t.Caps c ok q d n
/-- All calls of t on answers in L, in routines too, lie in F, and all draws have finite support. -/
def Within (L : (x : Q) → Set (R x)) (F : Finset Q) : Prog Q R α → Prop
  | .ret _ => True
  | .draw p k => p.support.Finite ∧ ∀ b ∈ p.support, Within L F (k b)
  | .ask x k => x ∈ F ∧ ∀ r ∈ L x, Within L F (k r)
def Tree.Within (L : (x : Q) → Set (R x)) (F : Finset Q) : Tree S Q R α → Prop
  | .ret _ => True
  | .draw p k => p.support.Finite ∧ ∀ b ∈ p.support, (k b).Within L F
  | .ask x k => x ∈ F ∧ ∀ r ∈ L x, (k r).Within L F
  | .act _ _ k => ∀ o, (k o).Within L F
  | .layer _ f k => (∀ x, Quantum.Within L F (f x)) ∧ k.Within L F
/-- The finite part, for hosts whose answers lie in finite sets: a tree that stops with none outside finitely many paths. -/
def FinitePart : Prop := ∀ (Q α : Type) (R : Q → Type) (S : Regs) (t : Tree S Q R α) (L : (x : Q) → Set (R x)) (η : ℝ≥0∞) ψ,
  (∀ x, (L x).Finite) → 0 < η → (∃ o ok q d h, t.Caps o ok q d h ∧ ∀ f, ok f → NoDraw f) →
  ∃ (t' : Tree S Q R (Option α)) (F : Finset Q), t'.Within L F ∧ (∀ o ok q d h, t.Caps o ok q d h → t'.Caps o ok q d h) ∧
    (∀ l e, Walk t'.skel l e → Walk t.skel l e) ∧
    ∀ (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) s (φ : α × σ → ℝ≥0∞), (∀ x s, ∀ r ∈ (host x s).support, r.1 ∈ L x) →
      let φ' : Option α × σ → ℝ≥0∞ := fun y => y.1.elim 0 fun a => φ (a, y.2)
      mean host (t'.shadow ψ) s φ' ≤ mean host (t.shadow ψ) s φ ∧
      ((∀ y, φ y ≤ 1) → mean host (t.shadow ψ) s φ ≤ mean host (t'.shadow ψ) s φ' + η)
end Quantum
