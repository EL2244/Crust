import Quantum.Statement.Model
import Common.OracleGames.Statement.Whole
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # What the model gives

Real and Formed say that a shadow has the chances of Born's rule. Shadow says that a pointwise host around a shadow is
the shadow of a quantum program with the same slots and layers. Unroll turns routines of j calls into single queries.
Rational says that programs with uniform coins play a dense class of adversaries with equal counts. -/
noncomputable section
namespace Quantum
open Classical Common Matrix
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type} {S : Regs}

/-- The chance of the outputs in E on the fixed oracles and answers g, as a sum of squared norms. -/
def Tree.real (g : (x : Q) → R x) (val : Prog Q R S.V → S.V) (E : α → Prop) : Tree S Q R α → (S.Basis → ℂ) → ℝ
  | .ret a, ψ => if E a then mass ψ else 0
  | .draw p k, ψ => ∑' b, (p b).toReal * (k b).real g val E ψ
  | .ask x k, ψ => (k (g x)).real g val E ψ
  | .act _ op k, ψ => ∑ o, (k o).real g val E (op o *ᵥ ψ)
  | .layer l f k, ψ => k.real g val E (shift l (fun x => val (f x)) ψ)
/-- In the usual model, on fixed oracles g, a layer adds enc x (g x) at the point x of each input, and the shadow has the
chances of Born's rule. Drawn gives the mean over g for oracles that are drawn as they are read. -/
def Real : Prop := ∀ (I Q α : Type) (R : Q → Type) (A : Attacker I Q R α) o enc q d h i (g : (x : Q) → R x) (E : α → Prop)
  (val : Prog Q R A.S.V → A.S.V), A.Usual o enc q d h → (∀ x, val (.ask x fun r => .ret (enc x r)) = enc x (g x)) →
  ((fixed g (A.shadow i)).toOuterMeasure {a | E a}).toReal = (A.tree i).real g val E A.start
/-- The mean of φ under a host. -/
def mean (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) : ℝ≥0∞ := ∑' a, lawWith h p s a * φ a
/-- The same mean as a quadratic form in the vector. val s f is the value of the routine f in the host's state s. -/
def Tree.form (h : (x : Q) → σ → PMF (R x × σ)) (val : σ → Prog Q R S.V → S.V) (φ : α × σ → ℝ≥0∞) :
    Tree S Q R α → (S.Basis → ℂ) → σ → ℝ≥0∞
  | .ret a, ψ, s => φ (a, s) * .ofReal (mass ψ)
  | .draw p k, ψ, s => ∑' b, p b * (k b).form h val φ ψ s
  | .ask x k, ψ, s => ∑' r, h x s r * (k r.1).form h val φ ψ r.2
  | .act _ op k, ψ, s => ∑ o, (k o).form h val φ (op o *ᵥ ψ) s
  | .layer l f k, ψ, s => k.form h val φ (shift l (fun x => val s (f x)) ψ) s
/-- Born's law under any host with a state that evaluates the routines: the shadow's mean is the quadratic form. Such a
host holds whole tables, and does not fill a table at calls. -/
def Formed : Prop := ∀ (Q α σ : Type) (R : Q → Type) (S : Regs) (t : Tree S Q R α) o ok q d n
  (h : (x : Q) → σ → PMF (R x × σ)) val φ ψ s, t.Caps o ok q d n → (∀ f s, ok f → lawWith h f s = .pure (val s f, s)) →
  mean h (t.shadow ψ) s φ * .ofReal (mass ψ) = t.form h val φ ψ s
/-- The classical steps of a tree on all its branches. -/
def Tree.skel : Tree S Q R α → Prog Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => (k b).skel
  | .ask x k => .ask x fun r => (k r).skel
  | .act m _ k => .draw (unif (Fin (m + 1))) fun o => (k o).skel
  | .layer _ _ k => k.skel
/-- The usual model is a part of the case j = 1. It is the papers' model when each enc x is one to one onto a subgroup. -/
def UsualCaps : Prop := ∀ (I Q α : Type) (R : Q → Type) (A : Attacker I Q R α) o enc q d h,
  A.Usual o enc q d h → A.Caps o 1 q d h
/-- Lemma Shadow. The relay's player is alike to the shadow of A.under W, with W's side oracles drawn aside. The slots
and layers stay, and a routine makes k times as many calls. The classical calls are those of the relay's code on the
adversary's classical calls. -/
def Shadow : Prop := ∀ (I Q G α : Type) (R : Q → Type) (RG : G → Type) (A : Attacker I Q R α) (W : Relay R RG) o a j k q d h,
  Law.Pointwise o (Sum.elim a fun _ => true) k W.answer → A.Caps o j q d h →
  (∀ i, Alike (W.run (A.shadow i)) (aside W.ν ((A.under W).shadow i))) ∧
  (∀ i, ((A.under W).tree i).Caps (fun _ => false) (Law.Plain (Sum.elim a fun _ => true) · (j * k)) q d 0) ∧
  ∀ i, ((A.under W).tree i).skel = Prod.fst <$> (A.tree i).skel.serve W.answer W.start
/-- Framing keeps the counts. -/
def Framed : Prop := ∀ (I Q α : Type) (R : Q → Type) (A : Attacker I Q R α) o j q d h,
  A.framed.shadow () = framed A.shadow ∧ (A.Caps o j q d h → A.framed.Caps (Frame.mark o) j q d h)
/-- The host answers each call of an oracle by a value that its state fixes, and keeps its state. -/
def Still (o : Q → Bool) (h : (x : Q) → σ → PMF (R x × σ)) : Prop := ∀ x t, o x → ∃ r, h x t = .pure (r, t)
/-- Let the answers of oracles have one-to-one codes in a finite group. Then routines of j calls unroll into the usual
model, at 2 j calls for a slot and 2 j layers for a layer. The classical calls are A's and no other, on all branches;
the statement does not say which branches are live. -/
def Unroll : Prop := ∀ (I Q α V : Type) (R : Q → Type) [Fintype V] [AddCommGroup V] (A : Attacker I Q R α) o o' j q d h
  (enc : (x : Q) → R x → V), (∀ x, o x → Function.Injective (enc x)) → mass A.start = 1 →
  (∀ i, (A.tree i).Caps o' (Law.Plain o · j) q d h) →
  ∃ (B : Attacker I Q R α) (e : V ≃+ B.S.V), mass B.start = 1 ∧
    (∀ i, (B.tree i).Caps o' (Once o fun x r => e (enc x r)) (2 * j * q) (2 * j * d) h) ∧
    (∀ i, Alike (B.tree i).skel (A.tree i).skel) ∧
    ∀ i (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) t, Still o host →
      lawWith host (B.shadow i) t = lawWith host (A.shadow i) t
/-- Take an adversary whose first vector has norm 1, which keeps caps and whose routines draw nothing. It lies within η,
under every host and for every event, of an adversary with the same registers, routines and counts that a program with
uniform coins plays. -/
def Rational : Prop := ∀ (I Q α : Type) (R : Q → Type) [Nonempty α] (A : Attacker I Q R α) (η : ℝ), 0 < η → mass A.start = 1 →
  ∃ (start : A.S.Basis → ℂ) (tree : I → Tree A.S Q R α) (c : I → Common.Coin.Prog Q R α), mass start = 1 ∧
    Attacker.Plays ⟨A.S, start, tree⟩ c ∧ (∀ i o ok q d h, (A.tree i).Caps o ok q d h → (tree i).Caps o ok q d h) ∧
    ∀ i o ok q d h, (A.tree i).Caps o ok q d h → (∀ f, ok f → NoDraw f) →
      ∀ (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) t (E : Set (α × σ)),
      |((lawWith host (A.shadow i) t).toOuterMeasure E).toReal - ((lawWith host (ofCoins (c i)) t).toOuterMeasure E).toReal| ≤ η
end Quantum
