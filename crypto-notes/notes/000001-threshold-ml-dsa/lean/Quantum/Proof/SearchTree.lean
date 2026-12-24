import Quantum.Proof.SearchHost
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # The player of Hide that a tree of Search makes, at fixed other oracles

At fixed values g of the other oracles, a tree that plays Search becomes a tree that plays Hide: a call of another oracle
gets its value from g, an ask and a look go to the host, and the player keeps the list of its looks. Quantum.Proof.SearchWorlds
proves its counts and its chances in both worlds. -/
noncomputable section
namespace Quantum.Hiding.Seek
open Classical Function Common
open scoped ENNReal
variable {X Z α β : Type} {Y : X → Type} {V : Z → Type} {S : Regs}

/-- The looks so far, each with its answer. -/
abbrev Looks (X : Type) (Y : X → Type) := List ((x : X) × Y x)
/-- A host with no state after one that keeps its state: the program serves the two at once. -/
theorem serve_unit {Q Q' Q'' σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (h1 : (x : Q) → σ → Prog Q' R' (R x × σ)) (h2 : (y : Q') → Unit → Prog Q'' R'' (R' y × Unit)) (p : Prog Q R α) (s : σ) :
    (p.serve h1 s).serve h2 () = (fun r => (r, ())) <$> p.serve (fun x s => Prod.fst <$> (h1 x s).serve h2 ()) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    rw [Prog.serve, Law.serve_bind, Law.map_eq, Prog.serve, Law.bind_assoc, Law.map_eq, Law.bind_assoc]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨⟨a, s'⟩, u⟩ := r
    cases u
    rw [ih a s']; rfl
/-- Leaves that keep an invariant of the host's state. -/
theorem leaves_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α) (s : σ) (hs : I s) :
    Leaves (fun r => I r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b => ih b s hs
  | ask x k ih =>
    have key : ∀ q : Prog Q' R' (R x × σ), Leaves (fun r => I r.2) q →
        Leaves (fun r => I r.2) (q.bind fun r => (k r.1).serve h r.2) := by
      intro q hq
      induction q with
      | ret r => exact ih r.1 r.2 hq
      | draw q' k' ih' => exact fun b => ih' b (hq b)
      | ask y k' ih' => exact fun v => ih' v (hq v)
    exact key _ (hh x s hs)
theorem lazy_true_zero {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Bool} (hp : Leaves (· = false) p)
    (T : Tab V) : lazy ν p T true = 0 := by
  rw [lazy_eq_map, PMF.map_apply]
  refine ENNReal.tsum_eq_zero.2 fun r => ?_
  by_cases hr : r ∈ (lazyT ν p T).support
  · rw [if_neg]; rw [leaves_of_path hp r hr]; simp
  · rw [PMF.apply_eq_zero_iff _ _ |>.2 hr]; simp

variable (g : (z : Z) → V z) (A : (x : X) → Set (Y x))
/-- Some look of the list has its answer in the rare set. -/
def test (l : Looks X Y) : Bool := l.any fun e => decide (e.2 ∈ A e.1)
/-- The host of the tree: other oracles read g, and a look is kept in the list. -/
def hH : (c : Search.Call Z X) → Looks X Y → Prog (Hide.Call Empty X) (Hide.Call.Reply NoMsg Y) (c.Reply V Y × Looks X Y)
  | .other z, l => .ret (g z, l)
  | .ask x, l => (·, l) <$> Common.call (Q := Hide.Call Empty X) (R := Hide.Call.Reply NoMsg Y) (.ask x)
  | .look x, l => (fun y => (y, ⟨x, y⟩ :: l)) <$> Common.call (Q := Hide.Call Empty X) (R := Hide.Call.Reply NoMsg Y) (.look x)
/-- The tree that plays Hide. -/
def treeAt (t : Tree S (Search.Call Z X) (Search.Call.Reply V Y) α) :
    Tree S (Hide.Call Empty X) (Hide.Call.Reply NoMsg Y) (Looks X Y) :=
  t.serve (hH g) (fun _ l => .ret l) []
/-- A call of the oracle by the program itself. -/
def pointH : (c : Hide.Call Empty X) → Unit → Prog X Y (c.Reply NoMsg Y × Unit)
  | .send e, _ => e.elim
  | .ask x, _ => (·, ()) <$> Common.call x
  | .look x, _ => (·, ()) <$> Common.call x
end Quantum.Hiding.Seek
