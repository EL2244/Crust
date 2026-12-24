import Sylvanite.Spec.Math.Uc.QConjDefs
import Sylvanite.Proof.Math.Quantum.Alg
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Extract
/-!
Renaming the inputs of one oracle under the control of the database of another. The inner oracle
`K` is compressed in the register; its database names a key for each column of the outer oracle
`Q`, and a key permutes its column.
-/
open ENNReal
namespace Sylvanite.Quantum
variable {K Q A Ref Key β : Type} {RK : K → Type}

structure Ren (RK : K → Type) (Q Ref Key : Type) where
  col : Q → Ref
  p : Key → Q → Q
  invol : ∀ k q, p k (p k q) = q
  col_p : ∀ k q, col (p k q) = col q
  /-- The key that a view names for a column. -/
  ka : Part RK → Ref → Option Key

/-- The calls of a game: instruments, queries, classical reads of `K`, measurements of the view,
fixing the key of a column, and classical reads of `Q` in a fixed column. -/
inductive RenQ (β : Type) (RK : K → Type) (M : Reg K) (A Ref : Type) (D : Finset Q)
  | act (I : Instr M.W)
  | query (m : Mixed RK M (fun _ => A) D)
  | inner (c : K)
  | meas (g : Part RK → β)
  | fix (r : Ref)
  | outer (q : Q)

abbrev RenR (Key : Type) {M : Reg K} {D : Finset Q} : RenQ β RK M A Ref D → Type
  | .act I => Fin I.n
  | .query _ => Unit
  | .inner c => RK c
  | .meas _ => β
  | .fix _ => Option Key
  | .outer _ => A

namespace Ren
variable (X : Ren RK Q Ref Key)

/-- The input `q` under the keys `κ`. -/
def turn (κ : Ref → Option Key) (q : Q) : Q := (κ (X.col q)).elim q (X.p · q)

theorem col_turn (κ q) : X.col (X.turn κ q) = X.col q := by
  unfold turn; cases κ (X.col q) <;> simp [X.col_p]

theorem turn_turn (κ q) : X.turn κ (X.turn κ q) = q := by
  have := X.col_turn κ q
  unfold turn at *
  rw [this]; cases κ (X.col q) <;> simp [X.invol]

def Closed (D : Finset Q) : Prop := ∀ k, ∀ q ∈ D, X.p k q ∈ D

theorem Closed.turn {X : Ren RK Q Ref Key} {D} (h : X.Closed D) (κ) {q} (hq : q ∈ D) :
    X.turn κ q ∈ D := by
  unfold Ren.turn; cases κ (X.col q) <;> simp [hq, h _ _ hq]

variable [DecidableEq Ref]

/-- The keys in force: the fixed one, or the one that the view names. -/
def force (F : Fixed Ref Key) (v : Part RK) (r : Ref) : Option Key := (F.lookup r).getD (X.ka v r)

variable [DecidableEq K] [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Nonempty A] {M : Reg K}
  {D : Finset Q}

/-- The query to `Q` at the renamed input. -/
noncomputable def turned (hD : X.Closed D) (m : Mixed RK M (fun _ => A) D) (L : Log K RK)
    (F : Fixed Ref Key) : Query (fun _ => A) (M.withDb RK D) where
  at' b := (m.rgt b.1).map (X.turn (X.force F (view L b.2)))
  σ H := Equiv.prodCongrLeft fun db =>
    (m.q (H ∘ X.turn (X.force F (view L db)))).σ (view L db).total
  dom b c h := by
    obtain ⟨c, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hD.turn _ (m.dom _ _ e)
  reads _ _ b h := Prod.ext (m.reads _ _ _ _ fun c e => h _ (by simp [e])) rfl
  keeps _ b := congrArg (Option.map _) (m.keeps _ _ _)

abbrev P (RK : K → Type) [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] (M : Reg K) (A : Type)
    (D : Finset Q) := Prog (fun _ => A) (M.withDb RK D) Q fun _ => A

def ask (x : Op (fun _ => A) (M.withDb RK D) ⊕ Q) : P RK M A D (SumR OpR (fun _ => A) x) :=
  Comp.ask (Q := Op _ _ ⊕ Q) (R := SumR OpR fun _ => A) x

open Classical in
/-- The two games as quantum programs on the joint register; `none` is an abort. With `b = false`
queries run as in `compile`; with `b = true` every access to `Q` is renamed. -/
noncomputable def step (hD : X.Closed D) (b : Bool) : ∀ x : RenQ β RK M A Ref D,
    Log K RK × Fixed Ref Key → P RK M A D (Option (RenR Key x × (Log K RK × Fixed Ref Key)))
  | .act I, s => (fun j => some (j, s)) <$> (COp.act (β := β) I).run
  | .query m, s => (fun _ => some ((), s)) <$> do
    (COp.swap (β := β) s.1 m).run
    if ∀ w, m.rgt w = none then (COp.ctrl (β := β) s.1 m).run
    else ask (.inl (.query (if b then X.turned hD m s.1 s.2 else m.mid s.1)))
    (COp.swap (β := β) s.1 m).run
  | .inner c, s => Option.map (fun o => (o.1, o.2, s.2)) <$> (AP.compile (β := β) (.ask c) s.1).run
  | .meas g, s => (fun j => some (j, s)) <$> (COp.meas g s.1).run
  | .fix r, s => match s.2.lookup r with
    | some k => pure (some (k, s))
    | none => (fun k => some (k, s.1, (r, k) :: s.2)) <$> (COp.meas (X.ka · r) s.1).run
  | .outer q, s => match s.2.lookup (X.col q) with
    | some k => (fun a => some (a, s)) <$> ask (.inr (if b then X.turn (fun _ => k) q else q))
    | none => pure (some (Classical.arbitrary A, s))

end Ren

open Classical in
/-- Counts the calls that can touch `K` in `rel`. -/
noncomputable def RenQ.wK {M : Reg K} {D : Finset Q} (rel : K → Prop) :
    RenQ β RK M A Ref D → ℕ
  | .query m => if ∃ H w c, (m.q H).at' w = some c ∧ rel c then 1 else 0
  | .inner c => if rel c then 1 else 0
  | _ => 0

open Classical in
/-- Counts the calls that can touch `Q`. -/
noncomputable def RenQ.wQ {M : Reg K} {D : Finset Q} : RenQ β RK M A Ref D → ℕ
  | .query m => if ∀ w, m.rgt w = none then 0 else 1
  | .outer _ => 1
  | _ => 0

end Sylvanite.Quantum
