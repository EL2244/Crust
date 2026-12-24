import Sylvanite.Spec.Final.Model
/-!
Running time. A program announces its steps with `tick`. A reduction runs the adversary once and passes
its ticks on, so a bound t + c reads: one straight-line run of the adversary and c steps of translated
Rust code. The paper's appendix on cost says what such a step is.
-/
namespace Sylvanite

/-- On every path the weights add up to at most `n` and the result satisfies `P`. -/
def Comp.Bound {Q α : Type} {R : Q → Type} (w : Q → ℕ) : Comp Q R α → ℕ → (α → Prop) → Prop
  | .pure a, _, P => P a
  | .query q k, n, P => w q ≤ n ∧ ∀ r, (k r).Bound w (n - w q) P
  | .sample _ k, n, P => ∀ b, (k b).Bound w n P

namespace Cost
open Final

abbrev Table := Log Bytes fun _ => Block

/-- What code does under one hash function: its result (`none` if it panics or does not stop), its
number of steps, and the strings that it hashes, in order. -/
structure Run (α : Type) where
  val : Option α
  steps : ℕ
  asked : List Bytes

abbrev Code (α : Type) := (Bytes → Block) → Run α

/-- Programs that tick and hash. -/
abbrev Ticking := Comp (ℕ ⊕ Bytes) (SumR (fun _ => Unit) fun _ => Block)

/-- The code as a program that asks for its hashes one by one, at most `n` of them. `L` holds the
answers so far, oldest first. The next string does not depend on answers not yet given (`Code.Seq`), so it is
read off the run in which these are zero. If that run panics the result is `none`. -/
def Code.tree {α} (f : Code α) : ℕ → Table → Ticking (Option α)
  | n, L =>
    let r := f fun b => (L.get b).getD 0
    if r.val.isNone then .pure none else
    match r.asked[L.length]?, n with
    | none, _ => .query (.inl r.steps) fun _ => .pure r.val
    | some b, n + 1 => .query (.inr b) fun a => f.tree n (L ++ [⟨b, a⟩])
    | some _, 0 => .pure none

/-- Two runs agree until a string gets different answers. -/
def Code.Seq {α} (f : Code α) : Prop :=
  ∀ H H', (f H).val.isSome → (f H').val.isSome → f H = f H' ∨
    ∃ p b s s', (f H).asked = p ++ b :: s ∧ (f H').asked = p ++ b :: s' ∧ H b ≠ H' b

/-- The random-oracle model for adversaries that tick. -/
noncomputable def timed : Model Bytes fun _ => Block :=
  (rom Bytes fun _ => Block).extend (E := ℕ) (RE := fun _ => Unit) (fun _ u => pure ((), u)) ()
    fun _ => 0

/-- The two operations of a randomised machine. -/
inductive Op
  | tick (n : ℕ)
  /-- A uniform 64-bit word, at one step. -/
  | word

abbrev Op.Ans : Op → Type
  | .tick _ => Unit
  | .word => Word

/-- A machine with the oracles `X`. -/
abbrev Machine (X : Type) (RX : X → Type) := Comp (Op ⊕ X) (SumR Op.Ans RX)

namespace Machine
variable {X : Type} {RX : X → Type} {α : Type}

/-- At most `t` steps on every path; an oracle call is one step. -/
def Time (B : Machine X RX α) (t : ℕ) : Prop :=
  B.Cost (Sum.elim (fun | .tick n => n | .word => 1) fun _ => 1) t

/-- On every path the machine returns a value, after at most `t` steps. -/
def Runs (B : Machine X RX (Option α)) (t : ℕ) : Prop :=
  B.Bound (Sum.elim (fun | .tick n => n | .word => 1) fun _ => 1) t (·.isSome)

/-- At most `n` oracle calls on every path. -/
def Calls (B : Machine X RX α) (n : ℕ) : Prop := B.Cost (Sum.elim (fun _ => 0) fun _ => 1) n

/-- The machine as an oracle program. -/
noncomputable def prog (B : Machine X RX α) : Comp X RX α :=
  B.subst fun
    | .inl (.tick _) => .pure ()
    | .inl .word => Comp.coin (PMF.uniformOfFintype Word)
    | .inr x => Comp.ask x

/-- The law of the output of a machine without oracles. -/
noncomputable def law (B : Machine Empty Empty.elim α) : PMF α := B.prog.eval fun e => e.elim

end Machine
end Cost
end Sylvanite
