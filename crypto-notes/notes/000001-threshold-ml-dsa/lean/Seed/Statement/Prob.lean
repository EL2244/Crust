import Common.Oracle
/-! # Games on draws made ahead

A game of this folder draws all of its randomness at the start, random oracles included (as tables over finite types),
and answers each call of the adversary from these draws and a state. -/
noncomputable section
namespace Seed
open Classical Common

/-- The share of a finite type on which E holds. -/
def share {T : Type} [Fintype T] (E : T → Prop) : ℝ := (Finset.univ.filter E).card / Fintype.card T

/-- The chance of the event E on the adversary's output, the draws ω and the last state, for uniform draws. -/
def chance {Ω Q α St : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω] (h : Ω → (x : Q) → St → R x × St) (init : St)
    (𝒜 : Prog Q R α) (E : α → Ω → St → Prop) : ℝ :=
  (((unif Ω).bind fun ω => (lawWith (fun x s => .pure (h ω x s)) 𝒜 init).map fun r => E r.1 ω r.2) True).toReal
/-- The chance of the event E when a program B, given uniform draws d, has its calls answered by the oracle O d. -/
def odds {D Q α : Type} {R : Q → Type} [Fintype D] [Nonempty D] (O : D → (x : Q) → R x) (B : D → Prog Q R α)
    (E : α → D → Prop) : ℝ :=
  (((unif D).bind fun d => (lawWith (fun x (_ : Unit) => .pure (O d x, ())) (B d) ()).map fun r => E r.1 d) True).toReal
end Seed
