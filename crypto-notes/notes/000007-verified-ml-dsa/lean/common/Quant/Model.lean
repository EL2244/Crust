import Prob.Pick
import Prob.First
/-! Quantum algorithms with an oracle in superposition, and their meaning as classical programs. -/
namespace Skel.Q
open Skel

/-- The registers. uB lists the basis states, b0 is the first state, and y0 fills a table where it is not read. In state b the
oracle is asked at pt b, and act y adds the answer y to the answer register: twice the same y cancels, and the query stays.
MlDsa.Quant.usual has the usual form. -/
structure Reg (X Y : Type) : Type 1 where
  B : Type
  uB : List B
  nodup : uB.Nodup
  all : ∀ b, b ∈ uB
  b0 : B
  y0 : Y
  pt : B → X
  act : Y → B → B
  act_act : ∀ y b, act y (act y b) = b
  pt_act : ∀ y b, pt (act y b) = pt b

variable {X Y : Type}

namespace Reg
variable (R : Reg X Y)
/-- A state: one rational amplitude for each basis state. Real/Cplx has complex amplitudes. -/
abbrev V := R.B → Rat
/-- The squared norm. -/
def nrm (v : R.V) : Rat := lsum R.uB fun b => v b * v b
/-- A matrix applied to a state. -/
def app (M : R.B → R.B → Rat) (v : R.V) : R.V := fun b => lsum R.uB fun c => M b c * v c
open Classical in
/-- The first state. -/
noncomputable def v0 : R.V := fun b => if b = R.b0 then 1 else 0
/-- **One call of the oracle with table h, in superposition**: |x, y, w⟩ goes to |x, y + h x, w⟩. -/
def orc (h : X → Y) (v : R.V) : R.V := fun b => v (R.act (h (R.pt b)) b)
/-- The inputs that the query register can name. -/
def pts : List X := R.uB.map R.pt
theorem nrm_nonneg (v : R.V) : 0 ≤ R.nrm v := lsum_nonneg fun b _ => by
  rcases Rat.le_total (a := 0) (b := v b) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -v b) (b := -v b) (by grind) (by grind); grind
end Reg

/-- An instrument: one matrix for each listed outcome, of total weight at most that of the input. A unitary has one outcome.
Missing weight is an abort: no forgery, no solution, and for a distinguisher the output false. -/
structure Ins (R : Reg X Y) (β : Type) where
  l : List β
  M : β → R.B → R.B → Rat
  le : ∀ v, lsum l (fun o => R.nrm (R.app (M o) v)) ≤ R.nrm v

/-- The Born rule on the branch v, which is not normalised. -/
def Ins.law {R : Reg X Y} {β : Type} (I : Ins R β) (v : R.V) : Dist β where
  atoms := I.l.map fun o => (o, (R.nrm v)⁻¹ * R.nrm (R.app (I.M o) v))
  nn := by
    intro p hp; obtain ⟨o, _, rfl⟩ := List.mem_map.mp hp
    exact Rat.mul_nonneg (inv_nonneg' (R.nrm_nonneg v)) (R.nrm_nonneg _)
  le1 := by
    rw [lsum_map, lsum_mul_left]
    have h1 := Rat.mul_le_mul_of_nonneg_left (I.le v) (inv_nonneg' (R.nrm_nonneg v))
    by_cases h0 : R.nrm v = 0
    · rw [h0]; simp
    · rwa [Rat.inv_mul_cancel _ h0] at h1

/-- **Quantum algorithms** with classical queries Q and answers A. qry ov calls the oracle in superposition, with the entries of
the classical list ov written over its table. An adversary takes ov = []; a reduction that programs points uses ov. -/
inductive QP (R : Reg X Y) (Q A : Type) (α : Type) : Type 1
  | ret (x : α)
  | ask (q : Q) (k : A → QP R Q A α)
  | coin {β : Type} (d : Dist β) (k : β → QP R Q A α)
  | meas {β : Type} (I : Ins R β) (k : β → QP R Q A α)
  | qry (ov : Table X Y) (k : QP R Q A α)

/-- The table h with the entries of ov written over it. -/
def over [DecidableEq X] (ov : Table X Y) (h : X → Y) (x : X) : Y := (look ov x).getD (h x)

/-- Ask the oracle at each listed point. -/
def readAll [DecidableEq X] (y0 : Y) : List X → Prog X Y (X → Y)
  | [] => .ret fun _ => y0
  | x :: l => .ask x fun y => (readAll y0 l).map fun h => setAt h x y

namespace QP
variable {R : Reg X Y} {Q A Q' A' α β τ : Type}
/-- The algorithm on the table h from the state v: each outcome is drawn by the Born rule. -/
def born [DecidableEq X] (h : X → Y) : QP R Q A α → R.V → Prog Q A α
  | ret x, _ => .ret x
  | ask q k, v => .ask q fun a => born h (k a) v
  | coin d k, v => .coin d fun b => born h (k b) v
  | meas I k, v => .coin (I.law v) fun o => born h (k o) (R.app (I.M o) v)
  | qry ov k, v => born h k (R.orc (over ov h) v)
/-- **The meaning of an algorithm in a game of Skel.** lift sends classical calls of the oracle through the interface of the game.
The game's own oracle is read at all points of the query register, which fixes the table that all later calls see, honest ones
included. This reading belongs to the semantics and is no step of the algorithm. -/
noncomputable def den [DecidableEq X] (lift : Prog X Y (X → Y) → Prog Q A (X → Y)) (T : QP R Q A α) : Prog Q A α :=
  (lift (readAll R.y0 R.pts)).bind fun h => born h T R.v0

def bind : QP R Q A α → (α → QP R Q A β) → QP R Q A β
  | ret x, f => f x
  | ask q k, f => ask q fun a => (k a).bind f
  | coin d k, f => coin d fun b => (k b).bind f
  | meas I k, f => meas I fun o => (k o).bind f
  | qry ov k, f => qry ov (k.bind f)
def map (f : α → β) (T : QP R Q A α) : QP R Q A β := T.bind fun x => ret (f x)
/-- A classical program. -/
def ofProg : Prog Q A α → QP R Q A α
  | .ret x => ret x
  | .ask q k => ask q fun a => ofProg (k a)
  | .coin d k => coin d fun b => ofProg (k b)
/-- A classical wrapper answers each classical query. It leaves the quantum state alone, and passes each superposition call on,
with the entries ov t that it has programmed so far. -/
def via (impl : τ → Q → Prog Q' A' (A × τ)) (ov : τ → Table X Y) : QP R Q A α → τ → QP R Q' A' (α × τ)
  | ret x, t => ret (x, t)
  | ask q k, t => (ofProg (impl t q)).bind fun r => via impl ov (k r.1) r.2
  | coin d k, t => coin d fun b => via impl ov (k b) t
  | meas I k, t => meas I fun o => via impl ov (k o) t
  | qry u k, t => qry (u ++ ov t) (via impl ov k t)
/-- Along every path the costs add up to at most n: c q for a classical query, cq for a superposition call. -/
def Budget (c : Q → Nat) (cq : Nat) : QP R Q A α → Nat → Prop
  | ret _, _ => True
  | ask q k, n => c q ≤ n ∧ ∀ a, Budget c cq (k a) (n - c q)
  | coin d k, n => ∀ b, d.Supp b → Budget c cq (k b) n
  | meas _ k, n => ∀ o, Budget c cq (k o) n
  | qry _ k, n => cq ≤ n ∧ Budget c cq k (n - cq)
end QP

end Skel.Q
