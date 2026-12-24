import Quant.Count.Stmt
/-! How often a family of algorithms uses a table with points J and entries V. -/
namespace MlDsa.Quant
open Skel Skel.Q
variable {X Y Q A α J V : Type} [DecidableEq J] {R : Reg X Y}

/-- F reads entries of the table T, or calls it in superposition, at most k times along each path, and depends on T in no other way.
A call reads the entry at b for each basis state b and applies the involution σ that it selects. -/
inductive Calls : Nat → ((J → V) → QP R Q A α) → Prop
  | ret {k} (x : α) : Calls k fun _ => .ret x
  | ask {k} (q : Q) {f : (J → V) → A → QP R Q A α} : (∀ a, Calls k (f · a)) → Calls k fun T => .ask q (f T)
  | coin {k} {β : Type} (d : Dist β) {f : (J → V) → β → QP R Q A α} : (∀ b, d.Supp b → Calls k (f · b)) → Calls k fun T => .coin d (f T)
  | meas {k} {β : Type} (I : Ins R β) {f : (J → V) → β → QP R Q A α} : (∀ o, Calls k (f · o)) → Calls k fun T => .meas I (f T)
  | qry {k} (u : Table X Y) {f : (J → V) → QP R Q A α} : Calls k f → Calls k fun T => .qry u (f T)
  | read {k} (j : J) {F : (J → V) → QP R Q A α} : (∀ v, Calls k fun T => F (setAt T j v)) → Calls (k + 1) F
  | call {k} (at' : R.B → J) (σ : V → R.B → R.B) {f : (J → V) → QP R Q A α} : (∀ v b, at' (σ v b) = at' b ∧ σ v (σ v b) = b) →
      Calls k f → Calls (k + 1) fun T => .meas (perm fun b => σ (T (at' b)) b) fun _ => f T
  | more {k k'} {F : (J → V) → QP R Q A α} : Calls k' F → k' ≤ k → Calls k F
end MlDsa.Quant
