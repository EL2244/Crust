import Quant.SubstDef
import Quant.Tools
import Orc.PointTools
import Orc.Verify
/-! The wrappers above the typed game commute with the meaning of an algorithm. -/
namespace MlDsa.Quant
open Skel Skel.Q Classical
open Problems (Y Env)
variable {R : Reg XQ Y}

namespace Up
section plain
variable {X Q A α β : Type} {G : Reg X Y}
theorem plain_ofProg (P : Prog Q A α) : Plain (QP.ofProg P : QP G Q A α) := by
  induction P with
  | ret a => trivial
  | ask q k ih => exact ih
  | coin d k ih => exact ih
theorem plain_bind {T : QP G Q A α} (h : Plain T) {f : α → QP G Q A β} (hf : ∀ a, Plain (f a)) : Plain (T.bind f) := by
  induction T with
  | ret a => exact hf a
  | ask q k ih => exact fun a => ih a (h a)
  | coin d k ih => exact fun b => ih b (h b)
  | meas I k ih => exact fun o => ih o (h o)
  | qry u k ih => exact ⟨h.1, ih h.2⟩
end plain

section perm
variable {X β : Type} {G : Reg X Y}
theorem insOf_M (l : List β) (M : β → G.B → G.B → Rat) : (insOf (R := G) l M).M = M := by
  unfold insOf; split <;> rfl
theorem app_perm (π : G.B → G.B) (v : G.V) : G.app (fun b b' => if b' = π b then 1 else 0) v = fun b => v (π b) :=
  funext fun b => by
    refine Eq.trans (lsum_congr fun c _ => ?_) (lsum_ite_eq G.nodup (G.all (π b)) v)
    dsimp only
    by_cases e : c = π b
    · rw [if_pos e, if_pos e.symm, Rat.one_mul]
    · rw [if_neg e, if_neg fun z => e z.symm, Rat.zero_mul]
theorem nrm_perm {π : G.B → G.B} (hπ : ∀ b, π (π b) = b) (v : G.V) : G.nrm (fun b => v (π b)) = G.nrm v :=
  lsum_invol G.nodup G.all π hπ fun b => v b * v b
end perm

theorem ite_some {α : Type} (c : Prop) [Decidable c] (a : α) : (if c then some a else none).isSome = decide c := by
  by_cases h : c <;> simp [h]
theorem held_eq (E : Env) (pad : Orc.Pad) (p : XQ) : held p = (Orc.known E pad p).isSome := by
  obtain ⟨d, x, i⟩ := p
  cases d
  · simp only [held, Orc.known, ite_some]
  · simp only [held, Orc.known, ite_some]
noncomputable def turn (E : Env) (pad : Orc.Pad) (b : R.B) : R.B := (Orc.known E pad (R.pt b)).elim b (R.act · b)
theorem turn_turn (E : Env) (pad : Orc.Pad) (b : R.B) : turn E pad (turn E pad b) = b := by
  unfold turn
  cases h : Orc.known E pad (R.pt b) with
  | none => simp only [Option.elim, h]
  | some y => simp only [Option.elim, R.pt_act, h, R.act_act]
end Up
open Up

theorem plain_via {X Q A Q' A' α τ : Type} {G : Reg X Y} (f : τ → Q → Prog Q' A' (A × τ)) {T : QP G Q A α} (h : Plain T) (t : τ) :
    Plain (T.via f (fun _ => []) t) := by
  induction T generalizing t with
  | ret a => trivial
  | ask q k ih => exact plain_bind (plain_ofProg _) fun r => ih r.1 (h r.1) r.2
  | coin d k ih => exact fun b => ih b (h b) t
  | meas I k ih => exact fun o => ih o (h o) t
  | qry u k ih => exact ⟨(List.append_nil u).trans h.1, ih h.2 t⟩
theorem plain_map {X Q A α β : Type} {G : Reg X Y} {T : QP G Q A α} (h : Plain T) (f : α → β) : Plain (T.map f) :=
  plain_bind h fun _ => trivial
end MlDsa.Quant
