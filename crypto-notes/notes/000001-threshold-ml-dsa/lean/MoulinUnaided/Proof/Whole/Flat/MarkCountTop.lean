import Moulin.Proof.Chain.GateInst
import MoulinUnaided.Proof.Shared.KemCarryBase
import MoulinUnaided.Proof.Shared.SaidMarkCountTop
import MoulinUnaided.Proof.Whole.Channels.LateWholeRows
import MoulinUnaided.Proof.Whole.Committees.KemHost
import MoulinUnaided.Proof.Whole.Committees.MarkTake
import MoulinUnaided.Proof.Whole.Committees.ToldBaseSide
import MoulinUnaided.Proof.Whole.Flat.MarkCountLine
import MoulinUnaided.Proof.Whole.Flat.MarkTake
open Common.Hop MoulinUnaided.Layout MoulinUnaided.Whole.DigestLayer.Handed MoulinUnaided.Whole.DigestLayer.Seeded MoulinUnaided.Whole.ProtocolView
noncomputable section
namespace MoulinUnaided.Whole.Real.Mark
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws
open Moulin.Engine (Act)
open MoulinUnaided.Whole.Pairwise.KemCode (Ans marks)
open MoulinUnaided.Whole.Pairwise.OnHosts (Up)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed Fits)
open Moulin.Proof.Mark (keyedCall plain_none plain_spends spends_le spends_then spends_via spends_serve)
open MoulinUnaided.Whole.Committees.Mark (cap)
open MoulinUnaided.Whole.Parts.Called.Carry (run_none)
open Common (onBelow onSide)
open Common.Hop (raise)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type} (l : Places) (k : Kit G) (last : α → State G → X Bool)
attribute [local irreducible] cap LatticeCommit.comKeys layoutOf placing

def Steady (z : Side.St (eng G) (Item G) (family l k last).Λ) : Prop := ∀ n, Paced k last l n (z n).2
theorem Steady.put {z} (h : Steady l k last z) {n t} (ht : Paced k last l n t.2) :
    Steady l k last (Function.update z n t) := fun n' => by
  by_cases e : n' = n
  · subst e; rwa [Function.update_self]
  · rw [Function.update_of_ne e]; exact h n'
def heavy : DigestLayer.Handed.Call (family l k last).B (family l k last).Λ → Bool
  | .pass .. => true | .free y => y.heavy | _ => false
theorem digests_spends (x t) (h : Steady l k last t.2.lines) : Law.Spends (onSide (onBelow keyedCall))
    ((digestsK l k last).host x t) ((heavy l k last x).toNat * cap) fun r _ => Steady l k last r.2.2.lines := by
  have line (n y b) : Law.Spends (onSide (onBelow keyedCall)) ((ofCoins (layer (k.A t.1) (family l k last).B
      (family l k last).Y k.nb y b)).serve (lineK l k last n) (t.2.lines n).2) ((y.heavy Act.heavy).toNat * cap)
      fun r _ => Steady l k last (Function.update t.2.lines n (r.1.2, r.2)) :=
    (spends_serve (I := Paced k last l n) (line_spends k last l n)
      (layer_once (act_once _ _ _)
        (look_none _ _ _) y b) (h n)).imp fun _ _ e => h.put l k last e
  refine Law.spends_map.2 ?_
  cases x with
  | pass n y off =>
    simp only [DigestLayer.Handed.host]
    split_ifs
    exacts [Law.spends_map.2 (Law.spends_map.2 (line ..)), h]
  | book n =>
    simp only [DigestLayer.Handed.host]
    split_ifs
    exacts [h, Law.spends_map.2 (line n .book ..)]
  | drop n => exact h
  | free y => exact Law.spends_map.2 (line 0 (.free y) ..)
theorem refit_steady (x t j π r) (z : (codeK l k last).σ) (h : Steady l k last z.2.lines) :
    Steady l k last ((seen l k last).refit x t j π (r, z)).2.2.lines := by
  obtain ⟨n, _ | y⟩ := x
  · exact h
  refine h.put l k last ?_
  rcases j with _ | j
  · exact h n
  · simp only [DigestLayer.Seeded.sight]
    split <;> exact h n
theorem code_spends (x t) (h : Steady l k last t.2.lines) : Law.Spends (onSide (onSide (onBelow keyedCall)))
    ((closed (codeK l k last)).host x t) ((heavy l k last x).toNat * cap) fun r _ => Steady l k last r.2.2.lines := by
  by_cases p : Plain l k last x
  · refine (congrArg (Law.Spends _ · _ _) (congrArg lower (if_pos p))).mpr
      (spends_via (c := onSide (onBelow keyedCall)) (fun z => by exact ⟨le_rfl, fun _ => trivial⟩)
        (spends_via (c := onBelow keyedCall) (fun z => ?_) (spends_via (c := onSide (onBelow keyedCall)) (fun z => ?_)
          (digests_spends l k last x t h))))
    · rcases z with (_ | _ | rho | _) | _
      case inl.inr.a =>
        exact Moulin.Proof.Late.Wide.none_expand (V := Two Ans (digestsK l k last).V) (d := onSide (onBelow keyedCall))
          (read := fun p => .ask (.inl (.inr p)) .ret) (fun _ => ⟨le_rfl, fun _ => trivial⟩) rho _
      all_goals exact ⟨le_rfl, fun _ => trivial⟩
    · rcases z with e | _; exacts [e.elim, ⟨le_rfl, fun _ => trivial⟩]
  · exact (congrArg (Law.Spends _ · _ _) (congrArg lower (if_neg p))).mpr h
theorem linked_spends (x t) (hx : ¬ marks Up.isOra x) (h : Steady l k last t.2.2.2.1.2.lines) :
    Law.Spends (onSide (onBelow (onSide (onBelow keyedCall)))) ((linkedK l k last).host x t) cap
      fun r _ => Steady l k last r.2.2.2.2.1.2.lines := by
  rcases x with x | z
  swap; · exact absurd rfl hx
  by_cases fits : Fits x
  swap; · exact (congrArg (Law.Spends _ · _ _) (if_neg fits)).mpr h
  refine (congrArg (Law.Spends _ · _ _) (if_pos fits)).mpr (spends_then (run_none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _)
    (fun K _ => ?_) (zero_add _).le)
  exact Pairwise.OnHosts.atop_once (B := net l k last) (Λ := closed (codeK l k last))
    (c₀ := onSide (onSide (onBelow keyedCall))) (fun _ => rfl) (Inv := fun z => Steady l k last z.2.lines) (code_spends l k last)
    (fun y _ => by obtain ⟨_, _ | _⟩ := y; exacts [trivial, ⟨(zero_mul _).le, fun _ => trivial⟩])
    (fun y _ _ => by
      obtain ⟨_, _ | _⟩ := y
      exacts [⟨(zero_mul _).le.trans (Nat.zero_le _), fun _ => trivial⟩, ⟨(one_mul _).le, fun _ => trivial⟩])
    (refit_steady l k last) (fun _ y => by
      cases y
      exacts [Law.calls_iff.2 (run_none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _), trivial, trivial]) x hx t h
theorem host_spends (x t) (hx : ¬ mark l k last x) (h : Steady l k last t.2.2.2.2.1.2.lines) :
    Law.Spends keyedCall (host l k last x t) cap fun r _ => Steady l k last r.2.2.2.2.2.1.2.lines := by
  refine spends_via (c := onSide (onBelow (onSide (onBelow keyedCall)))) (fun z => ?_)
    (spends_via (c := onSide (onSide (onBelow (onSide (onBelow keyedCall))))) (fun z => ?_) ?_)
  · rcases z with e | (_ | (_ | _) | _) | _
    · exact e.elim
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
  · rcases z with e | _; exacts [e.elim, ⟨le_rfl, fun _ => trivial⟩]
  rcases over_host l k last (linkedK l k last) x t with ⟨a, u, e⟩ | ⟨y, f, hy, e⟩ <;> erw [e]
  · exact h
  erw [Committees.right_via]
  refine Law.spends_map.2 (spends_via (fun z => ?_) (linked_spends l k last y _ (mt hy hx) h))
  rcases z with e | _; exacts [e.elim, ⟨le_rfl, fun _ => trivial⟩]
theorem first_steady : Law.Spends (fun _ => false) ((game l k last).first ()) 0
    fun y _ => Steady l k last y.2.2.2.2.2.1.2.lines :=
  Quantum.yields_bind.2 (Setting.Answers.yields_right (Quantum.yields_bind.2 (Quantum.yields_all _ fun _ _ => nofun)))
omit l k last in
theorem counted : Counted := fun G α l k last d e₁ e₂ e₃ => by
  refine ⟨fun t => Steady l k last t.2.2.2.2.1.2.lines, fun _ => ?_, fun x t hx h => ?_, fun a t _ => ?_⟩
  · show Law.Spends keyedCall d.first _ _
    rw [e₂]
    exact spends_le (plain_spends (spends_via (c := fun _ => false)
      (fun z => by rcases z with e | _; exacts [e.elim, ⟨le_rfl, fun _ => trivial⟩]) (first_steady l k last))) (Nat.zero_le _)
  · show Law.Spends keyedCall (d.host x t) _ _
    rw [e₁]
    have := host_spends l k last x t hx h
    unfold cap at this
    exact this
  · show Law.Calls keyedCall (d.last a t) _
    rw [congrFun (congrFun e₃ a) t]
    generalize raise ((game l k last).last a t) = p
    exact Law.calls_mono (plain_none p) (Nat.zero_le _)
end MoulinUnaided.Whole.Real.Mark
