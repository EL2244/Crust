import Block.Proof.First.Up
import Block.Sets.Statement
import Block.Sets.Proof.Middle
import Block.Sets.Proof.Deliver
import Block.Proof.Linear
/-! # The state of the scheme as a function of the state of the middle game -/
noncomputable section
namespace Block.Sets.Middle
open Block.Middle
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open _root_.Block.Core (Secrets)
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable (g : Table) (bad : ℕ → Prop) (u : Secrets) (b : Prep)

def tot (t : Task) (sid : ℕ) : Totals := match t with
  | .batch _ _ _ k => ⟨0, (u.batch sid).total (row sid), 0, fun a => ((u.batch sid).tries a).e⟩
  | _ => ⟨(u.keying sid).total u.s, 0, (u.keying sid).wide, 0⟩
def lift (t : Task) (sid j : ℕ) (f : Fetched) : Fetched := f.raise bad t (moves bad u t) (tot u t sid) j
def upPrep : Prep := { b with drawn := fun sid => (b.drawn sid).map fun f j => lift bad u (taskOf b sid) sid j (f j) }
def upMachine (i : ℕ) (m : Machine) : Machine :=
  { m with got := fun sid new => if (i, sid, new) ∈ b.fetched then lift bad u (taskOf b sid) sid i (m.got sid new) else m.got sid new }
/-- The true sum less the sum on zero values, where `i₀` sent `x`. -/
def truthOn (p : Place) (x : Val) : Val := truth g bad u b { Board.init rounds with sent := fun _ _ => some x } p
def gap (p : Place) (j : ℕ) (x : Val) : Val := gapLoad bad u p j +
  if j = p.task.lead bad then truthOn g bad u b p x - ∑ i ∈ honest bad p.task.S, gapLoad bad u p i else 0
def gapCheck (p : Place) (j : ℕ) : F := if j = p.task.lead bad then truthCheck g u p else 0
def upBoard (B : Board rounds) : Board rounds :=
  { B with sent := fun a j => (B.sent a j).map fun x => x + gap g bad u b a.1 j x
           vowed := fun a j => (B.vowed a j).map (· + gapCheck g bad u a.1 j) }
theorem truth_eq (B : Board rounds) (p : Place) :
    truth g bad u b B p = truthOn g bad u b p ((B.sent p.at (p.task.lead bad)).getD 0) := rfl

/-! ## Facts on the resources -/
structure PrepFacts : Prop where
  fit : ∀ sid t N, b.named sid = some (t, N) → t.Fit bad
  fetched : ∀ i sid new, (i, sid, new) ∈ b.fetched → (b.drawn sid).isSome
  drawn : ∀ sid f, b.drawn sid = some f → ∃ t N, b.named sid = some (t, N) ∧ (∀ o ∈ t.old, (b.drawn o).isSome) ∧
    ∀ o h S k, t = .batch o h S k → ∀ j, u.y sid j = ((setOf sid).attempt ((u.batch sid).tries j).x 0 0
      (-(f (t.lead bad)).nonce (t.first (t.lead bad)) j) ((u.batch sid).tries j).e).y

variable {g bad u b}
variable {B : Board rounds}
theorem sum_up (P : PrepFacts bad u b) (F : BoardFacts b B) (a : rounds.At) :
    ((upBoard g bad u b B).look bad (.sum a)).1 = sum g bad u b B a := by
  simp only [sum, Board.look, Channels.total, upBoard, Option.isSome_map]
  split_ifs with h k
  · obtain ⟨e, N, hN⟩ := k
    have hon := fit_honest (P.fit _ _ _ hN)
    have S : a.2 = a.1.task.S := congrArg Prod.snd e
    refine congrArg some ?_
    rw [sum_congr rfl fun j hj => show ((B.sent a j).map fun x => x + gap g bad u b a.1 j x).getD 0 =
      (B.sent a j).getD 0 + (gapLoad bad u a.1 j + if j = a.1.task.lead bad then truth g bad u b B a.1 -
        ∑ i ∈ honest bad a.1.task.S, gapLoad bad u a.1 i else 0) from ?_, sum_add_distrib, sum_add_distrib, S, honest,
      sum_lead hon, add_sub_cancel]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h j hj)
    rw [hx, truth_eq, ← e]
    by_cases l : j = a.1.task.lead bad
    · rw [← l, hx]; simp only [gap, ← l, Option.map_some, Option.getD_some]
    · simp only [gap, if_neg l, Option.map_some, Option.getD_some]
  · refine congrArg some (sum_congr rfl fun j hj => absurd (F.sent a j (h j hj)).1 k)
  all_goals rfl
theorem check_up (P : PrepFacts bad u b) (F : BoardFacts b B) (a : rounds.At) :
    (upBoard g bad u b B).check bad a = check g bad u b B a := by
  show Channels.total bad a.2 (fun j => (B.counted a j).isSome) (fun j => (B.vowed a j).map (· + gapCheck g bad u a.1 j)) =
    (Channels.total bad a.2 (fun j => (B.counted a j).isSome) (B.vowed a)).map _
  unfold Channels.total
  by_cases h : ∀ j ∈ honest bad a.2, (B.counted a j).isSome
  swap; · rw [if_neg h, if_neg h]; rfl
  rw [if_pos h, if_pos h, Option.map_some]
  split_ifs with k
  · obtain ⟨e, N, hN⟩ := k
    have hon := fit_honest (P.fit _ _ _ hN)
    have S : a.2 = a.1.task.S := congrArg Prod.snd e
    refine congrArg some ?_
    rw [sum_congr rfl fun j hj => show ((B.vowed a j).map (· + gapCheck g bad u a.1 j)).getD 0 =
      (B.vowed a j).getD 0 + if j = a.1.task.lead bad then truthCheck g u a.1 else 0 from ?_, sum_add_distrib, S, honest, sum_lead hon]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (F.counted a j (h j hj))
    rw [hx]; rfl
  · refine congrArg some (sum_congr rfl fun j hj => absurd (F.vowed a j (F.counted a j (h j hj))).1 k)
variable {i : ℕ} {a : rounds.At}
theorem send_up {x x' : Val} (e : x' = x + gap g bad u b a.1 i x) :
    ((upBoard g bad u b B).act bad i (.send a x')).2 = upBoard g bad u b (B.act bad i (.send a x)).2 := by
  simp only [Board.act, upBoard, Option.map_eq_none_iff, e]
  split_ifs
  · rw [← map_put B.sent (fun a j x => x + gap g bad u b a.1 j x)]
  · rfl
theorem commit_up {x x' : F} (e : x' = x + gapCheck g bad u a.1 i) :
    ((upBoard g bad u b B).act bad i (.commit a x')).2 = upBoard g bad u b (B.act bad i (.commit a x)).2 := by
  simp only [Board.act, upBoard, e]
  split_ifs
  · rw [← map_put B.vowed (fun a j x => x + gapCheck g bad u a.1 j)]
  · rfl
theorem release_up : (upBoard g bad u b B).act bad i (.release a) =
    ((B.act bad i (.release a)).1, upBoard g bad u b (B.act bad i (.release a)).2) := by
  simp only [Board.act, upBoard, Option.isSome_map]
  split
  · split_ifs <;> rfl
  · rfl
end Block.Sets.Middle
