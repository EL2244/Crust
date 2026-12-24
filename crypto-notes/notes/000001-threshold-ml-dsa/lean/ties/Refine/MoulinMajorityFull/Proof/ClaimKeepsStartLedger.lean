import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartList
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartLive
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}

def _root_.MoulinMajority.Approvals.Grant.toG (g : Grant G) : Grant' := ⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩

theorem spend_agrees (L : Ledger G) (gs : List (Grant G)) (h : Party G) (p : ℕ) (joins : Bool) (nm new : Bytes)
    (e : (L.grants.filter fun x => x.1 = h ∧ x.2.1 = p).map (·.2.2) = (gs.filter (·.host = h)).map Grant.toG) :
    (L.spend h p joins nm new).spent =
        ((gs.find? fun g => g.host = h ∧ g.joins = joins ∧ g.r.name = nm ∧ g.new = new).map fun g => (h, g.toG)).toList ++
          L.spent ∧
      ((L.spend h p joins nm new).grants.filter fun x => x.1 = h ∧ x.2.1 = p).map (·.2.2) =
        (((gs.find? fun g => g.host = h ∧ g.joins = joins ∧ g.r.name = nm ∧ g.new = new).elim gs gs.erase).filter
          (·.host = h)).map Grant.toG := by
  let P : Party G × ℕ × Grant' → Bool := fun x => decide (x.1 = h ∧ x.2.1 = p)
  let Q : Grant G → Bool := fun g => decide (g.host = h)
  let R : Grant' → Bool := fun gr => decide (gr.joins = joins ∧ gr.called = nm ∧ gr.new = new)
  have hA : (fun x : Party G × ℕ × Grant' => decide (x.1 = h ∧ x.2.1 = p ∧ x.2.2.joins = joins ∧ x.2.2.called = nm ∧
      x.2.2.new = new)) = fun x => P x && R x.2.2 := by
    funext x; simp only [P, R, Bool.decide_and, Bool.and_assoc]
  have hB : (fun g : Grant G => decide (g.host = h ∧ g.joins = joins ∧ g.r.name = nm ∧ g.new = new)) =
      fun g => Q g && R g.toG := by
    funext g; simp only [Q, R, Grant.toG, Bool.decide_and]
  have hf := find_filter_map L.grants gs P Q (·.2.2) Grant.toG R e
  unfold Ledger.spend
  rw [hA, hB]
  cases ha : L.grants.find? (fun x => P x && R x.2.2) with
  | none =>
    rw [ha] at hf
    cases hb : gs.find? (fun g => Q g && R g.toG) with
    | none => simp only; exact ⟨rfl, e⟩
    | some b => rw [hb] at hf; cases hf
  | some a =>
    rw [ha] at hf
    cases hb : gs.find? (fun g => Q g && R g.toG) with
    | none => rw [hb] at hf; cases hf
    | some b =>
      rw [hb] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      have ha1 : a.1 = h := by have := List.find?_some ha; simp only [P, R, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1
      dsimp only [Option.elim]
      refine ⟨?_, erase_filter_map L.grants gs P Q (·.2.2) Grant.toG R e ha hb⟩
      simp only [Option.map_some, Option.toList_some, List.singleton_append, ← hf]

theorem files_same_start (L : Ledger G) (e : Logged G) (hd : L.disks e.host = e.disk) : L.files e = L := by
  obtain ⟨ap, gr, ru, sp, op, wa, vo, di, wr⟩ := L
  simp only [Ledger.files] at hd ⊢
  simp only [Ledger.mk.injEq, true_and]
  refine ⟨by rw [← hd]; exact Function.update_eq_self _ _, ?_⟩
  funext h' a
  by_cases e1 : h' = e.host
  · rw [e1, Function.update_self, hd]; cases e.disk a <;> simp
  · simp only [Function.update_of_ne e1]

def spendArgs (new : Bool) (qs : List Bytes) : Option (Bool × Bytes × Bytes) :=
  if new then some (true, qs.getD 5 [], qs.getD 6 [])
  else if qs.getD 1 [] = [1] then some (true, [], qs.getD 3 [])
  else if qs.getD 1 [] = [3] then some (false, qs.getD 5 [], qs.getD 6 [])
  else none

theorem ledger_started (X : Tables) (L : Ledger G) (e : Logged G) (new : Bool) (dd : Bytes) (r : Handle) (m : Option Bytes)
    (qs : List Bytes) (hc : e.call = liveCall new dd) (hs : e.shown = .started (some r) m) (hd : L.disks e.host = e.disk)
    (hq : decodeParts dd = some qs) :
    Ledger.step X L e = match spendArgs new qs with
      | some a => ({ L with runs := (e.host, e.proc, r, dd) :: L.runs } : Ledger G).spend e.host e.proc a.1 a.2.1 a.2.2
      | none => { L with runs := (e.host, e.proc, r, dd) :: L.runs } := by
  unfold Ledger.step
  rw [files_same_start L e hd, hc]
  cases new
  · simp only [liveCall, Bool.false_eq_true, if_false, hs, hq, spendArgs]
    split_ifs <;> rfl
  · simp only [liveCall, if_true, hs, hq, spendArgs]
end Refine.MoulinMajorityFull
