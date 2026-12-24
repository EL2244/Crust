import Gyre.Async.Proof.Model.DealingWit

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def dealtToFour (σ : St) : Option (Header ℕ Z × List Z × List Z) :=
  σ.net.findSome? fun y => match y.x.2 with
    | .frame ⟨s, i, _, _, _, .deal H key item⟩ => if y.x.1 = 3 ∧ s = fourSid ∧ i = 1 then some (H, key, item) else none
    | _ => none

def ctxRow : Ctx Z Z ℕ := { ctxD with masked := fun _ _ _ _ _ x => [x (.a 1) - x (.mask 0)] }

theorem goodRow : ctxRow.Good := { goodFrom 3 with }

def offRowB (σ : St) : Bool :=
  (σ.procs[0]?).any fun x => x.has (.joined fourSid 1 []) && (x.dealtAt fourSid 1).any fun g =>
    x.has (.dealt fourSid g.1 g.2) && decide (g.2.b = 1 ∧ g.2 ≠ ctxRow.mkHeader fourSid 1 g.2.prev g.2.N g.1 [])

theorem not_hidden_of_offRow (σ : St) (h : offRowB σ = true) : ¬ ctxRow.DealingsHidden Faults.none σ := by
  intro hD
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  rw [Bool.and_eq_true] at h
  obtain ⟨g, -, h2⟩ := (Option.any_eq_true _ _).1 h.2
  rw [Bool.and_eq_true] at h2
  obtain ⟨hb, hne⟩ := of_decide_eq_true h2.2
  have hk := Ctx.Knows.dealOff (c := ctxRow) (F := Faults.none) (List.mem_of_getElem? hx) (of_decide_eq_true h.1)
    (of_decide_eq_true h2.1) fun k => hne k.2
  rw [hb] at hk
  exact (hD fourSid 1 1 2 (by decide) (by decide) (by decide)).1 (.ptOfDealing hk)

def rowRead (σ : St) (p : Z → Z → Bool) : Bool :=
  (dealtToFour σ).any fun g =>
    let v := g.1.masked.headD 0
    let own := ctxRow.ptFrom fourSid 1 g.1 4 g.2.1 g.2.2 (.a 1)
    p (51 * (v + own)) (ctxRow.truePt fourSid 2 1 g.1 (.a 1)) &&
      p (76 * (v + 3 * own)) (ctxRow.truePt fourSid 3 1 g.1 (.a 1))

def dealsToFour : List (St → List Ac) := [joinBy fourSid [0], fun _ => [sentBy fourSid 4 0 .hello, dealBy fourSid 1 0]]

theorem dealingsHidden_needs_rowMask : ctxRow.Fails (Faults.only .dealNoMasks) (ctxRow.DealingsHidden Faults.none) :=
  fails_of_run goodRow (preFrom 3) (ps := dealsToFour)
    (t := fun σ => offRowB σ && rowRead σ fun a b => decide (a = b)) (by decide +kernel)
    fun σ h => not_hidden_of_offRow σ (Bool.and_eq_true_iff.1 h).1

def offItemB (σ : St) : Bool :=
  σ.net.any fun y => match y.x.2 with
    | .frame ⟨s, i, _, l, _, .deal H _ item⟩ => decide (s = fourSid ∧ i = 1 ∧ l = 4) &&
        σ.procs.all fun x => x.mem.all fun z => match z with
          | .dealt _ ks _ => x.mem.all fun w => match w with
            | .joined _ _ sh => decide (item ≠ ctxD.mkItem s i H.prev H.N ks sh l)
            | _ => true
          | _ => true
    | _ => false

theorem dealingsHidden_needs_pads : ctxD.Fails (Faults.only .dealNoPad) (ctxD.DealingsHidden Faults.none) := by
  refine fails_from (ps := dealsToFour) (p := offItemB) (by decide +kernel) fun σ h hD => ?_
  obtain ⟨⟨pid, p, q, m⟩, hy, h⟩ := List.any_eq_true.1 h
  dsimp only at h
  split at h
  · rw [Bool.and_eq_true] at h
    refine (hD fourSid 1 1 2 (by decide) (by decide) (by decide)).1 (.ptOfDealing ?_)
    obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true h.1
    exact Ctx.Knows.dealFrameOff (c := ctxD) (F := Faults.none) ⟨_, hy, rfl⟩ rfl
      fun ⟨x, hx, sh, ks, hj, hd, _, hi⟩ =>
        of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h.2 x hx) _ hd) _ hj) hi
  · cases h

end BoxD

end Gyre.Async
