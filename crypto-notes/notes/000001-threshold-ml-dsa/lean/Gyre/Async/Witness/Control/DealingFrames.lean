import Gyre.Async.Witness.Control.BoxDSix

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def otherKeyB (σ : St) : Bool :=
  σ.net.any fun y => match y.x.2 with
    | .frame ⟨s, i, _, l, _, .deal _ key _⟩ =>
      decide (y.x.1 = 3 ∧ s = fourSid ∧ i = 1 ∧ l = 4 ∧ key = Ctx.keyOf (keys 0) 2) &&
        σ.procs.all fun x => x.mem.all fun z => match z with
          | .dealt _ ks _ => decide (key ≠ Ctx.keyOf ks 4)
          | _ => true
    | _ => false

theorem dealingsHidden_needs_ownKey : ctxD.Fails (Faults.only .dealWrongKey) (ctxD.DealingsHidden Faults.none) := by
  refine fails_from (ps := [joinBy fourSid [0], fun _ => [sentBy fourSid 4 0 .hello, dealBy fourSid 1 0]])
    (p := otherKeyB) (by decide +kernel) fun σ h hD => ?_
  obtain ⟨⟨pid, p, q, m⟩, hy, h⟩ := List.any_eq_true.1 h
  dsimp only at h
  split at h
  · rw [Bool.and_eq_true] at h
    obtain ⟨-, rfl, rfl, rfl, -⟩ := of_decide_eq_true h.1
    refine (hD fourSid 1 1 2 (by decide) (by decide) (by decide)).1 (.ptOfDealing
      (Ctx.Knows.dealFrameOff (c := ctxD) (F := Faults.none) ⟨_, hy, rfl⟩ rfl fun ⟨x, hx, _, ks, _, hd, hk, _⟩ => ?_))
    exact of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h.2 x hx) _ hd) hk
  · cases h

def unpassedPhases : List (St → List Ac) :=
  helpedSix.take 6 ++ [fun _ => [sentBy sixSid 6 3 (.deal badSix [0, 0, 0] (zeroItem ctxSix sixSid 6 badSix 4)),
    dl 3 (.help sixSid 1 6)]]

def unpassedB (σ : St) : Bool :=
  σ.net.any fun y => match y.x.2 with
    | .frame ⟨s, h, _, _, _, .help i b k _⟩ => decide (s = sixSid) &&
        σ.procs.all fun x => x.mem.all fun z => match z with
          | .held (.deal _ _ D) => (Ctx.countedAt Faults.none s b D i).all fun H => !ctxSix.agree s i H h k
          | _ => true
    | _ => false

theorem dealingsHidden_needs_helperTest :
    ctxSix.Fails (Faults.only .helpUnpassed) (ctxSix.DealingsHidden Faults.none) := by
  refine fails_from (ps := unpassedPhases) (p := unpassedB) (by rw [playK_steps]; decide +kernel) fun σ h hD => ?_
  obtain ⟨⟨pid, p, q, m⟩, hy, h⟩ := List.any_eq_true.1 h
  dsimp only at h
  split at h
  · rw [Bool.and_eq_true] at h
    obtain rfl := of_decide_eq_true h.1
    refine (hD sixSid 1 1 2 (by decide) (by decide) (by decide)).1 (.ptOfDealing
      (Ctx.Knows.helpOff (c := ctxSix) (F := Faults.none) ⟨_, hy, rfl⟩ rfl
        fun ⟨D, H, key, item, ⟨x, hx, hd⟩, hc, hp, hk, _⟩ => ?_))
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 h.2 x hx) _ hd
    simp only [Ctx.pass, Ctx.totalOk, Bool.and_eq_true] at hp
    dsimp only at h2 hc hk
    rw [hc, Option.all_some, hk, hp.1.1.1.1.1.2] at h2
    cases h2
  · cases h

end BoxD

end Gyre.Async
