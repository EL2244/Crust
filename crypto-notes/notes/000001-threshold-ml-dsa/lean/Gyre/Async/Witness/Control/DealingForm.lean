import Gyre.Async.Proof.Model.Iface
import Gyre.Async.Witness.Control.BoxD

namespace Gyre.Async

namespace BoxD

open Gyre.Async.Wit

def badNB (σ : St) : Bool :=
  (σ.procs[0]?).any fun x => x.has (.joined fourSid 1 []) && (x.dealtAt fourSid 1).any fun g =>
    x.has (.dealt fourSid g.1 g.2) && decide (g.2.b = 1) && !nOk fourSid 1 g.2.N &&
      decide (ctxD.dealPt fourSid 1 [] g.2.N g.1 [] (.a 0) 4 = ctxD.dealTot fourSid 1 [] g.2.N g.1 [] (.a 0))

theorem dealingsHidden_needs_N : ctxD.Fails (Faults.only .dealAnyN) (ctxD.DealingsHidden Faults.none) := by
  refine fails_from (ps := [joinBy fourSid [0], fun _ => [dl 0 (.deal fourSid 1 (keys 0) [])]]) (p := badNB)
    (by decide +kernel) fun σ h hD => ?_
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  rw [Bool.and_eq_true] at h
  obtain ⟨g, -, h2⟩ := (Option.any_eq_true _ _).1 h.2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  have hk := Ctx.Knows.dealOff (c := ctxD) (F := Faults.none) (List.mem_of_getElem? hx) (of_decide_eq_true h.1)
    (of_decide_eq_true h2.1.1.1) fun k => by rw [h2.1.2] at k; cases k.1
  rw [of_decide_eq_true h2.1.1.2] at hk
  exact (hD fourSid 1 1 2 (by decide) (by decide) (by decide)).1 (.ptOfDealing hk)

def allTestWith (H : Header ℕ Z) (items : ℕ → List Z) : List (St → List Ac) :=
  opening4 ([0, 1, 2].map fun a => sentBy fourSid 4 a (.deal H (Ctx.keyOf (keys 3) (a + 1)) (items (a + 1)))) ++
  [fun σ => each fun a => testBy σ fourSid 1 a ([1, 2, 3, 4].erase (a + 1))] ++ (holding4 (allSays H)).take 1

def noNHd : Header ℕ Z := ctxD.mkHeader fourSid 4 [] [] (keys 3) []

theorem oneFamily_needs_N : ctxD.Fails (Faults.only .goodAnyN) (ctxD.OneFamily Faults.none) :=
  fails_from (ps := allTestWith noNHd (ctxD.mkItem fourSid 4 [] [] (keys 3) [])) (p := offPtsB ctxD fourSid 4 noNHd 2)
    (by decide +kernel) not_oneFamily

def longFrame : List Z × List Z := (Ctx.keyOf (keys 3) 3 ++ [1], ctxD.mkItem fourSid 4 [] [1] (keys 3) [] 3)

theorem keysBound_needs_lengths : ctxD.Fails (Faults.only .goodAnyLength) ctxD.KeysBound := by
  refine fails_from (ps := [joinBy fourSid [0, 1, 2], fun _ =>
      [sentBy fourSid 4 2 (.deal (fourHd fourSid) longFrame.1 longFrame.2), dl 2 (.good fourSid 4 (fourHd fourSid))]])
    (p := fun σ => (σ.procs[2]?).any fun x => x.has (.joined fourSid 3 []) &&
      x.has (.good fourSid 4 (fourHd fourSid) longFrame.1 longFrame.2)) (by decide +kernel) fun σ h hK => ?_
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  rw [Bool.and_eq_true] at h
  exact absurd ((hK x (List.mem_of_getElem? hx) _ _ _ (of_decide_eq_true h.1)).1 _ _ _ _ (of_decide_eq_true h.2)
    (by decide)).1 (by decide +kernel)

theorem countedGood_needs_doneTest : ctxD.Fails (Faults.only .doneUntested) (ctxD.CountedGood Faults.none) :=
  fails_from (ps := oneTests [0, 1, 2]) (p := fewGoodB Faults.none (fourHd fourSid)) (by decide +kernel)
    not_countedGood

def madeUp : List Shape := [⟨2, false, 77⟩]

def madeUpHd : Header ℕ Z := ctxD.mkHeader fourSid 4 madeUp [1] (keys 3) []

def madeUpPhases : List (St → List Ac) :=
  opening4 [] ++ [fun σ => each fun a => testBy σ fourSid 1 a ([1, 2, 3].erase (a + 1))] ++ holding4 (calmSays false) ++
  [fun _ => each fun a => [ar a (.fallback fourSid), dealBy fourSid 2 a, sentBy fourSid 4 a
      (.deal madeUpHd (Ctx.keyOf (keys 3) (a + 1)) (ctxD.mkItem fourSid 4 madeUp [1] (keys 3) [] (a + 1)))],
    fun σ => each fun a => testBy σ fourSid 2 a ([1, 2, 3, 4].erase (a + 1)),
    fun σ => [.read 0 0 (.deal fourSid 2 (lastOf σ fourSid 2 [1, 2, 3] ++ [(4, saidBy fourSid 2 4 1
        (([0, 1, 2].map fun a => some ⟨hdOf σ fourSid 2 a, true, false⟩) ++ [some ⟨madeUpHd, true, false⟩]))])),
      .loc 0 (.echo fourSid (.deal 2))]]

def madeUpB (σ : St) : Bool :=
  (someB σ fun y => match y with
    | .echoed (.deal s b sts) => decide (s = fourSid ∧ b = 2 ∧ (4, madeUpHd) ∈ Ctx.counted Faults.none s 2 sts)
    | _ => false) &&
  σ.procs.all fun x => x.mem.all fun y => match y with
    | .held (.deal s b D) => decide (s = fourSid ∧ b = 1 → [ctxD.shape Faults.none s 1 D] ≠ madeUp)
    | _ => true

theorem countedGood_needs_prev : ctxD.Fails (Faults.only .goodAnyPrev) (ctxD.CountedGood Faults.none) := by
  refine fails_from (ps := madeUpPhases) (p := madeUpB) (by decide +kernel) fun σ h hC => ?_
  rw [madeUpB, Bool.and_eq_true] at h
  obtain ⟨y, hy, h1⟩ := someB_sound h.1
  split at h1
  · obtain ⟨rfl, rfl, hm⟩ := of_decide_eq_true h1
    obtain ⟨-, Ds, hp, hh⟩ := hC _ _ _ hy _ hm
    have hl : Ds.length = 1 := by
      have := congrArg List.length hp
      simpa [Ctx.shapes, madeUpHd, Ctx.mkHeader, madeUp] using this.symm
    obtain ⟨D, rfl⟩ := List.length_eq_one_iff.1 hl
    obtain ⟨x, hx, hD⟩ := hh 0 D rfl
    exact of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h.2 x hx) _ hD) ⟨rfl, rfl⟩ hp.symm
  · cases h1

end BoxD

end Gyre.Async
