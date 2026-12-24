import Gyre.Async.Witness.Control.EndsDegree

namespace Gyre.Async

namespace Wit

def keygenShort : Sd := ⟨⟨0, .keygen, committee1, 5, 1, [some 0, some 1, some 2, none]⟩, []⟩

def shortPhases : List (St → List Ac) :=
  [fun _ => each fun a => [.start a 0]] ++
  joining (fun _ => keygenShort) [.committee committee1, .task .keygen 5 none committee1 committee1] ++ dealing (fun _ => keygenShort) ++
  giving (fun _ => keygenShort) 4 ++
  deciding (fun _ => keygenShort) .fix (fun σ => .fix keygenShort
    ((acksOf σ keygenShort).take 2 ++ [(4, 0, [(0, 0), (0, 0), (0, 0)])])) ++
  opening (fun _ => keygenShort) .coms

def keyFromShares (σ : St) (s : Sd) : Option Z :=
  (σ.procs[0]?).bind fun x => (x.openedAt s .coms).bind fun cs => (cs[8 * s.chunks']?).map fun y =>
    51 * (5 * y - 3 * (2 * giveFrom σ s 4 0 - giveFrom σ s 4 1))

theorem short_run : playK (ctxE false plan0) (Faults.only .runNoResult) shortPhases State.init
    (fun σ => noLuckIn (ctxE false plan0) σ && (keyB σ keygenShort .give &&
      decide (keyFromShares σ keygenShort = some (wiresAt keygenShort (fun _ => 0) (.a 1 0 0))))) = true := by
  decide +kernel

theorem short_none {σ : St} (pub : Pub ℕ Z) : ¬ (ctxE false plan0).Prescribed Faults.none σ keygenShort .give pub := by
  intro h
  have := h.2.2.2.2.2
  have hd : keygenShort.d' = 2 := rfl
  have hk : keygenShort.hd.kind = .keygen := rfl
  simp [Ctx.runsOn, ctxE, circE, Faults.none, hd, hk] at this

theorem keyHidden_needs_resultValues : (ctxE false plan0).Fails (Faults.only .runNoResult)
    ((ctxE false plan0).KeyHidden Faults.none) :=
  fails_of_run goodE preFreeE short_run fun _ h => not_keyHidden_of_sent (Bool.and_eq_true_iff.1 h).1 short_none

end Wit

end Gyre.Async
