import Gyre.Async.Witness.Control.OutBase

namespace Gyre.Async

namespace Wit

theorem fails_of_started {F : Faults} {ps : List (St → List Ac)} {js cs : List ℕ} (hs : positionSet 4 (js ++ cs) = true)
    (hl : (js ++ cs).length = 3) (hc : ∀ j ∈ cs, ctx.honest' keygenSid j = false)
    (h : playK ctx F ps State.init (fun σ => noLuckIn ctx σ && (joinedB σ keygenSid && startedB σ js)) = true) :
    ctx.Fails F (ctx.SharesTotal Faults.none) ∧ ctx.Fails F (ctx.KeyHidden Faults.none) := by
  have key : ∀ σ, (joinedB σ keygenSid && startedB σ js) = true →
      ¬ ctx.SharesTotal Faults.none σ ∧ ¬ ctx.KeyHidden Faults.none σ := fun σ k => by
    rw [Bool.and_eq_true] at k
    exact not_of_three (joinedB_sound k.1) hs hl fun j hj =>
      (List.mem_append.1 hj).elim (startedB_sound k.2 j) fun e => .sharePosition (hc j e)
  exact ⟨fails_of_run good preFree h fun σ k => (key σ k).1, fails_of_run good preFree h fun σ k => (key σ k).2⟩

def shortFix : List (St → List Ac) := keygenAcked ++ fixAndStart fun σ => (acksOf σ keygenSid).take 1 ++ [fourAcks 0]

theorem key_needs_fixCount : ctx.Fails (Faults.only .fixShort) (ctx.SharesTotal Faults.none) ∧
    ctx.Fails (Faults.only .fixShort) (ctx.KeyHidden Faults.none) :=
  fails_of_started (ps := shortFix) (js := [2, 3]) (cs := [4]) (by decide) rfl (by decide) (by decide +kernel)

def repeatFix : List (St → List Ac) := keygenStart ++ fixAndStart fun _ => [fourAcks 0, fourAcks 0, fourAcks 0]

theorem key_needs_fixPositions : ctx.Fails (Faults.only .fixRepeats) (ctx.SharesTotal Faults.none) ∧
    ctx.Fails (Faults.only .fixRepeats) (ctx.KeyHidden Faults.none) :=
  fails_of_started (ps := repeatFix) (js := [1, 2, 3]) (cs := []) (by decide) rfl (by decide) (by decide +kernel)

end Wit

end Gyre.Async
