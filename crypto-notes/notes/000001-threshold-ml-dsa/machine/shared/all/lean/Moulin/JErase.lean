import Moulin.JEraseB
import Moulin.JEraseC
/-! The erased run gives what is seen of a call, within its static cost. -/
namespace Threshold.Moulin
open Skel Lang

theorem erased_gives {code : Entry → Lang.Proc} {p : Lang.Proc} (hp : p.entryChecked = true) (hb : noPatch true p.body = true)
    (h0 : (p.head.env true).arr 0 = false) (O : Oracle) (pub sec inp msg priv coins : Bytes) (ws : List (List Nat))
    (hn : Ev.fault ∉ trace O p [pub, sec, inp, msg, priv, coins]) (hw : reveals (trace O p [pub, sec, inp, msg, priv, coins]) <+: ws) :
    Gives O (erased p pub inp msg sec.length priv.length coins.length ws)
      ((trace O p [pub, sec, inp, msg, priv, coins]).map (see (codeMachine code))) := by
  simp only [Proc.entryChecked, Bool.and_eq_true] at hp
  have hA : Agree (p.head.env true) [pub, sec, inp, msg, priv, coins]
      [pub, .replicate sec.length 0, inp, msg, .replicate priv.length 0, .replicate coins.length 0] := ⟨by simp, fun a ha => by
    match a with
    | 0 | 2 | 3 | _ + 6 => rfl
    | 1 => rw [hp.1.1.2] at ha; cases ha
    | 4 => rw [hp.1.2] at ha; cases ha
    | 5 => rw [hp.2] at ha; cases ha⟩
  unfold erased
  generalize [pub, List.replicate sec.length 0, inp, msg, List.replicate priv.length 0, List.replicate coins.length 0] = ins' at hA ⊢
  have six : [pub, sec, inp, msg, priv, coins].length = 6 := rfl
  generalize [pub, sec, inp, msg, priv, coins] = ins at hA hn hw six ⊢
  cases hfit : p.head.fits 0 (ins.map (·.length)) with
  | false => rw [trace_of_not_fits O p ins hfit] at hn; simp at hn
  | true =>
    have h6 : ¬ p.head.params.length ≠ 6 := by
      simp only [Head.fits, Bool.and_eq_true, beq_iff_eq, List.length_map] at hfit
      omega
    have hl : Low (p.head.env true) (p.head.frame [] (ins.map (·.toArray))) (p.head.frame [] (ins'.map (·.toArray))) :=
      Low.frame _ (SameLow.nil _ _)
        ⟨by simpa using congrArg List.length hA.1, fun i hi => by simp only [List.getElem?_map, hA.2 i (by simpa using hi)]⟩
        (by simpa [Function.comp_def] using hA.1)
    obtain ⟨ev, e, h⟩ := SimsM.exec (O := O) (code := code) p.body _ _ hp.1.1.1 hb (fun _ => h0) hl []
    have e' : trace O p ins = ev := by rw [trace_of_fits O p ins hfit]; exact e
    rw [e'] at hn hw ⊢
    obtain ⟨rest, rfl⟩ := hw
    rw [if_neg h6]
    split at h
    · obtain ⟨b, -, h⟩ := h
      exact (h rest []).map (·.2.2)
    · exact (h hn rest []).map (·.2.2)
theorem erased_budget {p : Lang.Proc} {n : Nat} (hn : p.cost = some n) (pub inp msg : Bytes)
    (sec priv coins : Nat) (ws : List (List Nat)) : (erased p pub inp msg sec priv coins ws).Budget (fun _ => 1) n := by
  unfold erased
  split
  · trivial
  · rename_i h
    have h6 : ([pub, List.replicate sec 0, inp, msg, List.replicate priv 0, List.replicate coins 0].map (·.toArray)).length =
      p.head.params.length := (Decidable.not_not.1 h).symm
    exact (Within.bind (k := 0) (f := fun r => .ret r.2.2) (P' := fun _ => True)
      (CostM.exec p.body (Sized.frame (under_none h6) _ _) hn (ws, []))
      fun _ _ => trivial).budget
end Threshold.Moulin
