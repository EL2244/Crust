import Processor.JoinTr
import Processor.ReplaceFacts
import Orc.PointTools
import Orc.GenHideB
import Orc.Read
import Routines.Proof.Hint
import Lang.CostErase
import Lang.CostBudget
import Orc.RunOut
import Lang.Link
import Lang.LogicRefl
import Lang.CNames
import Lang.CTime
/-! The erased run. -/
namespace MlDsa.Processor
open Lang

/-- The erased run rebuilds the trace from its marks, and reads nothing after them. -/
theorem erase_ends {p : Proc} (hp : p.entryChecked = true) (O : Oracle) (inp msg priv coins : Bytes) (t : Events)
    (e : t = trace O p [inp, msg, priv, coins]) (hn : Ev.fault ∉ t) (rest : Lang.Seen) :
    ((eraseEntry p inp msg priv.length coins.length).feedO O ((noLeak t).map outside ++ rest)).1 = t.map outside := by
  simp only [Proc.entryChecked, Bool.and_eq_true] at hp
  cases hfit : p.head.fits 0 ([inp, msg, priv, coins].map (·.length)) with
  | false => rw [e, trace_of_not_fits O p _ hfit] at hn; simp at hn
  | true =>
    have hl : Low (p.head.env true) (p.head.frame [] ([inp, msg, priv, coins].map (·.toArray)))
        (p.head.frame [] ([inp, msg, .replicate priv.length 0, .replicate coins.length 0].map (·.toArray))) :=
      Low.frame _ (SameLow.nil _ _) ⟨rfl, fun i hi => by
        have hi : (p.head.env true).arr i = false := by simpa using hi
        match i with
        | 0 | 1 | _ + 4 => rfl
        | 2 => rw [hp.1.2] at hi; cases hi
        | 3 => rw [hp.2] at hi; cases hi⟩ (by simp)
    obtain ⟨ev, e', h⟩ := Sims.exec (O := O) keeps_outside p.body _ _ hp.1.1 hl []
    obtain rfl : t = ev := by rw [e, trace_of_fits O p _ hfit]; exact e'
    split at h
    · obtain ⟨b, -, h⟩ := h
      simpa [eraseEntry, erase] using h (fun _ => .done) rest
    · exact h hn _ rest

variable {ε : Type} {B : Binary ε} {code : ε → Proc}
theorem Call.Ready.flags {e P ins j i j' i' s} (r : (B.call code e P ins j i).Ready s ins) :
    (B.call code e P ins j' i').Ready s ins := { r with }

end MlDsa.Processor
