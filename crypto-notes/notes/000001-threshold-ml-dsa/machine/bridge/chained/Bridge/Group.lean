import Moulin.Game
/-- The commands of party i that need no consent: its set-up and the start of a batch. -/
def Bridge.Free {Q : Type} (i : Threshold.Moulin.Id) : Threshold.Moulin.Cmd Q → Prop
  | .make p | .start p .batch .. => p = i
  | _ => False
