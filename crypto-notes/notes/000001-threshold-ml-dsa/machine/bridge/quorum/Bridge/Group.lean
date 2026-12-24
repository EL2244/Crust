import Moulin.Game
/-- The commands of party i that need no consent: its set-up, the start of a batch and a call of a dispute. -/
def Bridge.Free {Q : Type} (i : Threshold.Moulin.Id) : Threshold.Moulin.Cmd Q → Prop
  | .make p | .start p .batch .. | .hear p _ => p = i
  | _ => False
