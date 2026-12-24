import Sylvanite.Witness.PwYardSealed
import Sylvanite.Spec.Passwords.YardSealedOffline
/-! A thief of the record and the key tells the data key from its stand-in, with no online guess and the claim in force. -/
namespace Sylvanite.Witness.PwYardSealedOff
open Final Pw Pw.Yard Pw.Harden Impl.Pw PwYardSealed
open PwYardLive (shape rates desk cfg served bending)
local instance : Raid.Channel := .closed

noncomputable abbrev G (real : Bool) := keptOff shape rates [] (fun _ => true) real (fun (_ : Unit) _ => True)
noncomputable def shownOff (real : Bool) : List Op → World → Hon Unit Final.Bytes Unit (List Final.Bytes × World)
  | [], s => pure ([], s)
  | .answer d j src c :: l, s => do
    let (a, s) ← (G real).step (.answer d j src c) s
    Prod.map ((Out.key a.2).toList ++ ·) id <$> shownOff real l s
  | q :: l, s => do shownOff real l (← (G real).step q s).2

noncomputable def robberOff (real : Bool) : Hon Unit Final.Bytes Unit (Bool × World) := do
  let (_, s) ← shownOff real [.key, .key, .enrol (cfg 0 []) desk [] none] start
  let (a, s) ← (G real).step (served 0) s
  let (r, s) ← (G real).step (.steal []) s
  let (_, s) ← (G real).step (.corrupt 0) s
  let .ok (_, p, _) ← ((cfg 0 []).web s.1.book.keys >>= (verify shape · [] [7] r)).run | pure (false, s)
  let .ok o ← (verified p false [1]).run | pure (false, s)
  pure (Out.key a.2 = some o.secret, (G real).tick 1 s)

theorem robberOff_tells (r : Bool) : ((exec bending (robberOff r) (1, 0)).map fun o => (o.1.1, decide (o.1.2.2.Whole ∧ o.1.2.1.first.isNone ∧
    ¬ o.1.2.1.book.lost ∧ o.1.2.1.book.corrupt.map Prod.snd = [1] ∧ o.1.2.1.book.online = 0))) = some (r, true) := by
  cases r <;> decide +kernel

end Sylvanite.Witness.PwYardSealedOff
