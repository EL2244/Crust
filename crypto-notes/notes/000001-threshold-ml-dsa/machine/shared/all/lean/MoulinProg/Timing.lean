import MoulinProg.Ship
/-! Timing in the form with a simulator, which keeps its meaning where the revealed values fix the secrets. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.JCode
/-- All that a call of p reveals, plainly printed values included, is the output of the erased run of p, which has the public inputs,
the lengths of the secret ones, and the public parts of reveals, commits and replies. -/
def Simulated (p : Proc) : Prop := ∀ (O : Oracle) (pub sec inp msg priv coins : Bytes),
  let ins := [pub, sec, inp, msg, priv, coins]
  Ev.fault ∉ trace O p.loud ins →
    ((eraseEntry p.loud pub inp msg sec.length priv.length coins.length).feedO O ((marks O p ins).map outside)).1 =
      (trace O p.loud ins).map outside
theorem simulated_of {p : Proc} (h : p.entryChecked = true) : Simulated p := fun O pub sec inp msg priv coins hn => by
  have k : Keeps outside := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have a := eraseEntry_follows (Proc.loud_checked h) O pub sec inp msg priv coins k hn
  unfold Sim.Follows at a
  rw [marks_map k hn] at a
  rw [← Proc.loud_marks O p]
  exact a
/-- It holds of the printed entries, with Keccak linked. -/
theorem simulated (p : Proc) (hp : p ∈ JCode.shipped) : Simulated p := simulated_of (List.all_eq_true.1 shipped_checked p hp)
end Threshold.MoulinProg
