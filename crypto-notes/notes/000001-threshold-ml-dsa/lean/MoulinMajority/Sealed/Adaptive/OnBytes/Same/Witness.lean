import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Statement
/-! # Controls: the claims on equal machines can fail

A change in one field of the formats changes a step, and a change of the committee that keeps shares changes the value at a point. So the premise on forms and the choice of the
static setting carry weight. The state in the first control is a process on a batch with no party, which no run reaches. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Moulin.Proof

/-- For forms that match, some form that reads the nonces in another way has a step that is not the static step. -/
def OtherNonces : Prop := ∀ (G : Setup) (C : Finset (Party G)) (V : Type) (D : MoulinMajority.Sealed.OnBytes.Form (G.static C) V) (D' : Form G V) (i : Party G), Matches D D' →
  ∃ nonces l, ∃ (d : MoulinMajority.Sealed.OnBytes.Desk (G.static C) V), ∃ x, d.up.step i { D' with wire := { D'.wire with nonces := nonces } } (upKept l) (upGiven x) ≠
    carried MoulinMajority.Sealed.OnBytes.Want.up downWant upStepped (d.step i D l x)
/-- A static setting with another committee gives another value at some point and some table. -/
def OtherHome : Prop := ∀ (G : Setup) (C : Finset (Party G)) (V : Type) (N : Setting G V) driver, (G.members N.home).Nonempty → ∀ home ≠ N.home,
  ∃ x, ¬ AtTables upOctet downOctet id ({ N.static C driver with home := home }.value x) (downPoint x <$> N.value x.up)
end MoulinMajority.Adaptive.Sealed.OnBytes
