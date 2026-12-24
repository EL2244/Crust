import Refine.GlazeLevers.Statement
import Refine.GlazeLevers.Statement.History
/-! # Marks reach the disk before a verdict shows (the rule on marks of specs/glaze-lasting-levers.md)

A failed test of a partner is a free try at a secret digit unless its mark is on the disk before anything shows the verdict. These claims are on one load that
all signers of a party pass through, one call at a time. The host calls written only after it has stored the bytes of the write. A second load, a disk that
loses or rolls back a write, and time are outside. -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite)
open GlazeLasting.Sign (Premises)
open glaze_lasting.error (Abort)
open Common (Bytes)
open Glaze (Words64)
open GlazeJoined (setting keyOf)

/-- What the calls so far show of a signer: the load of its pool, the count of blocks, whether the toss seed stands and whether a step waits. -/
def Signer.face (s : Signer) : Option (ℕ × ℕ × Bool × Bool) :=
  s.pool.map fun p => (p.run.load, p.state.length, p.run.toss.isSome, p.waiting.isSome)
/-- The names of a load. Marks, digits and keys are no part of them. -/
def names (l : Loaded) : Bytes × Bytes × ℕ := (l.store.name, l.keys, l.load)

/-- **While a write is owed, no call shows a mark or a verdict.** In the text, two signers with one face on two loads with the same names give one result, a
refusal or nothing, whatever their marks, digits and waiting verdicts. The loads stay, and the faces stay equal. -/
def Unshown : Prop := ∀ [Ext] H S C O Γ κ (s s' : Signer) (l l' : Loaded) c, l.owed → l'.owed → s.face = s'.face → names l = names l' →
  ∃ r t t', s.step H S C O Γ κ l c = some (r, t, l) ∧ s'.step H S C O Γ κ l' c = some (r, t', l') ∧ t.face = t'.face ∧ (r = .ok .done ∨ ∃ e, r = .error e)
/-- **The same of the code**, under the premises of Signs. -/
def Quiet : Prop := ∀ [Ext], Words64 → ∀ g A Φ K, Premises g A Φ K → ∀ s σ s' σ' L l L' l', SignerIs g A Φ K s σ → SignerIs g A Φ K s' σ' →
  IsLoaded L l → IsLoaded L' l' → σ.On (keyOf g A K) l → σ'.On (keyOf g A K) l' → l.owed → l'.owed → σ.face = σ'.face → names l = names l' →
  ∀ a : Ask, a.Ok (setting g A Φ) → ∃ r t t' M M', a.run s L = .ok (r, t, M) ∧ a.run s' L' = .ok (r, t', M') ∧ (r = .Ok none ∨ ∃ e, r = .Err e)

/-- Some signer of the party makes a call on the load L, which reads as l, with the result r, and leaves the load L'. -/
def Used [Ext] (L : glaze_lasting_samples.store.Loaded) (l : Loaded) (r : core.result.Result (Option sign.Step) Abort) (L' : glaze_lasting_samples.store.Loaded) : Prop :=
  ∃ g A Φ K s σ s', ∃ a : Ask, Premises g A Φ K ∧ SignerIs g A Φ K s σ ∧ IsLoaded L l ∧ σ.On (keyOf g A K) l ∧ a.Ok (setting g A Φ) ∧
    a.run s L = .ok (r, s', L')
/-- **A call leaves the load, or marks and owes a write.** In the second case its only result is the list to write. -/
def Moves : Prop := ∀ [Ext], Words64 → ∀ L l r L', Used L l r L' → IsLoaded L' l ∨
  ∃ parties failed W, r = .Ok (some (.Write W)) ∧ IsWrite W (l.mark parties failed).1 ∧ IsLoaded L' (l.mark parties failed).2
/-- The loads and the lists on the disk that calls and writes reach from a load that owes a write and has the marks m. store::load gives such a load, and so
does each test of partners. -/
inductive Hosted [Ext] (m : ℕ) : glaze_lasting_samples.store.Loaded → Bytes → Prop
  | owing {L l D} : IsLoaded L l → l.owed → l.marks = m → Hosted m L D
  | call {L D l r L'} : Hosted m L D → Used L l r L' → Hosted m L' D
  | write {L D W L'} : Hosted m L D → L.written W = .ok (.Ok (), L') → Hosted m L' (bytes W.1.val)
/-- **Marks last, and the disk holds them once no write is owed.** -/
def Durable : Prop := ∀ [Ext], Words64 → ∀ m L D, Hosted m L D →
  ∃ l, IsLoaded L l ∧ (∀ j, m.testBit j → l.marks.testBit j) ∧ (¬ l.owed → D = l.store.record l.marks)
def Written : Prop := Unshown ∧ Quiet ∧ Moves ∧ Durable

/-- Control: once no write is owed, a call shows a mark. -/
def Shows : Prop := ∀ [Ext] H S C O Γ κ (s : Signer) (l : Loaded), ∀ p ∈ s.pool, p.waiting = none → l.admits p.run.load p.run.ask.set = .ok () →
  ∀ j ∈ p.run.ask.set, (s.step H S C O Γ κ l .resume).map (·.1) = some (.error .State) ∧
    (s.step H S C O Γ κ { l with marks := l.marks ||| 2 ^ j } .resume).map (·.1) = some (.error .Marked)

end Refine.GlazeLevers.Sign
