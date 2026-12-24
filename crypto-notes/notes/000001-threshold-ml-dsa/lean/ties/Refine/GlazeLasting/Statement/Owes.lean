import Rust.GlazeLastingLoad.Funs
import Refine.GlazeLasting.Statement
/-! # The public load (sections 4 and 11 of specs/glaze-lasting.md)

Loaded::load, of which the other claims speak, is private to its file. The public call store::load runs it and owes the write of the list. -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting
open Common (Bytes)
open Glaze (Words64)

/-- The public load: the loaded store with a write owed, and the given list under the name of this load. -/
def Loaded.owing (O : Ring.Fns) (μ : Member) (fresh : ℕ) (b marks : Bytes) : Except error.Abort (Loaded × Write) := do
  let l ← Loaded.of O μ fresh b marks
  pure ({ l with owed := true }, ⟨marks, fresh⟩)

/-- **A load owes the write of its list.** For a member in range, if Load::fresh returns, store::load gives the result of the text on all bytes. In the text neither marked nor the test that opens a step
passes on it, written takes this write alone, and then the state is that of the inner load. In the code too, load and written reach each state that the inner
load gives. That the host has written the bytes before it calls written is no claim. Under one name, the write of an earlier load on the same list passes too. -/
def Owes : Prop :=
  (∀ [Ext], Words64 → ∀ {m μ fresh} (b marks : Slice U8), IsMember m μ → ext.Load.fresh = .ok fresh →
    store.load m b marks ⦃ r => Alike (fun x y => IsLoaded x.1 y.1 ∧ IsWrite x.2 y.2) r (Loaded.owing Ring.text μ fresh.id (bytes b.val) (bytes marks.val)) ⦄) ∧
  (∀ O μ fresh b marks l w, Loaded.owing O μ fresh b marks = .ok (l, w) → l.marked = .error .Unwritten ∧ (∀ load set, l.admits load set ≠ .ok ()) ∧
    (∀ w', (l.written w').1 = .ok () ↔ w' = w) ∧ Loaded.of O μ fresh b marks = .ok (l.written w).2) ∧
  ∀ [Ext], Words64 → ∀ m b marks L l, store.Loaded.impl.load m b marks = .ok (.Ok L) → IsLoaded L l → ¬ l.owed →
    ∃ L' W L'', store.load m b marks = .ok (.Ok (L', W)) ∧ L'.written W = .ok (.Ok (), L'') ∧ IsLoaded L'' l
end Refine.GlazeLasting
