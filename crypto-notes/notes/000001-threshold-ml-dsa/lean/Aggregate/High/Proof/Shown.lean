import Aggregate.High.Proof.Sample
import Aggregate.High.Statement.Shown

/-! # Near category 3: the witness on the sample -/

namespace Aggregate.High.Sample
open Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Honest

/-- The numbers of system 63, and the statement of the sample. -/
def pinned : More.Pinned := More.highs.getD 1 (More.highs.head (by decide))
@[inherit_doc pinned]
noncomputable def words : List UInt64 := (claim.statement ⟨0, fun _ i => (key.getD i 0).toFin, 0⟩ pinned).map UInt64.ofFin

set_option maxRecDepth 100000 in
theorem fits : claim.bytes.length = 1 + (KeyLists.listSize claim.shown + 7) / 8 + 8 * 2236 ∧ claim.Fits 8 := by decide +kernel

theorem shown {list ly w} (hl : Rec.lays.lookup 63 = some ly) (h : ∃ L, Tie.read list = some L ∧
    Run.Met ly L words 0 0 (fun _ _ _ => 0) w) : Shown list := by
  rintro F₀ file rfl hk
  obtain ⟨L, hL, h⟩ := h
  obtain rfl : _ = ly := Option.some.inj hl
  have e : claim.statement F₀ pinned = claim.statement ⟨0, fun _ i => (key.getD i 0).toFin, 0⟩ pinned := by
    simp only [Claim.statement, show F₀.key claim.cls = _ from funext hk]
  exact (of_met (F₀ := F₀) (x := claim) (n := 8) (y := pinned) rfl hL rfl fits.1 fits.2 (by rw [e]; exact h)).imp_left fun r => ⟨_, r⟩

end Aggregate.High.Sample
