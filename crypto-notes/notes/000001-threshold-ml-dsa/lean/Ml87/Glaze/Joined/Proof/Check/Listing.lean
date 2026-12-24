import Ml87.Glaze.Joined.Proof.Check.Model
import Ml87.Glaze.Joined.Proof.Check.Zero
import Ml87.Glaze.Centred.Proof.Check.Deal
-- A copy of `Glaze.Joined.Proof.Check.Listing` at the constants of ML-DSA-87.
/-! # The table, and the dealer of a list -/
noncomputable section
namespace Glaze.Game.Joined.Check
open Common hiding Vec
open Common.KeyOnly JointTest Classical 
open Finset hiding image
variable {ρ : Row}

theorem columns_spec {r : ℕ} {x} (h : columns ρ r = some x) : (ρ.T, ρ.N, x) ∈ table ∧ widths x.1.number = ρ.width ∧ x.1.number = r := by
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have s := List.find?_some e
  obtain ⟨a, b, c⟩ := of_decide_eq_true s
  exact ⟨by rw [← a, ← b]; exact List.mem_of_find?_eq_some e, c⟩
theorem on_table : ∀ ρ ∈ keys, ∀ x ∈ table, x.1 = ρ.T → x.2.1 = ρ.N → widths x.2.2.1.number = ρ.width → (⟨ρ.sized x.2.2.1, x.2.2.2⟩ : Line) ∈ lines := by decide +kernel
/-- Under a list that passes, each number names a line of the table. -/
theorem lineAt_mem (h : ρ ∈ keys) {L : Listing ρ} (c : L.Checks) (r : ℕ) : lineAt ρ r ∈ lines := by
  unfold lineAt
  cases e : columns ρ r with
  | some x => exact on_table ρ h _ (columns_spec e).1 rfl rfl (columns_spec e).2.1
  | none =>
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ c.2.1
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (c.2.2.1 s hs)
    cases f : table.find? fun x => x.1 = ρ.T ∧ x.2.1 = ρ.N ∧ widths x.2.2.1.number = ρ.width with
    | none => exact absurd (List.find?_eq_none.1 f _ (columns_spec hx).1) (by simpa using (columns_spec hx).2.1)
    | some y =>
      have s := List.find?_some f
      obtain ⟨a, b, w⟩ := of_decide_eq_true s
      exact on_table ρ h y (List.mem_of_find?_eq_some f) a b w
theorem line_eq (L : Listing ρ) (cut more heavy r) : (L.setting cut more heavy).line r = lineAt ρ r := rfl
theorem sound_of (h : ρ ∈ keys) {L : Listing ρ} (c : L.Checks) {cut more heavy R}
    (e : ((deal ρ).toOuterMeasure {d | (L.setting cut more heavy).Δ.pass d}).toReal * R = 1) : (L.setting cut more heavy).Sound R := by
  refine ⟨fun d p S r s l i m => ?_, e⟩
  obtain ⟨κ, k⟩ := Option.isSome_iff_exists.1 (p.1 S r s l i m)
  have := checkSound _ (lineAt_mem h c r) _ κ k
  rwa [show (L.setting cut more heavy).Δ.shape r ((L.setting cut more heavy).Δ.rest d S i) = κ from congrArg (·.getD 0) k]
theorem listSound : ListSound := by
  intro ρ h L c cut more heavy
  refine ⟨⟨h, lineAt_mem h c⟩, fun r m => ?_, fun R => sound_of h c, fun z y => ⟨_, sound_of h c (mul_inv_cancel₀ (Centred.deal_pos ⟨?_, y⟩).ne')⟩⟩
  · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (c.2.2.1 r m)
    rw [line_eq, lineAt, e]; exact (columns_spec e).2.2
  · intro S r _ _ i _
    rw [Centred.rest_zero z]
    exact (checkDecides _ (lineAt_mem h c r)).1
theorem tableFits : TableFits := by
  have a : ∀ L ∈ lines, L.record.length = 27 ∧ ∃ ρ ∈ keys, lineAt ρ L.number = L ∧ (columns ρ L.number).isSome := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, fun L h => ?_⟩
  obtain ⟨l, ρ, m, e, s⟩ := a L h
  exact ⟨l, ρ, m, e, ⟨[L.number], []⟩, ⟨by simp, by simp, by simpa using s, .nil, fun _ m => nomatch m⟩, by simp⟩

end Glaze.Game.Joined.Check
