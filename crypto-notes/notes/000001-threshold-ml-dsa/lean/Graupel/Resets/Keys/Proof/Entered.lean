import Graupel.Resets.Keys.Proof.Plan
import Graupel.Resets.Proof.Entered
/-! # Copies after influenced keys: under the rules the record of the gate gets no flag -/
noncomputable section
namespace Graupel.Resets.After
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law table_countable)
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Resets.Wide (Setting Dealt Memory setting plain table still_dealing)
open Graupel.Resets.Wide.Entry (noted low_start)
variable (S : Source) {E : Evaluator} (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool) (g : (z : Table') → z.Ans)
namespace Entry

/-- Before the change the memory is empty and the record is unused. After it the invariant of the rules holds. -/
def Kept : (gated S F n N C rel).σ → Shifted.Record → Prop
  | .inl s, γ => s.2.2.1 = .start ∧ γ = .start
  | .inr s, γ => Wide.Entry.Kept g (setting (named F s.2.1) n N C s.2.2.1) s.2.2.2.1 γ
/-- A call before the change moves neither the memory nor the record. -/
theorem early (P : Setting E) (κ : Dealt) (x m γ) :
    Traces noted g (beforeChange P (plain P κ) x (m, ())) γ fun r γ' => r.2.1 = m ∧ γ' = γ := by
  cases x
  case ora z =>
    have : Traces noted g ((plain P κ).serve P (.ora z) (m, ())) γ fun _ w => w = γ := by
      rw [Wide.Entry.serve_hushed P κ rfl]
      exact Traces.mono ((Wide.Entry.hushed_follows g P κ γ).serve _ m 0 () () γ rfl) fun _ _ ⟨_, e⟩ => e.2.2
    exact this.leaves (leaves_map _ fun _ => rfl)
  all_goals exact ⟨rfl, rfl⟩
theorem first : Traces noted g ((gated S F n N C rel).first ()) .start fun y => Kept S F n N C rel g y.2 := by
  have := Wide.Entry.still_traces (still_dealing (u := 0) (up := fun z => table (.top z)) (up' := fun z => table (.top z))
    (fun _ _ _ _ r => r) n fun z => Wide.Entry.table_still g .start (.top z))
  exact Traces.map (Traces.map (P' := fun y γ => y.2.2.1 = .start ∧ γ = .start) (Traces.map (P' := fun y γ => y.2.2.1 = .start ∧ γ = .start)
    this fun _ _ e => ⟨rfl, e⟩) fun _ _ => id) fun _ _ => id
theorem host (x s γ) (h : Kept S F n N C rel g s γ) :
    Traces noted g ((gated S F n N C rel).host x s) γ fun r => Kept S F n N C rel g r.2 := by
  rcases s with ⟨b, κ, m, _⟩ | ⟨b, d, s⟩
  · obtain ⟨rfl, rfl⟩ := h
    rcases x with (x | d) | c
    · exact Traces.map (Traces.map (P' := fun y γ => y.2.2.1 = .start ∧ γ = .start) (early g _ κ x _ _) fun _ _ => id) fun _ _ => id
    · cases b
      exacts [⟨rfl, rfl⟩, ⟨low_start, nofun, nofun⟩]
    · cases b
      exacts [fun _ _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
  · rcases x with (x | _) | _
    exacts [Traces.map (Traces.map (P' := fun y γ => Kept S F n N C rel g (.inr (b, y.2)) γ)
      (Wide.Entry.gated_host (named F d) n N C rel g x s γ h) fun _ _ => id) fun _ _ => id, h, h]
theorem last (o s γ) (h : Kept S F n N C rel g s γ) :
    Traces noted g ((gated S F n N C rel).last o s) γ fun _ γ => ¬ γ.gate.bad ∧ ¬ γ.bad := by
  rcases s with s | ⟨_ | _, d, s⟩
  exacts [h.2 ▸ ⟨nofun, nofun⟩, ⟨h.low.calm, h.calm⟩, Wide.Entry.gated_last (named F d) n N C rel g o s γ h]
end Entry
theorem entered : Entered := fun S _ F n N C rel B _ _ _ =>
  Traces.box_le (next := noted) (V' := Shifted.Cell.Ans)
    (fun | .inl _ => inferInstanceAs (Countable Key) | .inr _ => inferInstanceAs (Countable Opener)) (gated S F n N C rel) table_countable _
    (fun _ _ => leaves_map _ fun _ => rfl) _ _ _ (Entry.Kept S F n N C rel) (Entry.first S F n N C rel) (Entry.host S F n N C rel)
    (Entry.last S F n N C rel) B
end Graupel.Resets.After
