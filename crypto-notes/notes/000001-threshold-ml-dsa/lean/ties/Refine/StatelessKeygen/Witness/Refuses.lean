import Refine.StatelessKeygen.Witness.Text
import Refine.StatelessKeygen.Statement.Honest
/-! # False signatures, entries and MACs are refused -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless

/-- The calls of the other witnesses, but a signature verifies only if it is zero. -/
def strict : Calls := { calls with verify := fun _ _ s => s = zeros 3309 }
@[reducible] def outsideStrict : Outside := { outside with verify := fun _ _ s => ok (decide (bytes s.val = zeros 3309)) }
theorem lawsStrict : @Laws outsideStrict strict := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, r, -⟩ := laws
  exact @Laws.mk outsideStrict strict a b c d e f g h i j k l m n o p r fun _ _ _ => (WP.spec_ok _).2 rfl
/-- Under calls that meet Laws and whose KEM never fails, a header is valid and fails with another signature, a body is true and fails
against another entry, and a given hash opens and fails under another MAC. -/
def FalseRefused : Prop := ∃ X, ∃ E : Setting, @Laws X E.toCalls ∧ (∀ σ i j seed, ¬ E.KemFails σ i j seed) ∧
  (∃ h s, E.ValidHeader h ∧ s.length = h.sig.length ∧ ¬ E.ValidHeader { h with sig := s }) ∧
  (∃ h b t, E.TrueDeal h 0 b ∧ t.length = 64 ∧ ¬ E.TrueDeal { h with table := h.table.set 2 t } 0 b) ∧
  ∃ key kd x y a b, a.length = b.length ∧ x.body = y ++ a ∧ (E.openGiven key kd 0 x).isSome ∧
    E.openGiven key kd 0 { x with body := y ++ b } = none
theorem falseRefused : FalseRefused := by
  have ne (n : ℕ) : List.replicate (n + 1) (1 : Fin 256) ≠ zeros (n + 1) := fun e => by
    simp [zeros, List.replicate_succ] at e
  have ok (a b s) : strict.verify a b s = true ↔ s = zeros 3309 := decide_eq_true_iff
  have mac (k p x) : strict.M k p x = zeros 32 := ofFn_zero 32
  refine ⟨outsideStrict, strict.env purpose, lawsStrict, ?_, ⟨header 1, .replicate 3309 1, ?_, List.length_replicate.trans (zeros_length _).symm, fun h => ?_⟩,
    ⟨header 1, zeros 96, .replicate 64 1, (true_deal _).2 (zeros_length _), by simp, fun h => ?_⟩,
    [], [], ⟨1, 0, 2, false, zeros 64 ++ zeros 32⟩, zeros 64, zeros 32, .replicate 32 1, by simp, rfl, ?_, ?_⟩
  · rintro _ _ _ _ ⟨_, ⟨⟩, n⟩; exact n ⟨rfl, zeros_length _⟩
  · exact ⟨Nat.zero_lt_succ _, table_at 1 (by decide), (by decide : 1 < 4), (by decide : 1 < 4), (ok ..).2 rfl⟩
  · exact ne 3308 ((ok ..).1 h.2.2.2.2)
  · exact ne 63 ((h.2 (2, 0) (by decide)).symm.trans (entry_eq ..))
  · unfold Calls.openGiven
    rw [if_pos ⟨rfl, by decide, by decide, by decide, by simp, (mac ..).trans (List.drop_left' (zeros_length _)).symm⟩]; rfl
  · unfold Calls.openGiven
    exact if_neg fun h => ne 31 (((List.drop_left' (zeros_length _)).symm.trans h.2.2.2.2.2.symm).trans (mac ..))

end Refine.StatelessKeygen.Witness
