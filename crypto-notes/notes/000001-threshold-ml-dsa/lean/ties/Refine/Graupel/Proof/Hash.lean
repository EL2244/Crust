import Refine.Graupel.Proof.HashPrf
import Refine.Graupel.Proof.HashStock
/-! # The claims on the crate's hashes -/
noncomputable section
namespace Refine.Graupel.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Finset
open Fips204.Keccak hiding State

theorem computes : Computes :=
  ⟨fun σ => ⟨table σ, standard σ, oracles σ⟩, fun _ => hashes, prfs, stock_spec, key_id, report⟩
theorem labels_apart : ∀ z z' : Oracle, z.ctorIdx ≠ z'.ctorIdx → ∀ a ∈ oracleLabels z, ∀ b ∈ oracleLabels z', ascii a ≠ ascii b := by
  intro z z' hc
  cases z <;> cases z' <;> first | exact absurd rfl hc | (simp only [oracleLabels, List.not_mem_nil, false_imp_iff, imp_true_iff, forall_const]; done) | skip
  all_goals simp only [oracleLabels, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  all_goals decide
theorem separatesOracles : SeparatesOracles := by
  refine ⟨fun z => by cases z <;> simp only [oracleLabels] <;> decide, labels_apart, ?_⟩
  intro z z' hc hn hl e
  have e' := flat_inj (fun a h => hl a (List.mem_append_left _ h)) (fun a h => hl a (List.mem_append_right _ h)) e
  cases z <;> cases z' <;> first | exact absurd rfl hn | (cases hc; done) | skip
  all_goals simp only [fields, List.cons.injEq, and_true, List.cons_append, List.nil_append] at e'
  · obtain ⟨a, b, c⟩ := e'; rw [ofFn_inj a, party_inj b, ofFn_inj c]
  · obtain ⟨a, b, c, d⟩ := e'; rw [ofFn_inj a, listed_inj (by omega) (numbers_inj b) c, row_inj (by omega) d]
  · obtain ⟨a, b⟩ := e'; rw [ofFn_inj a, Fin.ext (two_inj (by omega) (by omega) b)]
  · obtain ⟨a, b, c, d⟩ := e'; rw [ofFn_inj a, attempt_inj b, party_inj c, ofFn_inj d]
  · obtain ⟨a, b, c, d⟩ := e'; rw [ofFn_inj a, party_inj b, ofFn_inj c, attempt_inj d]
  · obtain ⟨a, b, c, d⟩ := e'
    rename_i tag _ _ _ tag'
    have : tag = tag' := by
      rcases tag with _ | ⟨k, x⟩ <;> rcases tag' with _ | ⟨k', x'⟩ <;> simp only [Option.elim, List.cons.injEq, and_true,
        and_false, List.nil_eq, List.cons_ne_nil] at d
      · rfl
      · have h1 : x.val < 769 := ZMod.val_lt x; have h2 : x'.val < 769 := ZMod.val_lt x'
        rw [Fin.ext (two_inj (by omega) (by omega) d.1), ZMod.val_injective _ (two_inj (by omega) (by omega) d.2)]
    rw [ofFn_inj a, attempt_inj b, ofFn_inj c, this]
  · obtain ⟨a, b, c, d⟩ := e'; rw [ofFn_inj a, attempt_inj b, party_inj c, ofFn_inj d]
theorem claim : Claim := ⟨computes, separates, separatesOracles, tables⟩
end Refine.Graupel.Hash
