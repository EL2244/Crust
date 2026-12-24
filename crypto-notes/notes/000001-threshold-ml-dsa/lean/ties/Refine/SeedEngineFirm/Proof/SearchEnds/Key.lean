import Refine.SeedEngineFirm.Proof.SearchEnds.Base
/-! # The key dispute names a holder -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}

theorem good_sworn {board setup q a b} {y : List Bytes} (ne : a ≠ b) : Good C v n (onSworn W board setup q a b y) :=
  good_naming fun _ => ⟨trivial, q, _, _, rfl, ne⟩
theorem signer_zero : ∀ {l : List Entry} {U}, l.foldl (fun U e => U ||| 2 ^ e.by') U = 0 → U = 0 ∧ l = []
  | [], _, e => ⟨e, rfl⟩
  | _ :: l, _, e => absurd (Nat.or_eq_zero_iff.1 (signer_zero (l := l) e).1).2 (Nat.two_pow_pos _).ne'
theorem names_true {U : ℕ} (h : U < 2 ^ 32) {p : ℕ → Prop} (k : ∀ j < (members U).card, p j) : names U p = U := by
  rw [names, List.filter_eq_self.2 fun a m => decide_eq_true (k _ (listed_length U ▸ (List.mem_zipIdx' m).1)), ← names_all U h]
  conv_rhs => rw [← List.zipIdx_map_fst 0 (listed U), List.map_map]
  rw [names_all U h]
  rfl
theorem good_point (h : Setting C I v len log A) {setup q a b U answers} (ne : a.values ≠ b.values) (hU : U < 2 ^ v.P.terms.n.val)
    (hl : answers.length = (members U).card) (s : (∀ x ∈ answers, ∃ y ∈ x, y.length = 32) → (openedKey v.P.terms U answers.reduceOption).isSome) :
    Good C v n (stop W (onKey v setup q a b U answers)) := by
  unfold onKey
  dsimp only
  split
  · next S e =>
    obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.1 e
    refine good_named fun z => ne ?_
    have := List.filter_eq_nil_iff.1 (signer_zero (Nat.or_eq_zero_iff.1 (Nat.or_eq_zero_iff.1 z).1).2).2
    exact (show a.values = _ by simpa using this a (by simp)).trans (show b.values = _ by simpa using this b (by simp)).symm
  next e =>
  split
  · exact good_named ‹_›
  next bad =>
  split
  · exact ⟨‹_›, trivial⟩
  next late =>
  have all : ∀ j < (members U).card, ∃ y ∈ answers[j]!, y.length = 32 := fun j hj => by
    obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 (names_zero (not_not.1 late) hj)
    exact ⟨y, ey, not_not.1 fun c => names_zero (not_not.1 bad) hj ⟨y, ey, c⟩⟩
  have each : ∀ x ∈ answers, ∃ y ∈ x, y.length = 32 := fun x m => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    exact getElem!_pos answers j hj ▸ all j (hl ▸ hj)
  rw [names_true (hU.trans_le (Nat.pow_le_pow_right (by omega) (h.framed.n_le.trans (by omega)))) all, List.filter_eq_self.2 fun y m => by
    obtain ⟨x, ex, c⟩ := each _ (List.reduceOption_mem_iff.1 m)
    exact decide_eq_true (Option.some.inj ex ▸ c), namedBy, Option.map_eq_none_iff] at e
  exact absurd (s each) (by simp [e])

end Refine.SeedEngineFirm.Dispute.Ends
