-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegAbs
import Refine.Flat203.Proof.Cuts
import Rust.FlatVerifyRegistered.Funs.RegisteredLink
/-! # The sizes of the trees, and the weights of their sides -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Registered (Pub Mid)
open Aggregate.Flat (cat eqR)
variable {t : registered.link.Tree} {P : Pub}

theorem sizes_of (h : P.Ok) : 4 ≤ P.r ∧ P.r ≤ 9 ∧ P.n ≤ 14 ∧ 6 ≤ P.n ∧ 8 ≤ P.e ∧ P.e ≤ 11 ∧ P.e + P.r = P.n + 6 ∧ 68 ≤ P.top ∧
    P.top ≤ 71 ∧ P.slots ≤ 2 ^ P.n := by
  have h1 := h.1
  have h2 := h.2.2.1
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
  unfold Pub.e
  omega
theorem log_places_spec (h : TreeIs t P) : t.log_places ⦃ r => r.val = P.e ⦄ := by
  obtain ⟨h1, h2, -, -, h5⟩ := h
  have := sizes_of h5
  have : registered.LOG_PLACES.val = 6 := by simp [registered.LOG_PLACES]
  unfold registered.link.Tree.log_places
  step*
theorem log_nodes_spec (h : TreeIs t P) : t.log_nodes ⦃ r => r.val = P.e - 4 ⦄ := by
  have := sizes_of h.2.2.2.2
  have : registered.link.LOG_NODE_ENTRIES.val = 4 := by simp [registered.link.LOG_NODE_ENTRIES]
  unfold registered.link.Tree.log_nodes
  step with log_places_spec h as ⟨i, hi⟩
  step*
theorem block_spec (h : TreeIs t P) : t.block ⦃ r => r.n.val = P.n ∧ r.r.val = P.n + 2 ∧ r.slots.val = P.slots ⦄ := by
  have := sizes_of h.2.2.2.2
  have h2 := h.2.1
  unfold registered.link.Tree.block
  step with log_nodes_spec h as ⟨i, hi⟩
  step as ⟨j, hj⟩
  exact ⟨h.1, by omega, h.2.2.2.1⟩
theorem high_bits_spec (h : TreeIs t P) : t.high_bits ⦃ r => r.val = P.top - 64 ⦄ := by
  have := sizes_of h.2.2.2.2
  have h3 := h.2.2.1
  unfold registered.link.Tree.high_bits
  step*
theorem high_words_spec (h : TreeIs t P) : t.high_words ⦃ r => r.val = (5 * (P.top - 64) * 2 ^ P.r + 63) / 64 ⦄ := by
  have := sizes_of h.2.2.2.2
  have h2 := h.2.1
  have h5 : fp.DEGREE.val = 5 := by simp [fp.DEGREE]
  have hp : 2 ^ P.r ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb : t.r.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  unfold registered.link.Tree.high_words
  step with high_bits_spec h as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨w, hw⟩
  have hs : 2 ^ 32 ≤ Usize.size := by cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]
  have : j.val * 2 ^ P.r ≤ 35 * 2 ^ 9 := Nat.mul_le_mul (by rw [hj, h5]; omega) hp
  rw [Nat.shiftLeft_eq, h2, Nat.mod_eq_of_lt (by omega)] at hw
  step as ⟨q, hq⟩
  rw [hq, hw, hj, h5, hi]
  rfl

/-- The weights of the three sides at a point on words with hx bits of a node. -/
def sideAt (hx : ℕ) (q : ℕ → L) (i : ℕ) : L :=
  if i = 0 then eqv 2 (drop (hx + 8) q) 0 else if i = 1 then eqv 2 (drop (hx + 8) q) 1 * (1 + q 7)
  else eqv 2 (drop (hx + 8) q) 2 * eqv 4 (drop 4 q) 0
theorem side_weights_spec (word : Slice e.E) {hx : ℕ} {q : ℕ → L} (h : Pt IsL word.val (hx + 10) q) :
    registered.link.side_weights word ⦃ r => Pt IsL r.val 3 (sideAt hx q) ⦄ := by
  have hl := h.1
  have c2 : registered.link.LOG_SIDES.val = 2 := by simp [registered.link.LOG_SIDES]
  have c4 : registered.link.LOG_NODE_ENTRIES.val = 4 := by simp [registered.link.LOG_NODE_ENTRIES]
  have c8 : registered.link.LOG_NODE_WORDS.val = 8 := by simp [registered.link.LOG_NODE_WORDS]
  have c3 : registered.LOG_ENTRY_WORDS.val = 3 := by simp [registered.LOG_ENTRY_WORDS]
  unfold registered.link.side_weights
  step as ⟨i, hi⟩
  have hi' : i.val = hx + 8 := by scalar_tac
  refine WP.spec_bind (h.from i (by omega)) fun s hs => ?_
  rw [hi', show hx + 10 - (hx + 8) = 2 by omega] at hs
  step with eq_table_spec s hs (by omega) as ⟨side, hside⟩
  step as ⟨j, hj⟩
  refine WP.spec_bind (h.between j registered.link.LOG_NODE_WORDS (by omega) (by omega)) fun s1 hs1 => ?_
  step with eq_at_spec s1 0#usize hs1 (by omega) as ⟨en, hen⟩
  refine WP.spec_bind (h.between registered.link.LOG_NODE_ENTRIES registered.link.LOG_NODE_WORDS (by omega) (by omega)) fun s2 hs2 => ?_
  step with eq_at_spec s2 0#usize hs2 (by omega) as ⟨re, hre⟩
  step with hside.vec_at 0#usize (by simp) as ⟨x0, h0⟩
  step with hside.vec_at 1#usize (by simp) as ⟨x1, h1⟩
  step as ⟨y1, g1⟩
  step with hside.vec_at 2#usize (by simp) as ⟨x2, h2⟩
  step as ⟨y2, g2⟩
  rw [hj, c8, c4, c3] at hen
  rw [c8, c4] at hre
  refine ⟨rfl, fun k hk => ?_⟩
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact h0
  · show toL y1 = _
    rw [g1, h1, hen]; simp [sideAt, eqv, drop]
  · show toL y2 = _
    rw [g2, h2, hre]; rfl

end Refine.FlatRegistered.Code
