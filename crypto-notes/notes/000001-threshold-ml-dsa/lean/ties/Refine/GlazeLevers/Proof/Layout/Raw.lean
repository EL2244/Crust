import Refine.GlazeLevers.Proof.Layout.Text
import Refine.GlazeLasting.Proof.Coin.Tape.Small
/-! # Counts on any record with the numbers of a layout -/
noncomputable section
namespace Refine.GlazeLevers.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers ControlFlow Classical
open Glaze (Words64)

theorem big (w : Words64) : 2 ^ 60 ≤ Usize.max := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, w]; decide
theorem link_val : layout.LINK.val = 4 := by simp [layout.LINK]
theorem lanes_val : claims.LANES.val = 5 := by simp [claims.LANES]
theorem degree_val : glaze_lasting_samples.params.DEGREE.val = 256 := by simp [glaze_lasting_samples.params.DEGREE]
theorem none_val : layout.NONE.val = Usize.max := by simp [layout.NONE]
theorem at_nats {l : List Usize} {i : ℕ} (h : i < l.length) : (nats l)[i]! = l[i].val := by simp [nats, h]
theorem nats_of {l : List Usize} {u : List ℕ} (h : List.Forall₂ (fun (a : Usize) (b : ℕ) => a.val = b) l u) : nats l = u := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp [nats] at ih ⊢; exact ⟨e, ih⟩
/-- The record holds the numbers of L. -/
def Shape (l : layout.Layout) (L : Layout) : Prop :=
  L = ⟨l.per_block.val, l.blocks.val, l.groups.val, l.chain.val, l.index.val, l.tree, l.class, nats l.asked.val⟩ ∧ l.masks.val = L.masks
variable {l : layout.Layout} {L : Layout}
theorem sizes (h : L.Fits) : L.sources ≤ 30 ∧ L.masks ≤ 61 ∧ L.squares ≤ 91 ∧ L.values ≤ 65536 ∧ L.coins ≤ 65536 ∧ 1 ≤ L.coins ∧ 4 * L.blocks ≤ L.values ∧
    L.coins + 4 * L.blocks ≤ L.values ∧ L.per ≤ 65536 := by
  obtain ⟨v1, v2, -⟩ := values_le h
  obtain ⟨a, b, c, d, e, f, g, -, i⟩ := h
  have s : L.sources ≤ 30 := by unfold Layout.sources; omega
  have k : L.coins + 4 * L.blocks ≤ L.values := by
    unfold Layout.values
    have : L.coins + 5 * L.groups ≤ (L.coins + 5 * L.groups) * (L.squares + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have p : L.per ≤ L.coins := Nat.le_mul_of_pos_right _ b
  refine ⟨s, by omega, by unfold Layout.squares; omega, by omega, by omega, Nat.mul_pos a b, by omega, k, by omega⟩
variable (w : Words64) (s : Shape l L) (h : L.Fits)
include w s h
theorem coins_raw : l.coins ⦃ r => r.val = L.coins ⦄ := by
  have := big w; have z := sizes h
  have e : L.coins = l.per_block.val * l.blocks.val := by rw [s.1]; rfl
  unfold layout.Layout.coins
  step as ⟨r, hr⟩
  omega
theorem sources_raw : l.sources ⦃ r => r.val = L.sources ⦄ := by
  have := big w; have z := sizes h
  have e : L.sources = l.chain.val + l.index.val := by rw [s.1]; rfl
  unfold layout.Layout.sources
  step as ⟨r, hr⟩
  omega
theorem squares_raw : l.squares ⦃ r => r.val = L.squares ⦄ := by
  have := big w; have z := sizes h; have := s.2
  unfold layout.Layout.squares
  step with sources_raw w s h as ⟨i, hi⟩
  step as ⟨r, hr⟩
  unfold Layout.squares; omega
theorem value_raw (k i : Usize) (b : L.value k.val i.val < 2 ^ 32) : l.value k i ⦃ r => r.val = L.value k.val i.val ⦄ := by
  have := big w; have z := sizes h
  unfold Layout.value at b ⊢
  unfold layout.Layout.value
  step with squares_raw w s h as ⟨q, hq⟩
  step as ⟨q1, h1⟩
  have e : k.val * q1.val = k.val * (L.squares + 1) := by rw [h1, hq]
  step as ⟨q2, h2⟩
  step as ⟨r, hr⟩
  omega

end Refine.GlazeLevers.Lay
