import Refine.Pingo.Proof.Engine.Apart
/-! # Attempts by block and number, and by one number -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Refine.Pingo.Rig (att batch)
open Engine.Setting (last keep reply coins replies)
namespace Ow
variable {Γ : Family}

theorem upTo_val (n : Serial) : (_root_.Pingo.upTo n).map (·.val) = List.range n.val := by
  have key : ∀ (N m : ℕ), m ≤ N → (List.range N).filter (· < m) = List.range m := fun N m h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [List.range_add, List.filter_append, List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 (by simp), List.append_nil]
  have gen : ∀ (N : ℕ) (m : Fin N), ((List.finRange N).filter (· < m)).map (·.val) = List.range m.val := fun N m => by
    rw [← key N m m.2.le, ← List.map_coe_finRange_eq_range, List.filter_map]
    rfl
  exact gen _ n
theorem range_mul (b s : ℕ) : (List.range b).flatMap (fun x => (List.range s).map (x * s + ·)) = List.range (b * s) := by
  induction b with
  | zero => simp
  | succ b ih => rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add]; simp

/-- The premises of Owns. -/
structure Cx (R : Rig Γ) (P : Layout Γ) (L : R.G.Lay) : Prop where
  (row : Γ.row ∈ Coin.rows.take 10) (set : R.K.S = P.S.toEmbedding) (blocks : R.K.blocks = P.blocks) (size : R.K.size = P.size)
  (lays : R.Lays L) (pos : 0 < R.K.blocks * R.K.size)
def In (P : Layout Γ) (a : Serial × Serial) : Prop := a.1 < P.blocks ∧ a.2 < P.size
variable {R : Rig Γ} {le : Γ.row.active ≤ Γ.row.T} {P : Layout Γ} {L : R.G.Lay} (c : Cx R P L)
theorem mem_iff (a : Serial × Serial) : a ∈ ((R.arith le).lay P).atts ↔ In P a := by
  obtain ⟨x, y⟩ := a
  have m (u n : Serial) : u ∈ _root_.Pingo.upTo n ↔ u < n := List.mem_filter.trans (by simp only [List.mem_finRange, true_and, decide_eq_true_eq])
  exact List.mem_product.trans (and_congr (m _ _) (m _ _))
include c
theorem Cx.len : L.atts.length = P.blocks.val * P.size.val := by
  have := congrArg List.length c.lays.2.1; simpa [c.blocks, c.size] using this
theorem Cx.most : P.blocks.val * P.size.val ≤ 2 ^ 16 := by rw [← c.len]; simpa using L.nodup.length_le_card
theorem Cx.val {a} (h : In P a) : (att P a).val = a.1.val * P.size.val + a.2.val ∧ (att P a).val < P.blocks.val * P.size.val := by
  have h1 : a.1.val + 1 ≤ P.blocks.val := h.1
  have h2 : a.2.val < P.size.val := h.2
  have := Nat.mul_le_mul_right P.size.val h1
  have m := c.most
  rw [Nat.succ_mul] at this
  have e : (att P a).val = a.1.val * P.size.val + a.2.val := Nat.mod_eq_of_lt (by omega)
  exact ⟨e, by omega⟩
theorem Cx.div {a} (h : In P a) : (att P a).val / P.size.val = a.1.val ∧ (att P a).val % P.size.val = a.2.val := by
  have h2 : a.2.val < P.size.val := h.2
  rw [(c.val h).1, mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt h2, Nat.mod_eq_of_lt h2]
  exact ⟨rfl, rfl⟩
theorem Cx.atts : ((R.arith le).lay P).atts.map (att P) = L.atts := by
  refine List.map_injective_iff.2 Fin.val_injective ?_
  rw [show L.atts.map Fin.val = _ from c.lays.2.1, c.blocks, c.size, List.map_map,
    List.map_congr_left (f := Fin.val ∘ att P) (g := fun a => a.1.val * P.size.val + a.2.val) fun a ha => (c.val ((mem_iff (le := le) a).1 ha)).1, ← range_mul, ← upTo_val, ← upTo_val]
  show List.map _ (_root_.Pingo.upTo P.blocks ×ˢ _root_.Pingo.upTo P.size) = _
  generalize _root_.Pingo.upTo P.blocks = u, _root_.Pingo.upTo P.size = w
  simp only [SProd.sprod, List.product, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
theorem Cx.mem {a} (h : In P a) : att P a ∈ L.atts := c.atts (le := (by decide : ∀ r ∈ Coin.rows.take 10, r.active ≤ r.T) _ c.row) ▸
  List.mem_map_of_mem ((mem_iff a).2 h)
theorem Cx.onto {n} (h : n ∈ L.atts) : ∃ a, In P a ∧ att P a = n := by
  obtain ⟨a, ha, e⟩ := List.mem_map.1 (c.atts (le := (by decide : ∀ r ∈ Coin.rows.take 10, r.active ≤ r.T) _ c.row) ▸ h)
  exact ⟨a, (mem_iff a).1 ha, e⟩
theorem Cx.pairs_eq : Engine.Setting.pairs L = (Engine.Setting.pairs (G := (R.arith le).own) ((R.arith le).lay P)).map fun x => (x.1, att P x.2) := by
  unfold Engine.Setting.pairs
  rw [← c.atts (le := le), List.map_flatMap]
  simp only [List.map_map, Function.comp_def]
theorem Cx.count : Engine.Setting.count (G := (R.arith le).own) ((R.arith le).lay P) = Engine.Setting.count L := by
  unfold Engine.Setting.count; rw [c.pairs_eq (le := le), List.length_map]
theorem Cx.last : last (G := (R.arith le).own) ((R.arith le).lay P) = last L := by
  unfold Engine.Setting.last; rw [c.count]
theorem Cx.tops : Engine.levels (Engine.Setting.count L) ≤ R.G.top ∧ R.G.top ≤ (R.arith le).own.top := by
  have card : L.atts.length ≤ @Fintype.card R.G.Att R.G.att := L.nodup.length_le_card
  have card' : @Fintype.card R.G.Att R.G.att ≤ @Fintype.card (R.arith le).own.Att (R.arith le).own.att :=
    Fintype.card_le_of_injective (fun a : Serial => (a, a)) fun _ _ e => (Prod.mk.inj e).1
  unfold Engine.Setting.top Engine.levels
  generalize @Fintype.card (R.arith le).own.Att (R.arith le).own.att = N' at card' ⊢
  generalize @Fintype.card R.G.Att R.G.att = N at card card' ⊢
  refine ⟨Nat.clog_mono_right 8 ?_, Nat.clog_mono_right 8 (Nat.succ_le_succ (Nat.mul_le_mul_left _ card'))⟩
  rw [Engine.Setting.count, Engine.Setting.pairs, flat_length _ _ L.atts.length fun _ => List.length_map ..]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ card)
end Ow

end Refine.Pingo.Eng
