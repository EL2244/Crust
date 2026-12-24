import Refine.Nunatak.Statement.Total
import Rust.Std.Spec
/-! # The expansions of Runs have the lengths and ranges of Defined -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical

theorem nats_shape {ty} {l : List (UScalar ty)} {n m : ℕ} {f : Fin n → ℕ} (h : nats l = List.ofFn f) (b : ∀ i, f i < m) :
    l.length = n ∧ ∀ x ∈ l, x.val < m :=
  ⟨by simpa [nats] using congrArg List.length h, fun x hx => by
    have : x.val ∈ nats l := List.mem_map_of_mem hx
    rw [h] at this
    obtain ⟨i, e⟩ := List.mem_ofFn.1 this; exact e ▸ b i⟩
theorem ints_shape {ty} {l : List (IScalar ty)} {n : ℕ} {f : Fin n → ℤ} {a b : ℤ} (h : IntsAre l f) (r : ∀ i, a ≤ f i ∧ f i ≤ b) :
    l.length = n ∧ ∀ x ∈ l, a ≤ x.val ∧ x.val ≤ b :=
  ⟨by simpa [ints] using congrArg List.length h, fun x hx => by
    have : x.val ∈ ints l := List.mem_map_of_mem hx
    rw [show ints l = _ from h] at this
    obtain ⟨i, e⟩ := List.mem_ofFn.1 this; exact e ▸ r i⟩
theorem returns_of {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ a => P a ⦄) : Returns r := (spec_imp_exists h).imp fun _ x => x.1
theorem defined_of [nunatak.Ext] {O : Oracles} (R : Runs O)
    (stream : ∀ k s l n, nunatak.hash.stream k s l n ⦃ r => ∃ f, Mldsa.Gives r f 0 ∧ (Coined (bytes l.val) → Points f) ⦄) (coinWords : CoinWords)
    (weights : ∀ s, ∃ w : ℕ → Std.Array U64 4#usize, ∀ n : Usize, n.val ≤ 2 ^ 24 →
      nunatak.hash.weight_words s n ⦃ r => r.val = (List.range n.val).map w ⦄)
    (oracle : ∀ s g, ∃ w : ℕ → Std.Array U64 4#usize,
      (∀ n : Usize, n.val ≤ 2 ^ 24 → nunatak.hash.oracle_words s g n ⦃ r => r.val = (List.range n.val).map w ⦄) ∧
      nunatak.hash.coin_head s g.to_slice ⦃ r => fieldAt (bytes r.val) 0 = gf (w 0) ⦄)
    (point : ∀ s x, nunatak.hash.point_words s x ⦃ r => 2 ^ 16 ≤ Nat.ofDigits (2 ^ 64) (nats r.val) ⦄)
    (digest : ∀ k x, Returns (nunatak.hash.digest k x)) (sid : ∀ x, Returns (nunatak.hash.sid x))
    (padName : ∀ s x, Returns (nunatak.hash.pad_name s x)) (hedge : ∀ seed clock k, Returns (nunatak.hash.hedge seed clock k)) :
    Defined := by
  refine { stream, coinWords, weights, oracle, point, digest, sid, padName, hedge
           mac := fun k l d => returns_of (R.mac k l d), etaKey := fun k s n => returns_of (R.etaKey k s n)
           link := fun k s => returns_of (R.link k s)
           nonce := fun k s n => spec_mono (R.nonce k s n) fun r h => ?_
           attempt := fun k s n => spec_mono (R.attempt k s n) fun r h => ?_
           eta := fun k s n => spec_mono (R.eta k s n) fun r h => nats_shape h fun _ => ZMod.val_lt _
           masks := fun k s n => spec_mono (R.masks k s n) fun r h =>
             ⟨(nats_shape h.1 fun _ => ZMod.val_lt _).2, (nats_shape h.2 fun _ => ZMod.val_lt _).2⟩
           chi := fun k s => spec_mono (R.chi k s) fun r h => ?_
           keyMasks := fun k s => spec_mono (R.keyMasks k s) fun r h => ⟨h.1, fun t ht => ?_⟩ }
  · have a := nats_shape (m := q) h.1 fun i => Nat.div_lt_of_lt_mul (ZMod.val_lt _)
    have b := nats_shape (m := 8) h.2 fun _ => ZMod.val_lt _
    exact ⟨a.1, b.1, a.2, b.2⟩
  · have a := ints_shape (a := -171) (b := 170) h.1 fun i => by
      have := ((O.attempt (bytes k.val) (bytes s.val) n.val).1 i).isLt; unfold maskOf; omega
    have b := ints_shape (a := -9) (b := 8) h.2.1 fun i => by
      have := ((O.attempt (bytes k.val) (bytes s.val) n.val).2.1 i).isLt; unfold mask'Of; omega
    have c := nats_shape (m := 16) h.2.2 fun _ => Fin.isLt _
    exact ⟨a.1, b.1, c.1, a.2, b.2, c.2⟩
  · have e : nats r.val = chiWords _ := h
    refine ⟨?_, fun x hx => ?_⟩
    · have := congrArg List.length e
      rw [chiWords, List.length_flatten, List.map_ofFn, List.sum_ofFn] at this
      simp only [nats, Function.comp_def, List.length_append, List.length_ofFn, List.length_map] at this
      rw [this]; simp
    · have y : x.val ∈ nats r.val := List.mem_map_of_mem hx
      rw [e] at y
      obtain ⟨_, hl, y⟩ := List.mem_flatten.1 y
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
      rcases List.mem_append.1 y with y | y <;> obtain ⟨i, y⟩ := List.mem_ofFn.1 y <;> exact y ▸ ZMod.val_lt _
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have := h.2 ⟨j, h.1 ▸ hj⟩
    rw [getElem!_pos r.val j hj] at this
    exact (nats_shape this fun _ => ZMod.val_lt _).2

end Refine.Nunatak.Engine
