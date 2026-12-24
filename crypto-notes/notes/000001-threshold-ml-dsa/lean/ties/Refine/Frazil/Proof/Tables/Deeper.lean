import Refine.Frazil.Statement.Levers
import Refine.Frazil.Proof.Tables.Scripts
/-! # The calls that read a deeper table -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical
open frazil.tables (Gates Value Terms Table)
open frazil.tables.levers (Deeper Lanes)
variable {T : Deeper} {w t : ℕ}

theorem own_val : tables.levers.OWN.val = 17 := by unfold tables.levers.OWN; rfl
theorem group_val : tables.levers.GROUP.val = 64 := by unfold tables.levers.GROUP; rfl
theorem coins_val : tables.levers.COINS.val = 5 := by unfold tables.levers.COINS; rfl
theorem _root_.Refine.Frazil.Tables.FitDeeper.le (h : FitDeeper T w t) : 3 ≤ w ∧ w ≤ 7 ∧ T.cells.bits.val ≤ 64 :=
  ⟨h.sizes.1, h.cells.cells.2.2, h.cells.bits⟩
theorem width_spec (h : FitDeeper T w t) : Deeper.width T ⦃ r => r.val = w ⦄ := index_spec _ w h.cells
/-- The two magnitudes of cell 0 in row g. -/
theorem cell_spec (h : FitDeeper T w t) (g : Usize) (hg : g.val < 17) {α : Type} (f : U8 → U8 → Result α) (P : α → Prop)
    (hf : ∀ x y, x.val = ownAt T w g.val 0 → y.val = (nats T.halves.val)[g.val]! → f x y ⦃ P ⦄) :
    (do let i ← Deeper.width T
        let i1 ← i - 2#usize
        let i2 ← g <<< i1
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) T.own i2
        let y ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) T.halves g
        f x y) ⦃ P ⦄ := by
  obtain ⟨a, b, -⟩ := h.le
  obtain ⟨r1, r2, -⟩ := h.rows
  step with width_spec h as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step with shl_eq g j (by omega) (by omega) as ⟨k, hk⟩
  have e : j.val = w - 2 := by omega
  rw [e] at hk
  have : k.val < T.own.val.length := by rw [hk, r1]; exact Nat.mul_lt_mul_of_pos_left hg (by positivity)
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  refine hf x y ?_ ?_
  · rw [hx, ownAt, Nat.add_zero, ← hk]; simp [nats, this]
  · rw [hy]; simp [nats, show g.val < T.halves.val.length by omega]
theorem split_spec (h : FitDeeper T w t) : Deeper.split T ⦃ r => (r = true ↔ Split T w) ⦄ := by
  unfold Deeper.split Deeper.split_loop
  refine index_loop _ (fun k (o : Bool) => o = true ↔ ∃ G < k, ownAt T w G 0 ≠ (nats T.halves.val)[G]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi en ho
    rw [own_val] at hi
    unfold Deeper.split_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok]
    refine cell_spec h i hi _ _ fun x y hx hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.or_eq_true, ho, Nat.exists_lt_succ_right, bne_iff_ne, ← hx, ← hy, Ne, Ne, UScalar.eq_equiv]
  · intro it it' o en ho
    unfold Deeper.split_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [own_val] at ho⟩
theorem own_bits_spec (h : FitDeeper T w t) : Deeper.own_bits T ⦃ r => r.val = w + 15 + if Split T w then 1 else 0 ⦄ := by
  obtain ⟨a, b, -⟩ := h.le
  have := own_val
  have := small_max
  unfold Deeper.own_bits
  step with width_spec h as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step with split_spec h as ⟨s, hs⟩
  simp only [lift, bind_tc_ok]
  have e : (UScalar.cast_fromBool .Usize s).val = if Split T w then 1 else 0 := by
    rw [← hs]; cases s <;> simp
  have : (UScalar.cast_fromBool .Usize s).val ≤ 1 := by rw [e]; split <;> omega
  step as ⟨r, hr⟩
  omega
theorem coin_bits_spec (h : FitDeeper T w t) : Deeper.coin_bits T ⦃ r => r.val = w + t - 18 ⦄ := by
  obtain ⟨a, b, c⟩ := h.le
  have := h.sizes
  have := own_val
  have := small_max
  unfold Deeper.coin_bits
  step with width_spec h as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  omega
theorem gapAt_last (h : FitDeeper T w t) (i : ℕ) : gapAt T w i 17 = false := by
  obtain ⟨r1, r2, -⟩ := h.rows
  rw [gapAt, ownAt, getElem!_neg _ _ (by simp [r1]), getElem!_neg _ _ (by simp [r2])]
  simp
theorem set_at {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (x : α) (h : i < l.length) : (l.set i x)[j]! = if i = j then x else l[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_set]; split_ifs <;> simp
theorem gaps_spec (h : FitDeeper T w t) (i : Usize) (hi : i.val < 8) :
    Deeper.gaps T i ⦃ r => r.val.length = 18 ∧ ∀ G ≤ 17, (r.val[G]!).val = (gapAt T w i.val G).toNat ⦄ := by
  have := own_val
  have := small_max
  unfold Deeper.gaps Deeper.gaps_loop
  step as ⟨n, hn⟩
  step as ⟨v, hv, hl⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec U128) => o.val.length = 18 ∧ (o.val[17]!).val = 0 ∧
    ∀ G < k, (o.val[G]!).val = (gapAt T w i.val G).toNat) _ _ _ _ (by simp) ⟨by simp [hv]; omega, ?_, by simp⟩ ?_ ?_
  · rw [hv, show n.val = 18 by omega]; rfl
  · intro g it it' o hg en ⟨h1, h2, h3⟩
    rw [own_val] at hg
    unfold Deeper.gaps_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok]
    refine cell_spec h g hg _ _ fun x y hx hy => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨s, hs⟩
    step as ⟨z, back, hz, hb⟩
    refine ⟨_, rfl, by simp [hb, h1], ?_, fun G hG => ?_⟩
    · rw [hb, alloc.vec.Vec.set_val_eq, set_at _ _ _ _ (by omega), if_neg (by omega), h2]
    rw [hb, alloc.vec.Vec.set_val_eq, set_at _ _ _ _ (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hG with c | rfl
    · rw [if_neg (by omega), h3 G c]
    · rw [if_pos rfl, U8.cast_U128_val_eq, UScalar.val_and, hs, gapAt, ← hx, ← hy, UScalar.val_xor,
        show (1#u8).val = 1 from rfl, Nat.and_one_is_mod, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  · intro it it' o en ⟨h1, h2, h3⟩
    unfold Deeper.gaps_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun G hG => ?_⟩
    rcases Nat.lt_or_eq_of_le hG with c | rfl
    · exact h3 G (by rwa [own_val])
    · rw [h2, gapAt_last h]; rfl

end Refine.Frazil.Tables.Proof
