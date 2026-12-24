import Refine.SeedEngineFirm.Statement.Crew
import Refine.SeedEngineFirm.Proof.Base
import Refine.SeedEngineFirm.Proof.Fit.Through
import Refine.SeedEngine.Proof.Draw.TensSinkBits
import Refine.SeedEngine.Proof.Draw.SinkBits
import Refine.SeedEngine.Proof.Long.Base
/-! # The search for the sets that miss a set -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Crew
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Fit
open Common (Bytes)

theorem bit_or {l : List U64} {a r : ℕ} {v x : U64} {b : Bool} (ha : a < l.length) (hr : r < 64) (hv : v.val = b.toNat <<< r % U64.size)
    (hx : x.val = (l[a]).val ||| v.val) (j : ℕ) : bit (l.set a x) j = (bit l j || (decide (j = 64 * a + r) && b)) := by
  rw [bit_eq, bit_eq]
  by_cases c : j / 64 = a
  · rw [c, getElem!_pos _ _ (by simpa using ha), List.getElem_set_self, hx, Nat.testBit_or, getElem!_pos l a ha, hv, U64.size, U64.numBits,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    congr 1
    by_cases k : j % 64 = r
    · rw [k, decide_eq_true (show j = 64 * a + r by omega)]; cases b <;> simp; omega
    · rw [decide_eq_false (show j ≠ 64 * a + r by omega), Bool.false_and]
      by_cases k' : j % 64 ≥ r
      · rw [Nat.testBit_lt_two_pow (b.toNat_le.trans_lt (Nat.one_lt_two_pow (by omega)))]; simp
      · simp [k']
  · rw [decide_eq_false (show j ≠ 64 * a + r by omega)]; simp [List.getElem!_eq_getElem?_getD, Ne.symm c]
/-- Row u of n rows of w words has the bits p u. -/
abbrev Marks (holds : List (alloc.vec.Vec U64)) (n w : ℕ) (p : ℕ → ℕ → Bool) : Prop :=
  Cells (fun (v : alloc.vec.Vec U64) (q : ℕ → Bool) => v.val.length = w ∧ ∀ j, bit v.val j = q j) holds n p
theorem rows_spec (n : Usize) (sets : Slice U32) (hn : n.val ≤ 32) : firm.crew.rows n sets ⦃ r =>
    Marks r.val n.val ((sets.val.length + 63) / 64) fun u j => decide (j < sets.val.length) && (sets.val[j]!).val.testBit u ⦄ := by
  have mark (holds : Slice (alloc.vec.Vec U64)) (B : U32) (i : Usize) {w p} (h : Marks holds.val n.val w p) (hi : i.val / 64 < w) :
      firm.crew.mark holds n B i ⦃ r => Marks r.val n.val w fun u j => p u j || (decide (j = i.val) && B.val.testBit u) ⦄ := by
    unfold firm.crew.mark firm.crew.mark_loop
    refine cells_loop _ (fun s : Slice (alloc.vec.Vec U64) => s.val) (fun _ _ => True) _ _ _ _ rfl h trivial ?_
      fun it it' x e k _ => by simpa [firm.crew.mark_loop.body, e] using k
    intro u it it' x hu e lx hx _
    simp only [firm.crew.mark_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨r, hr⟩
    step as ⟨s, hs, _⟩
    step as ⟨v, back, hv, hback⟩
    rw [getElem!_pos x.val _ (by omega), ← hv] at hx
    step as ⟨q, hq⟩
    step as ⟨y, back1, hy, hback1⟩
    step as ⟨z, hz, _⟩
    have ec : c.val = (B.val.testBit u.val).toNat := by rw [hc, UScalar.val_and, hb, ha, U32.cast_U64_val_eq]; exact Gr.bit_val _ _
    refine ⟨_, _, rfl, by rw [hback, Slice.set_val_eq], by simp [hback1, hx.1], fun j => ?_⟩
    rw [hback1, alloc.vec.Vec.set_val_eq, bit_or (by omega) (by omega) (ec ▸ hs) (by rw [hz, UScalar.val_or, hy]), hx.2, hq, hr, Nat.div_add_mod]
  unfold firm.crew.rows firm.crew.rows_loop
  step as ⟨w, hw⟩
  have hw : w.val = (sets.val.length + 63) / 64 := by simpa using hw
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl w as ⟨v, hv⟩
  step with fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneU64) v (vecClone_eq _ (fun _ => rfl) v) n as ⟨holds, hh⟩
  refine index_loop _ (fun i (x : alloc.vec.Vec (alloc.vec.Vec U64)) => Marks x.val n.val ((sets.val.length + 63) / 64)
    fun u j => decide (j < i) && (sets.val[j]!).val.testBit u) _ _ _ _ (by simp) ⟨by simp [hh], fun u hu => ?_⟩ ?_ ?_
  · rw [hh, getElem!_pos _ _ (by simpa using hu), List.getElem_replicate]
    exact ⟨by simp [hw, hv], fun j => by rw [bit_eq, hv, Residue.replicate_zero rfl]; simp⟩
  · intro i it it' x hi e h
    have hi : i.val < sets.val.length := by simpa using hi
    simp only [firm.crew.rows_loop.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut, slice_at sets i hi]
    step with mark x.slice _ i h (by omega) as ⟨r, hr⟩
    refine ⟨_, rfl, hr.1, fun u hu => ⟨(hr.2 u hu).1, fun j => ((hr.2 u hu).2 j).trans ?_⟩⟩
    by_cases c : j = i.val
    · simp [c]
    · simp only [c, decide_false, Bool.false_and, Bool.or_false, show j < i.val + 1 ↔ j < i.val by omega]
  · intro it it' x e h
    simp only [firm.crew.rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem places_spec (c : Usize) : firm.crew.places c ⦃ r => nats r.val = List.range c.val ⦄ := by
  unfold firm.crew.places firm.crew.places_loop
  refine spec_mono (list_loop _ (·.val) id (fun _ => True) c _ rfl ?_ fun it it' x e => by simp [firm.crew.places_loop.body, e]) fun r h => by simpa [nats] using h.1
  intro i it it' x hi e l
  simp only [firm.crew.places_loop.body, e, bind_tc_ok]
  step as ⟨y, hy⟩
  exact ⟨_, _, rfl, hy, rfl⟩
theorem meet_spec (holds : Slice (alloc.vec.Vec U64)) (U : U32) (met : Slice U64) {n p} (h : Marks holds.val n met.val.length p) (hU : U.val < 2 ^ n) :
    firm.crew.meet holds U met ⦃ r => r.val.length = met.val.length ∧ ∀ j, bit r.val j = true ↔ ∃ u, U.val.testBit u ∧ p u j ⦄ := by
  have join (x row : Slice U64) (hl : row.val.length = x.val.length) :
      firm.crew.join x row ⦃ r => r.val.length = x.val.length ∧ ∀ j, bit r.val j = (bit x.val j || bit row.val j) ⦄ := by
    unfold firm.crew.join firm.crew.join_loop
    refine cells_loop (Is := Eq) (Is' := Eq) (u := fun w => x.val[w]!) (fun w => x.val[w]! ||| row.val[w]!) (·.val) (fun _ _ => True) _ _ _ _ (by simp)
      ⟨rfl, fun _ _ => rfl⟩ trivial ?_ fun it it' y e k _ => ?_
    · intro w it it' y hw e ly hy _
      simp only [firm.crew.join_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at row w (by omega), slice_at y w (by omega), Std.lift,
        slice_put y w _ (by omega), hy]
      exact (spec_ok _).2 ⟨_, _, rfl, Slice.set_val_eq .., rfl, trivial⟩
    · simp only [firm.crew.join_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, k.1, fun j => ?_⟩
      rw [bit_eq, bit_eq, bit_eq]
      by_cases c : j / 64 < x.val.length
      · rw [k.2 _ c, UScalar.val_or, Nat.testBit_or]
      · rw [getElem!_neg y.val _ (by rw [k.1]; exact c), getElem!_neg x.val _ c, getElem!_neg row.val _ (by rw [hl]; exact c), Bool.or_self]
  unfold firm.crew.meet firm.crew.meet_loop
  step with Polys.fill_spec (c := core.clone.CloneU64) met 0#u64 rfl as ⟨z, hz⟩
  refine loop.spec_decr_nat (fun s : U32 × Slice U64 => s.1.val) (fun s : U32 × Slice U64 => s.2.val.length = met.val.length ∧
    (∀ u, s.1.val.testBit u → U.val.testBit u) ∧ ∀ j, bit s.2.val j = true ↔ ∃ u, U.val.testBit u ∧ ¬ s.1.val.testBit u ∧ p u j) _ _ _ ?_
    ⟨by simp [hz], fun _ => id, fun j => by rw [bit_eq, hz, Residue.replicate_zero rfl]; simp +contextual⟩
  rintro ⟨l, x⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold firm.crew.meet_loop.body
  split <;> rename_i c
  · have c : l.val ≠ 0 := by simpa [UScalar.eq_equiv] using c
    step with Draw.Tens.low_bit32 l c as ⟨u, u1, u2, u3⟩
    have lt : u.val < n := (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit (h2 _ u2)).trans_lt hU)
    have eu : (UScalar.cast .Usize u).val = u.val := U32.cast_Usize_val_eq u
    have row := h.2 _ lt
    simp only [Std.lift, bind_tc_ok, slice_at holds (UScalar.cast .Usize u) (by rw [h.1]; omega), eu]
    step with join x (holds.val[u.val]!).deref (by rw [deref_val, row.1, h1]) as ⟨y, y1, y2⟩
    step as ⟨d, hd⟩
    have e (i) : (l &&& d).val.testBit i = (l.val.testBit i && decide (i ≠ u.val)) := by rw [UScalar.val_and, hd]; exact u3 i
    refine ⟨y1.trans h1, fun i k => h2 i (by rw [e] at k; exact (Bool.and_eq_true_iff.1 k).1), fun j => ?_,
      by rw [UScalar.val_and]; exact Nat.and_le_right.trans_lt (by omega)⟩
    simp only [y2, deref_val, row.2, Bool.or_eq_true, h3, e, Bool.and_eq_true, decide_eq_true_eq, not_and, not_not]
    refine ⟨fun k => k.elim (fun ⟨i, a, b, c⟩ => ⟨i, a, fun k => absurd k b, c⟩) fun k => ⟨_, h2 _ u2, fun _ => rfl, k⟩, fun ⟨i, a, b, c⟩ => ?_⟩
    by_cases k : l.val.testBit i
    exacts [.inr (b k ▸ c), .inl ⟨i, a, k, c⟩]
  · have c : l.val = 0 := by simpa [UScalar.eq_equiv] using c
    exact (spec_ok _).2 ⟨h1, by simpa [c] using h3⟩
theorem few_items {l : List ℕ} {c : ℕ} (h : l.Nodup) (hl : ∀ i ∈ l, i < c) : l.length ≤ c := by
  simpa using (List.subperm_of_subset h fun i hi => List.mem_range.2 (hl i hi)).length_le
theorem free_spec (W : Words64) (met : Slice U64) (c : Usize) (hc : c.val < 2 ^ 40) (hm : met.val.length = (c.val + 63) / 64) :
    firm.crew.free met c (alloc.vec.Vec.new Usize) ⦃ r => (nats r.val).Nodup ∧ ∀ i, i ∈ nats r.val ↔ i < c.val ∧ bit met.val i = false ⦄ := by
  have := umax W
  have one (fr : U64) (w : Usize) (v : alloc.vec.Vec Usize) (hw : w.val < 2 ^ 40) (h1 : (nats v.val).Nodup) (h2 : ∀ i ∈ nats v.val, i < 64 * w.val ∧ i < c.val) :
      firm.crew.free_in fr w c v ⦃ r => (nats r.val).Nodup ∧ ∀ i, i ∈ nats r.val ↔ i ∈ nats v.val ∨ ∃ b, i = 64 * w.val + b ∧ fr.val.testBit b ∧ i < c.val ⦄ := by
    unfold firm.crew.free_in firm.crew.free_in_loop
    refine loop.spec_decr_nat (fun s : U64 × alloc.vec.Vec Usize => s.1.val) (fun s : U64 × alloc.vec.Vec Usize => (nats s.2.val).Nodup ∧
      (∀ b, s.1.val.testBit b → fr.val.testBit b) ∧ ∀ i, i ∈ nats s.2.val ↔ i ∈ nats v.val ∨
        ∃ b, i = 64 * w.val + b ∧ fr.val.testBit b ∧ ¬ s.1.val.testBit b ∧ i < c.val) _ _ _ ?_ ⟨h1, fun _ => id, by simp +contextual⟩
    rintro ⟨l, x⟩ ⟨k1, k2, k3⟩
    dsimp only at k1 k2 k3 ⊢
    unfold firm.crew.free_in_loop.body firm.crew.open
    by_cases z : l.val = 0
    · rw [if_neg (by simpa [UScalar.eq_equiv] using z), bind_tc_ok, if_neg (by simp)]
      exact (spec_ok _).2 ⟨k1, by simpa [z] using k3⟩
    have low := lowest z l.hBounds
    have cut := Draw.lowest_bit z l.hBounds
    rw [if_pos (by simpa [UScalar.eq_equiv] using z)]
    simp only [bind_assoc_eq]
    step as ⟨a, ha⟩
    step as ⟨t, ht⟩
    rw [← ht] at low cut
    have et : (UScalar.cast .Usize t).val = t.val := U32.cast_Usize_val_eq t
    simp only [Std.lift, bind_tc_ok]
    step as ⟨p, hp⟩
    split <;> rename_i k
    · have k : p.val < c.val := by simpa using k
      have len := few_items k1 fun i hi => ((k3 i).1 hi).elim (fun h => (h2 i h).2) fun ⟨_, _, _, _, h⟩ => h
      rw [nats_length] at len
      step as ⟨a', ha'⟩
      step as ⟨t', ht'⟩
      obtain rfl : t' = t := UScalar.eq_of_val_eq (ht'.trans ht.symm)
      step as ⟨q, hq⟩
      step as ⟨y, hy⟩
      step as ⟨d, hd⟩
      have e (i) : (l &&& d).val.testBit i = (l.val.testBit i && decide (i ≠ t'.val)) := by rw [UScalar.val_and, hd]; exact cut.2.2 i
      have ey : nats y.val = nats x.val ++ [64 * w.val + t'.val] := by rw [hy, nats_append]; simp [nats]; omega
      refine ⟨ey ▸ List.nodup_append.2 ⟨k1, by simp, fun i hi j hj => ?_⟩, fun i k => k2 i (by rw [e] at k; exact (Bool.and_eq_true_iff.1 k).1), fun i => ?_,
        by rw [UScalar.val_and]; exact Nat.and_le_right.trans_lt (by omega)⟩
      · obtain rfl := List.mem_singleton.1 hj
        rintro rfl
        exact ((k3 _).1 hi).elim (fun h => by have := (h2 _ h).1; omega) fun ⟨b, e, _, h, _⟩ => h ((show t'.val = b by omega) ▸ low.2.1)
      · simp only [ey, List.mem_append, List.mem_singleton, k3, e, Bool.and_eq_true, decide_eq_true_eq, not_and, not_not, or_assoc]
        refine or_congr_right ⟨fun h => h.elim (fun ⟨b, e, f, g, h⟩ => ⟨b, e, f, fun k => absurd k g, h⟩) fun h => ⟨_, h, k2 _ low.2.1, fun _ => rfl, by omega⟩,
          fun ⟨b, e, f, g, h⟩ => ?_⟩
        by_cases k : l.val.testBit b
        exacts [.inr (g k ▸ e), .inl ⟨b, e, f, k, h⟩]
    · have k : c.val ≤ p.val := by simpa using k
      refine (spec_ok _).2 ⟨k1, fun i => (k3 i).trans (or_congr_right (exists_congr fun b => ⟨fun ⟨e, f, _, h⟩ => ⟨e, f, h⟩, fun ⟨e, f, h⟩ => ⟨e, f, ?_, h⟩⟩))⟩
      rw [low.2.2 b (by omega)]; simp
  unfold firm.crew.free firm.crew.free_loop
  refine index_loop _ (fun w (v : alloc.vec.Vec Usize) => (nats v.val).Nodup ∧ ∀ i, i ∈ nats v.val ↔ i < 64 * w ∧ i < c.val ∧ bit met.val i = false)
    _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro w it it' v hw e ⟨h1, h2⟩
    have hw : w.val < met.val.length := by simpa using hw
    simp only [firm.crew.free_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at met w hw, Std.lift]
    step with one _ w v (by omega) h1 (fun i hi => ⟨((h2 i).1 hi).1, ((h2 i).1 hi).2.1⟩) as ⟨r, r1, r2⟩
    have flip (b) : (~~~met.val[w.val]!).val.testBit b = (decide (b < 64) && !(met.val[w.val]!).val.testBit b) := BitVec.getLsbD_not (x := (met.val[w.val]!).bv) (i := b)
    refine ⟨_, rfl, r1, fun i => ?_⟩
    simp only [r2, h2, flip, bit_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨by omega, b⟩) fun ⟨b, e, ⟨f, g⟩, h⟩ => ⟨by omega, h, ?_⟩, fun ⟨a, b, d⟩ => ?_⟩
    · rwa [show i / 64 = w.val by omega, show i % 64 = b by omega]
    · by_cases k : i < 64 * w.val
      exacts [.inl ⟨k, b, d⟩, .inr ⟨i % 64, by omega, ⟨by omega, by rwa [show i / 64 = w.val by omega] at d⟩, b⟩]
  · rintro it it' v e ⟨h1, h2⟩
    simp only [firm.crew.free_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun i => (h2 i).trans (and_iff_right_of_imp fun h => by simp; omega)⟩

end Refine.SeedEngineFirm.Proof.Crew
