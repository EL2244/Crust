import Refine.Pingo.Proof.Engine.Check.Runs
/-! # The right vector over the small field -/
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
variable (τ : Tower)

theorem steps (n w : Usize) (h : 0 < w.val) : core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) ⟨0#usize, n⟩ w = ok ⟨⟨0#usize, n⟩, w⟩ := by
  have : w.val ≠ 0 := by omega
  simp [core.iter.traits.iterator.Iterator.step_by.trait_default, core.iter.traits.iterator.Iterator.step_by.default, this]
theorem clone_array {T : Type} {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (a : Std.Array T N) :
    (core.clone.CloneArray N inst).clone a = ok a := by
  obtain ⟨b, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact e
theorem here_spec (n k : Usize) (h : k.val < n.val) : (do let i ← n - k; if i < check.SIDE then n - k else ok check.SIDE : Result Usize) ⦃ m =>
    m.val = min 32 (n.val - k.val) ⦄ := by
  have := side
  step as ⟨i, hi⟩
  split
  · step as ⟨j, hj⟩; scalar_tac
  · simp only [spec_ok]; scalar_tac
theorem small_runs_spec (y : alloc.vec.Vec U8) (s k : Usize) (hs : s.val ≤ y.length) (hk : k.val ≤ 32) : check.Right.runs (.Small y) s k ⦃ r =>
    IsMasks τ r fun i => if i < k.val ∧ s.val + i < y.length then τ.byte (y.val[s.val + i]!).val else 0 ⦄ := by
  have inner (b : Std.Array U8 32#usize) (o : Runs) (c : Usize) (hc : c.val < 8) : check.Right.runs_loop0_loop0 ⟨0#usize, check.SIDE⟩ b o c ⦃ r =>
      ∀ e < 8, ∀ i < 32, (g2 r e i).val = if e = c.val then (if (b.val[i]!).val.testBit c.val then 2 ^ 32 - 1 else 0) else (g2 o e i).val ⦄ := by
    unfold check.Right.runs_loop0_loop0
    refine index_loop _ (fun d (r : Runs) => ∀ e < 8, ∀ i < 32, (g2 r e i).val =
      if e = c.val ∧ i < d then (if (b.val[i]!).val.testBit c.val then 2 ^ 32 - 1 else 0) else (g2 o e i).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro d it it' r hd e ih
      rw [side] at hd
      simp only [check.Right.runs_loop0_loop0.body, e, bind_tc_ok, lift]
      step with idx as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨w, hw⟩
      step with idx_mut as ⟨u, bk, hu, h0⟩; subst h0
      step with upd as ⟨v, hv⟩
      refine ⟨_, rfl, fun f hf i hi => ?_⟩
      rw [g2_row _ _ (by simpa using hc)]
      split
      · subst f
        rw [hv, row_set _ _ (by simpa using hd)]
        split
        · subst i
          rw [if_pos ⟨rfl, by omega⟩, neg_bit y w c.val x.val (by rw [hy]; simp) hw, hx]
        · rw [hu, ← g2, ih _ hc i hi]; congr 1; simp; omega
      · rw [ih f hf i hi]; simp [*]
    · intro it it' r e ih
      simp only [check.Right.runs_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun f hf i hi => by rw [ih f hf i hi]; simp [side, hi]⟩
  have outer (b : Std.Array U8 32#usize) (o : Runs) : check.Right.runs_loop0 ⟨0#usize, 8#usize⟩ b o ⦃ r =>
      IsMasks τ r fun i => τ.byte (b.val[i]!).val ⦄ := by
    unfold check.Right.runs_loop0
    refine index_loop _ (fun d (r : Runs) => ∀ c < d, ∀ i < 32, (g2 r c i).val = if (b.val[i]!).val.testBit c then 2 ^ 32 - 1 else 0)
      _ _ _ _ (by simp) (fun _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_
    · intro d it it' r hd e ih
      have hd : d.val < 8 := by simpa using hd
      simp only [check.Right.runs_loop0.body, e, bind_tc_ok]
      step with inner as ⟨r', hr⟩
      refine ⟨_, rfl, fun c hc i hi => ?_⟩
      rw [hr c (by omega) i hi]
      split
      · subst c; rfl
      · exact ih c (by omega) i hi
    · intro it it' r e ih
      simp only [check.Right.runs_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, masks_of τ ih⟩
  unfold check.Right.runs
  dsimp only
  step as ⟨a, ha⟩
  have : (if a < k then y.len - s else ok k) ⦃ m => m.val = min k.val (y.length - s.val) ⦄ := by
    split
    · step as ⟨j, hj⟩; scalar_tac
    · simp only [spec_ok]; scalar_tac
  step with this as ⟨m, hm⟩
  have big : y.length ≤ Usize.max := y.property
  step as ⟨t, back, h1, h2, h3⟩
  step as ⟨j, hj⟩
  step as ⟨u, hu, hu'⟩
  have lu : u.val.length = m.val := by simpa [hj] using hu'
  have lt : t.length = u.length := by rw [h2]; exact lu.symm
  step as ⟨w, hw⟩
  step with outer as ⟨r, hr⟩
  rw [loan]
  refine (spec_ok _).2 ⟨hr.1, fun i hi => (hr.2 i hi).trans ?_⟩
  dsimp only
  rw [h3, hw, setSlice_bang _ _ _ _ (by rw [lu]; rw [Array.repeat_val, List.length_replicate]; exact (by omega : 0 + m.val ≤ 32)), lu]
  by_cases c : i < m.val
  · rw [if_pos (by omega), if_pos (by omega), hu, List.getElem!_slice _ _ _ _ ⟨by rw [hj]; show _ ≤ y.length; omega, by omega⟩]; rfl
  · rw [if_neg (by omega), if_neg (by omega), repeat_bang (N := 32#usize) _ _ hi]; exact byte_zero τ
theorem small_runs_of {y n Y} (h : IsRight τ (.Small y) n Y) (s k : Usize) (hs : s.val ≤ n) (hk : k.val ≤ 32) :
    check.Right.runs (.Small y) s k ⦃ r => IsMasks τ r fun i => if i < k.val then Y (s.val + i) else 0 ⦄ :=
  spec_mono (small_runs_spec τ y s k (h.1 ▸ hs) hk) fun r hr => ⟨hr.1, fun i hi => (hr.2 i hi).trans (by
    dsimp only
    rw [h.1]
    by_cases c : i < k.val
    · by_cases d : s.val + i < n
      · rw [if_pos ⟨c, d⟩, if_pos c, h.2.1 _ d]
      · rw [if_neg (by omega), if_pos c, h.2.2 _ (by omega)]
    · rw [if_neg (by omega), if_neg c])⟩
theorem weigh_small (mul : alloc.vec.Vec (Std.Array ext.Ext 8#usize)) (a : Runs) (j : Usize) (hj : j.val < mul.length) (m : Runs) {w : τ.E} {y}
    (hw : ∀ c < 8, extVal τ ((mul.val[j.val]!).val[c]!) = τ.z ^ c * w) (hm : IsMasks τ m y) :
    check.Right.at_coin_loop1_loop0_loop0 ⟨0#usize, 8#usize⟩ mul a j m ⦃ r => ∀ i < 32, runAt τ r i = runAt τ a i + w * y i ⦄ := by
  let q (c e : ℕ) : ℕ := (((mul.val[j.val]!).val[c]!).val[e]!).val
  have inner (o : Runs) (c d : Usize) (hc : c.val < 8) (hd : d.val < 8) :
      check.Right.at_coin_loop1_loop0_loop0_loop0_loop0 ⟨0#usize, check.SIDE⟩ mul o j m c d ⦃ r =>
      ∀ e < 8, ∀ i < 32, (g2 r e i).val = if e = d.val then (g2 o e i).val ^^^ (q c.val e &&& (g2 m c.val i).val) else (g2 o e i).val ⦄ := by
    unfold check.Right.at_coin_loop1_loop0_loop0_loop0_loop0
    refine index_loop _ (fun k (r : Runs) => ∀ e < 8, ∀ i < 32, (g2 r e i).val = if e = d.val ∧ i < k then
      (g2 o e i).val ^^^ (q c.val e &&& (g2 m c.val i).val) else (g2 o e i).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' r hk e ih
      rw [side] at hk
      simp only [check.Right.at_coin_loop1_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨p, hp⟩
      rw [← getElem!_pos] at hp; subst hp
      iterate 6 (step with idx as ⟨_, h0⟩; subst h0)
      step with idx_mut as ⟨u, bk, hu, h0⟩; subst h0
      step with upd as ⟨v, hv⟩
      refine ⟨_, rfl, fun f hf i hi => ?_⟩
      rw [g2_row _ _ (by simpa using hd)]
      split
      · subst f
        rw [hv, row_set _ _ (by simpa using hk)]
        split
        · subst i
          have := ih _ hd _ hk
          rw [if_neg (by omega)] at this
          rw [if_pos ⟨rfl, by omega⟩, UScalar.val_xor, UScalar.val_and, ← this]; rfl
        · rw [hu, ← g2, ih _ hd i hi]; congr 1; simp; omega
      · rw [ih f hf i hi]; simp [*]
    · intro it it' r e ih
      simp only [check.Right.at_coin_loop1_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun f hf i hi => by rw [ih f hf i hi]; simp [side, hi]⟩
  have middle (o : Runs) (c : Usize) (hc : c.val < 8) : check.Right.at_coin_loop1_loop0_loop0_loop0 ⟨0#usize, 8#usize⟩ mul o j m c ⦃ r =>
      ∀ e < 8, ∀ i < 32, (g2 r e i).val = (g2 o e i).val ^^^ (q c.val e &&& (g2 m c.val i).val) ⦄ := by
    unfold check.Right.at_coin_loop1_loop0_loop0_loop0
    refine index_loop _ (fun k (r : Runs) => ∀ e < 8, ∀ i < 32, (g2 r e i).val = if e < k then
      (g2 o e i).val ^^^ (q c.val e &&& (g2 m c.val i).val) else (g2 o e i).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' r hk e ih
      have hk : k.val < 8 := by simpa using hk
      simp only [check.Right.at_coin_loop1_loop0_loop0_loop0.body, e, bind_tc_ok]
      step with inner as ⟨r', hr⟩
      refine ⟨_, rfl, fun f hf i hi => ?_⟩
      rw [hr f hf i hi, ih f hf i hi]
      split
      · subst f; rw [if_neg (by omega), if_pos (by omega)]
      · congr 1; simp; omega
    · intro it it' r e ih
      simp only [check.Right.at_coin_loop1_loop0_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun f hf i hi => by rw [ih f hf i hi]; simp [hf]⟩
  unfold check.Right.at_coin_loop1_loop0_loop0
  refine index_loop _ (fun k (r : Runs) => ∀ i < 32, runAt τ r i = runAt τ a i + w * ∑ c ∈ range k, bitE τ (g2 m c i).val 0 * τ.z ^ c)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e ih
    have hk : k.val < 8 := by simpa using hk
    simp only [check.Right.at_coin_loop1_loop0_loop0.body, e, bind_tc_ok]
    step with middle as ⟨r', hr⟩
    refine ⟨_, rfl, fun i hi => ?_⟩
    have : runAt τ r' i = runAt τ r i + bitE τ (g2 m k.val i).val 0 * extVal τ ((mul.val[j.val]!).val[k.val]!) := by
      simp only [runAt, extVal, planes, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      have := hr c (Finset.mem_range.1 hc) i hi
      rw [g2] at this
      rw [this, plane_xor, plane_mask τ _ (g2 m k.val i).val (U32.lt_succ_max _) (hm.1 _ hk i hi)]; simp only [g2, q]; ring
    rw [this, ih i hi, hw _ hk, Finset.sum_range_succ]; ring
  · intro it it' r e ih
    simp only [check.Right.at_coin_loop1_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun i hi => by rw [ih i hi, ← hm.2 i hi]; rfl⟩
theorem powers_spec (ws : Slice ext.Ext) (m : alloc.vec.Vec (Std.Array ext.Ext 8#usize)) (hm : m.length = ws.length) :
    check.Right.at_coin_loop0 ⟨0#usize, ws.len⟩ ws m ⦃ r => r.length = ws.length ∧
      ∀ j < ws.length, ∀ c < 8, extVal τ ((r.val[j]!).val[c]!) = τ.z ^ c * extVal τ ws.val[j]! ⦄ := by
  have inner (o : alloc.vec.Vec (Std.Array ext.Ext 8#usize)) (j : Usize) (ho : o.length = ws.length) (hj : j.val < ws.length) :
      check.Right.at_coin_loop0_loop0 ⟨0#usize, 8#usize⟩ ws o j ⦃ r => r.length = ws.length ∧ (∀ i, i ≠ j.val → r.val[i]! = o.val[i]!) ∧
        ∀ c < 8, extVal τ ((r.val[j.val]!).val[c]!) = τ.z ^ c * extVal τ ws.val[j.val]! ⦄ := by
    unfold check.Right.at_coin_loop0_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec (Std.Array ext.Ext 8#usize)) => r.length = ws.length ∧ (∀ i, i ≠ j.val → r.val[i]! = o.val[i]!) ∧
      ∀ c < k, extVal τ ((r.val[j.val]!).val[c]!) = τ.z ^ c * extVal τ ws.val[j.val]!) _ _ _ _ (by simp) ⟨ho, by simp, by simp⟩ ?_ ?_
    · rintro k it it' r hk e ⟨i1, i2, i3⟩
      have hk : k.val < 8 := by simpa using hk
      simp only [check.Right.at_coin_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨p, hp⟩
      step with scale_spec τ as ⟨u, hu⟩
      step as ⟨a, bk, ha, h0⟩; subst h0
      step with upd as ⟨v, hv⟩
      have : p.val = 2 ^ k.val := by
        rw [hp, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right (by norm_num) hk).trans_eq (by simp [U8.size, U8.numBits]))
      refine ⟨_, rfl, by simpa using i1, fun i hi => ?_, fun c hc => ?_⟩
      · rw [alloc.vec.Vec.set_val_eq, bang_set _ _ _ _ (by scalar_tac), if_neg hi, i2 i hi]
      · rw [alloc.vec.Vec.set_val_eq, bang_set _ _ _ _ (by scalar_tac), if_pos rfl, hv, row_set _ _ (by simpa using hk)]
        split
        · subst c; rw [hu, this, byte_two_pow τ _ hk, hx, getElem!_pos]
        · rw [ha, ← getElem!_pos]; exact i3 c (by omega)
    · rintro it it' r e ih
      simp only [check.Right.at_coin_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, ih⟩
  unfold check.Right.at_coin_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Std.Array ext.Ext 8#usize)) => r.length = ws.length ∧
    ∀ j < k, ∀ c < 8, extVal τ ((r.val[j]!).val[c]!) = τ.z ^ c * extVal τ ws.val[j]!) _ _ _ _ (by simp) ⟨hm, by simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨i1, i2⟩
    have hk : k.val < ws.length := by simpa using hk
    simp only [check.Right.at_coin_loop0.body, e, bind_tc_ok]
    step with inner as ⟨r', h1, h2, h3⟩
    refine ⟨_, rfl, h1, fun j hj c hc => ?_⟩
    by_cases q : j = k.val
    · rw [q]; exact h3 c hc
    · rw [h2 j q]; exact i2 j (by omega) c hc
  · rintro it it' r e ih
    simp only [check.Right.at_coin_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, ih.1, by simpa using ih.2⟩
/-- The small case of at_coin. -/
theorem small_at_coin_spec {y n Y} (h : IsRight τ (.Small y) n Y) (ws : Slice ext.Ext) (size : Usize) (hl : ws.length ≤ 8) (hs : size.val < 2 ^ 28)
    (hd : 32 ∣ size.val) : check.Right.at_coin (.Small y) ws size ⦃ r => ∃ v, r = .Ok v ∧ IsVector τ v size.val fun k =>
      if k < size.val then ∑ j ∈ range ws.length, extVal τ ws.val[j]! * Y (j * size.val + k) else 0 ⦄ := by
  have big := @usize_big
  unfold check.Right.at_coin
  dsimp only
  step with vector_zero_spec as ⟨_, v, h0, l0, z0⟩; subst h0
  simp only [branch_ok, bind_tc_ok]
  step with alloc.vec.from_elem_spec _ _ _ (clone_array ext.Ext.Insts.CoreCloneClone (fun _ => rfl) _) as ⟨m0, _, hm0⟩
  step with powers_spec τ as ⟨m, m1, m2⟩
  rw [steps _ _ (by simp [side]), bind_tc_ok]
  have inner (k : Usize) (hk : k.val < size.val) (a : Runs) : check.Right.at_coin_loop1_loop0 ⟨0#usize, ws.len⟩ y size y.len m k a ⦃ r =>
      ∀ i < 32, runAt τ r i = runAt τ a i + ∑ j ∈ range ws.length, extVal τ ws.val[j]! * Y (j * size.val + (k.val + i)) ⦄ := by
    unfold check.Right.at_coin_loop1_loop0
    refine index_loop _ (fun q (r : Runs) => ∀ i < 32, runAt τ r i = runAt τ a i + ∑ j ∈ range q, extVal τ ws.val[j]! * Y (j * size.val + (k.val + i)))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' r hj e ih
      have hj : j.val < ws.length := by simpa using hj
      have : j.val * size.val ≤ 8 * 2 ^ 28 := Nat.mul_le_mul (by omega) hs.le
      have ly : y.len.val = n := by simpa using h.1
      simp only [check.Right.at_coin_loop1_loop0.body, e, bind_tc_ok]
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      split
      · step as ⟨p', hp'⟩
        step as ⟨q', hq'⟩
        step with small_runs_of τ h q' check.SIDE (by scalar_tac) side.le as ⟨ms, hms⟩
        step with weigh_small τ m r j (by omega) ms (m2 j.val hj) hms as ⟨r', hr⟩
        refine ⟨_, rfl, fun i hi => ?_⟩
        rw [hr i hi, ih i hi, Finset.sum_range_succ, if_pos (by rw [side]; exact hi), hq', hp', add_assoc, add_assoc]
      · refine (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
        rw [ih i hi, Finset.sum_range_succ, h.2.2 (j.val * size.val + (k.val + i)) (by scalar_tac), mul_zero, add_zero]
    · intro it it' r e ih
      simp only [check.Right.at_coin_loop1_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, by simpa using ih⟩
  refine spec_bind (Pₘ := fun o => Long o size.val ∧ ∀ i < size.val, planes τ (fun c => (vat o c i).val) =
    ∑ j ∈ range ws.length, extVal τ ws.val[j]! * Y (j * size.val + i)) ?_ fun o ho => (spec_ok _).2
      ⟨o, rfl, ho.1, fun i hi => (ho.2 i hi).trans (if_pos hi).symm, fun i hi => if_neg (by omega)⟩
  unfold check.Right.at_coin_loop1
  refine Sq.step_loop _ (fun k (o : check.Vector) => 32 ∣ k ∧ Long o size.val ∧ ∀ i < k, planes τ (fun c => (vat o c i).val) =
    ∑ j ∈ range ws.length, extVal τ ws.val[j]! * Y (j * size.val + i)) _ _ _ _ _ (by simp [side]) (by simp) ⟨by simp, l0, by simp⟩ ?_ ?_
  · rintro k it it' o hk e ⟨i1, i2, i3⟩
    simp only [check.Right.at_coin_loop1.body, e, bind_tc_ok]
    step with inner k hk as ⟨r, hr⟩
    step with vector_put_spec i2 k r check.SIDE side.le (by rw [side]; omega) as ⟨o', l', ho⟩
    rw [side] at ho ⊢
    rw [show min (k.val + 32) size.val = k.val + 32 by omega]
    refine ⟨_, rfl, by omega, l', fun i hi => ?_⟩
    by_cases c : i < k.val
    · rw [← i3 i c]; exact planes_congr τ fun d hd => by rw [ho d hd, if_neg (by omega)]
    · have := hr (i - k.val) (by omega)
      rw [zero_runs τ _ (by omega), zero_add, show k.val + (i - k.val) = i by omega] at this
      rw [← this]; exact planes_congr τ fun d hd => by rw [ho d hd, if_pos (by omega)]; rfl
  · rintro it it' o e ⟨i1, i2, i3⟩
    simp only [check.Right.at_coin_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, i2, i3⟩

end Refine.Pingo.Eng
