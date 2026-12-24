import Refine.SeedEngineFirm.Proof.Vectors.Loads
import Refine.SeedEngine.Proof.Bundle.FieldS
import Refine.SeedEngine.Proof.Rings.Lanes
/-! # Weights in E and modulo q and p -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open Refine.SeedEngine.Proof.Residue
variable {m : ℕ} {c : firm.pads.Class} {a b : U32} {x y : Weights} {t : keys.Terms}

theorem classEq_eq (a b : firm.pads.Class) : firm.pads.Class.Insts.CoreCmpPartialEqClass.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [firm.pads.Class.Insts.CoreCmpPartialEqClass.eq, read_discriminant, firm.pads.Class.read_discriminant]
theorem prodOn_empty (f : ℕ → Weights) : prodOn ∅ f = 1 := by simp only [prodOn, Finset.prod_empty]; rfl
theorem prodOn_insert {U : Finset ℕ} {u : ℕ} (h : u ∉ U) (f : ℕ → Weights) : prodOn (insert u U) f = prodOn U f * f u := by
  simp only [prodOn, Finset.prod_insert h]
  show _ = Weights.mk ..
  simp only [mul_comm]
theorem weights_assoc (x y z : Weights) : x * (y * z) = x * y * z := by
  show Weights.mk .. = Weights.mk ..
  congr 1 <;> exact (mul_assoc ..).symm
theorem weights_one (x : Weights) : x * 1 = x := by
  show Weights.mk .. = Weights.mk ..
  congr 1 <;> exact mul_one _
/-- The slots of a run up to k but one. -/
def others (a k but : ℕ) : Finset ℕ := (Ico a k).filter (some · ≠ some but)
theorem others_succ {a k : ℕ} (h : a ≤ k) (but : ℕ) (f : ℕ → Weights) :
    prodOn (others a (k + 1) but) f = if k = but then prodOn (others a k but) f else prodOn (others a k but) f * f k := by
  have e : others a (k + 1) but = if k = but then others a k but else insert k (others a k but) := by
    ext u
    split <;> simp [others] <;> omega
  rw [e]
  split
  · rfl
  · exact prodOn_insert (by simp [others]) f
theorem firsts_succ {U k : ℕ} (h : k < (listed U).length) (f : ℕ → Weights) :
    prodOn ((listed U).take (k + 1)).toFinset f = prodOn ((listed U).take k).toFinset f * f (listed U)[k] := by
  rw [List.take_succ_eq_append_getElem h, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty, Finset.union_comm,
    ← Finset.insert_eq, prodOn_insert]
  rw [List.mem_toFinset, List.mem_take_iff_getElem]
  rintro ⟨i, hi, e⟩
  have := (listed_nodup U).getElem_inj_iff.1 e
  omega
theorem listed_lt {U n k : ℕ} (hU : U < 2 ^ n) (h : k < (listed U).length) : (listed U)[k] < n :=
  Finset.mem_range.1 (members_subset hU (listed_toFinset U ▸ List.mem_toFinset.2 (List.getElem_mem h)))

theorem factor_one (h : Degree m) : IsFactor m c 1#u32 1 := by
  cases c
  exacts [isE_one h, isQ_one, isS_one, isQ_one, isQ_one]
theorem factor_small (hc : c ≠ .Bits) {n : ℕ} (e : a.val = n) (hn : n < 1021) (h1 : x.q = n) (h2 : x.s = n) : IsFactor m c a x := by
  have q1 : IsQ a x.q := h1 ▸ isQ_of_val e (by unfold q; omega)
  cases c
  exacts [(hc rfl).elim, q1, show IsS a x.s from h2 ▸ isS_of_val e hn, q1, q1]
theorem field_mul (hc : c ≠ .Bits) (ha : IsFactor m c a x) (hb : IsFactor m c b y) :
    bundle.Field.mul ⟨decide (c = .Short)⟩ a b ⦃ r => IsFactor m c r (x * y) ⦄ := by
  cases c <;> simp only [bundle.Field.mul, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true]
  exacts [(hc rfl).elim, mulQ_spec _ _ ha hb, fp.mul_spec _ _ ha hb, mulQ_spec _ _ ha hb, mulQ_spec _ _ ha hb]
theorem field_sub (hc : c ≠ .Bits) (ha : IsFactor m c a x) (hb : IsFactor m c b y) :
    bundle.Field.sub ⟨decide (c = .Short)⟩ a b ⦃ r => IsFactor m c r (x - y) ⦄ := by
  cases c <;> simp only [bundle.Field.sub, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true]
  exacts [(hc rfl).elim, subQ_spec _ _ ha hb, fp.sub_spec _ _ ha hb, subQ_spec _ _ ha hb, subQ_spec _ _ ha hb]
theorem field_inverse (hc : c ≠ .Bits) (ha : IsFactor m c a x) :
    bundle.Field.inverse ⟨decide (c = .Short)⟩ a ⦃ r => IsFactor m c r x⁻¹ ⦄ := by
  have q1 : IsQ a x.q → fq.inverse a ⦃ r => IsQ r (Ring.inverse x.q) ⦄ := fun h => h.2 ▸ inverseQ_spec a h.1
  cases c <;> simp only [bundle.Field.inverse, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true]
  exacts [(hc rfl).elim, q1 ha, fp.inverse_spec _ ha, q1 ha, q1 ha]
/-- A word of the class of bits as a byte, and back. -/
theorem bits_down (hm : m ≤ 8) (ha : IsFactor m .Bits a x) : IsE m (UScalar.cast .U8 a) x.k := by
  have : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hm
  have e : (UScalar.cast .U8 a).val = a.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := ha.1; simp only [UScalarTy.numBits]; omega)
  exact ⟨e ▸ ha.1, e ▸ ha.2⟩
theorem bits_up {r : U8} (h : IsE m r x.k) : IsFactor m .Bits (UScalar.cast .U32 r) x := by
  have e : (UScalar.cast .U32 r).val = r.val := U8.cast_U32_val_eq r
  exact ⟨e ▸ h.1, e ▸ h.2⟩
theorem bits_step {e : small.Small} (he : IsSmall e m) (ha : IsFactor m .Bits a x) {u v : U8} {y z : Weights} (hu : IsE m u y.k) (hv : IsE m v z.k) :
    small.Small.mul e (UScalar.cast .U8 a) (u ^^^ v) ⦃ r => IsFactor m .Bits (UScalar.cast .U32 r) (x * (y - z)) ⦄ :=
  spec_mono (mulE_spec e _ _ he (bits_down he.1.bounds.2.1 ha) (hu.xor hv)) fun _ h => bits_up (by
    show IsE m _ (x.k * (y.k - z.k)); rwa [CharTwo.sub_eq_add])
theorem holder_byte (h : Valid t) (j : Usize) (hj : j.val < t.n.val) :
    UScalar.cast .U8 j + 1#u8 ⦃ r => IsE (degreeOf t) r (holderAt (degreeOf t) j.val).k ⦄ := by
  have := h.2.2.1
  have cj := cast_point (j := j) (by omega)
  step as ⟨z, ez⟩
  exact isE_point (points_fit h) hj (by omega)
theorem holder_word (hc : c ≠ .Bits) (h : Valid t) (j : Usize) (hj : j.val < t.n.val) :
    UScalar.cast .U32 j + 1#u32 ⦃ r => IsFactor m c r (holderAt m j.val) ⦄ := by
  have := h.2.2.1
  have cj := cast_word (j := j) (by omega)
  step as ⟨z, ez⟩
  exact factor_small hc (n := j.val + 1) (by omega) (by omega) rfl rfl

theorem zeros_spec (h : Valid t) (c : firm.pads.Class) (j a b but : Usize) (U : U32) (hj : j.val < t.n.val) (hs : a.val + b.val ≤ t.slots.val)
    (hU : U.val < 2 ^ t.n.val) : bundle.firm.zeros t c j (a, b) but U ⦃ r =>
      IsFactor (degreeOf t) c r (zerosAt t (a.val, b.val) (some but.val) U.val (holderAt (degreeOf t) j.val)) ⦄ := by
  obtain ⟨n31, -, s16, -⟩ := Words.Rings.valid_bounds h
  have big := @usize_big
  unfold bundle.firm.zeros
  refine spec_bind (small_spec t h) fun e he => ?_
  simp only [classEq_eq, bind_tc_ok]
  step as ⟨list, hl⟩
  step as ⟨z, hz⟩
  refine spec_bind (Pₘ := fun o => IsFactor (degreeOf t) c o (prodOn (others a.val (a.val + b.val) but.val)
    (holderAt (degreeOf t) j.val - slotAt t ·))) ?_ fun o0 h0 => ?_
  · unfold bundle.firm.zeros_loop0
    refine index_loop _ (fun k (o : U32) => a.val ≤ k ∧ IsFactor (degreeOf t) c o (prodOn (others a.val k but.val)
      (holderAt (degreeOf t) j.val - slotAt t ·))) _ _ _ _ (by omega) ⟨le_rfl, by simpa [others, prodOn_empty] using factor_one he.1⟩ ?_ ?_
    · rintro u it it' o hu n ⟨lo, ho⟩
      simp only [bundle.firm.zeros_loop0.body, n, bind_tc_ok, classEq_eq, lift, others_succ lo]
      show (if _ then _ else _) ⦃ _ ⦄
      by_cases ne : u = but
      · simpa [ne] using ⟨by rw [← ne]; omega, ne ▸ ho⟩
      have ne' : ¬ u.val = but.val := fun c => ne (UScalar.eq_of_val_eq c)
      simp only [bne_iff_ne, ne_eq, ne, ne', not_false_eq_true, if_true, if_false, decide_eq_true_eq]
      split <;> rename_i hc
      · subst hc
        refine spec_bind (holder_byte h j hj) fun p hp => spec_bind (slot_spec t u h (by omega)) fun v hv => ?_
        exact spec_bind (bits_step he ho hp (z := slotAt t u.val) hv) fun r hr => (spec_ok _).2 ⟨_, rfl, by omega, hr⟩
      · step as ⟨i, ei⟩
        step as ⟨i1, ei1⟩
        refine spec_bind (field_mul hc ho (factor_small hc (n := j.val + 1 + u.val) ((cast_word (j := i1) (by omega)).trans (by omega)) (by omega) ?_ ?_))
          fun r hr => (spec_ok _).2 ⟨_, rfl, by omega, hr⟩
        · show pointQ j.val - -(u.val : Fq) = _
          simp [pointQ]
        · show pointS j.val - -(u.val : Fs) = _
          simp [pointS]
    · rintro it it' o n ⟨-, ho⟩
      simp only [bundle.firm.zeros_loop0.body, n, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hz ▸ ho⟩
  have ll : list.val.length = (listed U.val).length := by rw [← hl, nats_length]
  unfold bundle.firm.zeros_loop1
  refine index_loop _ (fun k (o : U32) => IsFactor (degreeOf t) c o (prodOn (others a.val (a.val + b.val) but.val)
    (holderAt (degreeOf t) j.val - slotAt t ·) * prodOn ((listed U.val).take k).toFinset (holderAt (degreeOf t) j.val - holderAt (degreeOf t) ·)))
    _ _ _ _ (by simp) (by simpa [prodOn_empty, weights_one] using h0) ?_ ?_
  · intro i it it' o hi n ho
    have hi : i.val < (listed U.val).length := by simpa [ll] using hi
    have at' : Proof.cell list i ⦃ r => r.val = (listed U.val)[i.val] ⦄ := spec_mono (cell_spec list i (ll ▸ hi)) fun r e => by
      rw [e, ← nats_get, hl, getElem!_pos (listed U.val) _ hi]
    have lt := listed_lt hU hi
    simp only [bundle.firm.zeros_loop1.body, n, bind_tc_ok, classEq_eq, lift, firsts_succ hi, weights_assoc, decide_eq_true_eq]
    show (if _ then _ else _) ⦃ _ ⦄
    split <;> rename_i hc
    · subst hc
      refine spec_bind (holder_byte h j hj) fun p hp => spec_bind at' fun l el => spec_bind (holder_byte h l (el ▸ lt)) fun v hv => ?_
      exact spec_bind (bits_step he ho hp hv) fun r hr => (spec_ok _).2 ⟨_, rfl, el ▸ hr⟩
    · refine spec_bind (holder_word (m := degreeOf t) hc h j hj) fun p hp => spec_bind at' fun l el => spec_bind (holder_word (m := degreeOf t) hc h l (el ▸ lt)) fun v hv => ?_
      exact spec_bind (field_sub hc hp hv) fun d hd => spec_bind (field_mul hc ho hd) fun r hr => (spec_ok _).2 ⟨_, rfl, el ▸ hr⟩
  · intro it it' o n ho
    simp only [bundle.firm.zeros_loop1.body, n, bind_tc_ok]
    rw [vec_len_val, ll, List.take_length, listed_toFinset] at ho
    exact (spec_ok _).2 ⟨_, rfl, ho⟩

theorem members_zero : SeedEngine.members 0 = ∅ := by simp [SeedEngine.members]
theorem indicator_spec (h : Valid t) (c : firm.pads.Class) (j a b s : Usize) (hj : j.val < t.n.val) (hs : a.val + b.val ≤ t.slots.val)
    (hl : s.val < t.slots.val) :
    bundle.firm.indicator t c j (a, b) s ⦃ r => IsFactor (degreeOf t) c r (indicatorAt t (a.val, b.val) j.val s.val) ⦄ := by
  obtain ⟨n31, -, s16, -, m8⟩ := Words.Rings.valid_bounds h
  have big := @usize_big
  unfold bundle.firm.indicator
  refine spec_bind (small_spec t h) fun e he => ?_
  simp only [classEq_eq, bind_tc_ok]
  step as ⟨z, hz⟩
  refine spec_bind (Pₘ := fun o => IsFactor (degreeOf t) c o (zerosAt t (a.val, b.val) (some s.val) 0 (slotAt t s.val))) ?_ fun under hu => ?_
  · unfold bundle.firm.indicator_loop
    refine index_loop _ (fun k (o : U32) => a.val ≤ k ∧ IsFactor (degreeOf t) c o (prodOn (others a.val k s.val) (slotAt t s.val - slotAt t ·)))
      _ _ _ _ (by omega) ⟨le_rfl, by simpa [others, prodOn_empty] using factor_one he.1⟩ ?_ ?_
    · rintro u it it' o hu n ⟨lo, ho⟩
      simp only [bundle.firm.indicator_loop.body, n, bind_tc_ok, classEq_eq, lift, others_succ lo]
      show (if _ then _ else _) ⦃ _ ⦄
      by_cases ne : u = s
      · simpa [ne] using ⟨by rw [← ne]; omega, ne ▸ ho⟩
      have ne' : ¬ u.val = s.val := fun c => ne (UScalar.eq_of_val_eq c)
      simp only [bne_iff_ne, ne_eq, ne, ne', not_false_eq_true, if_true, if_false, decide_eq_true_eq]
      split <;> rename_i hc
      · subst hc
        refine spec_bind (slot_spec t s h hl) fun p hp => spec_bind (slot_spec t u h (by omega)) fun v hv => ?_
        exact spec_bind (bits_step he ho (y := slotAt t s.val) (z := slotAt t u.val) hp hv) fun r hr => (spec_ok _).2 ⟨_, rfl, by omega, hr⟩
      · let w (n : ℕ) : Weights := ⟨0, n, 0, 0, n, 0⟩
        refine spec_bind (field_sub (m := degreeOf t) hc (factor_small (x := w u.val) hc (cast_word (by omega)) (by omega) rfl rfl)
          (factor_small (x := w s.val) hc (cast_word (by omega)) (by omega) rfl rfl)) fun d hd => ?_
        have hd : IsFactor (degreeOf t) c d (slotAt t s.val - slotAt t u.val) := by
          have e1 : (w u.val - w s.val).q = (slotAt t s.val - slotAt t u.val).q := by
            show (u.val : Fq) - s.val = -(s.val : Fq) - -u.val; ring
          have e2 : (w u.val - w s.val).s = (slotAt t s.val - slotAt t u.val).s := by
            show (u.val : Fs) - s.val = -(s.val : Fs) - -u.val; ring
          cases c <;> simp only [IsFactor, e1, e2] at hd ⊢
          exacts [(hc rfl).elim, hd, hd, hd, hd]
        exact spec_bind (field_mul hc ho hd) fun r hr => (spec_ok _).2 ⟨_, rfl, by omega, hr⟩
    · rintro it it' o n ⟨-, ho⟩
      simp only [bundle.firm.indicator_loop.body, n, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [zerosAt, members_zero, prodOn_empty, weights_one]; exact hz ▸ ho⟩
  refine spec_bind (zeros_spec h c j a b s 0#u32 hj hs (by simp)) fun top ho => ?_
  simp only [lift, bind_tc_ok, decide_eq_true_eq]
  split <;> rename_i hc
  · subst hc
    exact spec_bind (inverseE_spec e _ he (bits_down m8 hu)) fun i hi => spec_bind (mulE_spec e _ _ he (bits_down m8 ho) hi)
      fun r hr => (spec_ok _).2 (bits_up hr)
  · exact spec_bind (field_inverse hc hu) fun i hi => field_mul hc ho hi

theorem weight_spec (h : Valid t) (c : firm.pads.Class) (U : U32) (j s : Usize) (hj : j.val < t.n.val) (hU : U.val < 2 ^ t.n.val)
    (hl : s.val < t.slots.val) (hc : classNo c < 3) :
    bundle.firm.weight t c U j s ⦃ r => IsFactor (degreeOf t) c r (weightsAt t U.val j.val s.val) ⦄ := by
  obtain ⟨n31, -, s16, -⟩ := Words.Rings.valid_bounds h
  unfold bundle.firm.weight
  cases c
  · exact spec_bind (small_spec t h) fun e he => spec_bind (slot_spec t s h hl) fun a ha =>
      spec_bind (lagrange_atE_spec t.n.val e U j a he ha (points_fit h) hU hj (by omega)) fun r hr => (spec_ok _).2 (bits_up hr)
  · exact lagrange_atQ_spec U j s (by omega) (by omega)
  · exact fp.lagrange_at_spec U j s (by omega) (by omega)
  all_goals simp [classNo] at hc

end Refine.SeedEngineFirm.Proof.Vectors
