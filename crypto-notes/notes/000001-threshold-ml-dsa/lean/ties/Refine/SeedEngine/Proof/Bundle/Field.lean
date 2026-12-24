import Refine.SeedEngine.Proof.Bundle.Weights
/-! # Sums and products of residues -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof
open Finset Residue
theorem isQ_get {l : List U32} (h : Red l) (i : ℕ) : IsQ l[i]! (res l[i]!) := isQ_self (red_get h i)
theorem res_past {l : List U32} {i : ℕ} (h : l.length ≤ i) : res l[i]! = 0 := by
  rw [getElem!_neg l i (by omega)]; rfl
theorem field_scaled_spec {y : Fq} (sum x : Slice U32) (a : U32) (ha : IsQ a y) (hs : Red sum.val) (hx : Red x.val)
    (hl : x.val.length ≤ sum.val.length) :
    bundle.Field.add_scaled ⟨false⟩ sum x a ⦃ r => r.val.length = sum.val.length ∧ Red r.val ∧
      ∀ i : ℕ, res r.val[i]! = res sum.val[i]! + y * res x.val[i]! ⦄ := by
  simp only [bundle.Field.add_scaled, Bool.false_eq_true, if_false]
  unfold bundle.Field.add_scaled_loop1
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = sum.val.length ∧ Red r.val ∧
    ∀ i : ℕ, res r.val[i]! = res sum.val[i]! + if i < k then y * res x.val[i]! else 0) _ _ _ _ (by simp) ⟨rfl, hs, by simp⟩ ?_ ?_
  · rintro i it it' s hi n ⟨l, hr, p⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [bundle.Field.add_scaled_loop1.body, n, bind_tc_ok]
    refine spec_bind (slice_at_spec s i (by omega)) ?_
    rintro _ rfl
    refine spec_bind (slice_at_spec x i hi) ?_
    rintro _ rfl
    refine spec_bind (mulQ_spec _ _ ha (isQ_get hx _)) fun u hu => spec_bind (addQ_spec _ _ (isQ_get hr _) hu) fun v hv => ?_
    step as ⟨s', hs'⟩
    have e : s'.val = s.val.set i.val v := by rw [hs']; simp
    refine ⟨_, rfl, by simp [e, l], fun z hz => ?_, fun j => ?_⟩
    · rcases List.mem_or_eq_of_mem_set (e ▸ hz) with c | rfl
      exacts [hr z c, hv.1]
    · by_cases c : j = i.val
      · subst c
        have := p i.val
        rw [if_neg (by omega), add_zero] at this
        rw [if_pos (by omega), ← this, ← hv.2, e]; congr 1; simp_lists
      · have : s'.val[j]! = s.val[j]! := by rw [e]; simp_lists
        rw [this, p j]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' s n ⟨l, hr, p⟩
    simp only [bundle.Field.add_scaled_loop1.body, n, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, hr, fun i => ?_⟩
    rw [p i]; congr 1
    split
    · rfl
    · rename_i c
      rw [res_past (by simpa using Nat.le_of_not_lt c), mul_zero]
theorem field_scaled_nil (f : bundle.Field) (sum x : Slice U32) (a : U32) (h : x.val = []) :
    bundle.Field.add_scaled f sum x a ⦃ r => r = sum ⦄ := by
  have e : (Slice.len x).val = 0 := by simp [h]
  unfold bundle.Field.add_scaled
  split
  · unfold bundle.Field.add_scaled_loop0
    refine index_loop _ (fun _ r => r = sum) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by omega) ?_
    rintro it it' s n rfl
    simp only [bundle.Field.add_scaled_loop0.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · unfold bundle.Field.add_scaled_loop1
    refine index_loop _ (fun _ r => r = sum) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => by omega) ?_
    rintro it it' s n rfl
    simp only [bundle.Field.add_scaled_loop1.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩
theorem cast_word {j : Usize} (hj : j.val < 64) : (UScalar.cast .U32 j).val = j.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
theorem zeros_spec {y : Fq} (t : keys.Terms) (x : U32) (but : Usize) (crew : U32) (h : Valid t) (hx : IsQ x y) :
    bundle.Field.zeros ⟨false⟩ t x but crew ⦃ r => IsQ r ((∏ s ∈ (Finset.range t.slots.val).erase but.val, (y - slotQ s)) *
      ∏ l ∈ Finset.range t.n.val \ members crew.val, (y - pointQ l)) ⦄ := by
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := h
  have hq : 100 < q := by norm_num
  unfold bundle.Field.zeros
  refine spec_bind (Pₘ := fun o => IsQ o (∏ s ∈ (range t.slots.val).erase but.val, (y - slotQ s))) ?_ fun o0 h0 => ?_
  · unfold bundle.Field.zeros_loop0
    refine index_loop _ (fun k (o : U32) => IsQ o (∏ s ∈ (range k).erase but.val, (y - slotQ s))) _ _ _ _ (by simp)
      (by simpa using isQ_one) ?_ ?_
    · intro u it it' o hu n ho
      simp only [bundle.Field.zeros_loop0.body, n, bind_tc_ok, bundle.Field.add, bundle.Field.mul, Bool.false_eq_true,
        if_false, lift]
      show (if _ then _ else _) ⦃ _ ⦄
      split
      · have ne : u.val ≠ but.val := by scalar_tac
        refine spec_bind (addQ_spec _ _ hx (isQ_of_val (cast_word (by omega)) (by omega))) fun a ha => ?_
        refine spec_bind (mulQ_spec _ _ ho ha) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rwa [prod_erase_succ, if_pos ne, slotQ, sub_neg_eq_add]
      · have ne : ¬ u.val ≠ but.val := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, by rwa [prod_erase_succ, if_neg ne, mul_one]⟩
    · intro it it' o n ho
      simp only [bundle.Field.zeros_loop0.body, n, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ho⟩
  · unfold bundle.Field.zeros_loop1
    refine index_loop _ (fun k (o : U32) => IsQ o ((∏ s ∈ (range t.slots.val).erase but.val, (y - slotQ s)) *
      ∏ l ∈ range k \ members crew.val, (y - pointQ l))) _ _ _ _ (by simp) (by simpa using h0) ?_ ?_
    · intro l it it' o hl n ho
      simp only [bundle.Field.zeros_loop1.body, n, bind_tc_ok, prod_outside_succ _ _ _ (show l.val < 32 by omega), bundle.Field.sub,
        bundle.Field.mul, Bool.false_eq_true, if_false]
      step as ⟨i, ei⟩
      step as ⟨b, eb⟩
      have hb := zero_bit ei (eb.trans (UScalar.val_and ..))
      split
      · have c : ¬ crew.val.testBit l.val := hb.1 (by scalar_tac)
        simp only [lift, bind_tc_ok]
        have cl := cast_word (j := l) (by omega)
        step as ⟨z, ez⟩
        have hz : IsQ z (pointQ l.val) := isQ_of_val (n := l.val + 1) (by omega) (by omega)
        refine spec_bind (subQ_spec _ _ hx hz) fun a ha => spec_bind (mulQ_spec _ _ ho ha) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rwa [if_neg c, ← mul_assoc]
      · have c : crew.val.testBit l.val := by by_contra c; have := hb.2 c; scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, by rwa [if_pos c, mul_one]⟩
    · intro it it' o n ho
      simp only [bundle.Field.zeros_loop1.body, n, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ho⟩

end Refine.SeedEngine.Batch.Proof
