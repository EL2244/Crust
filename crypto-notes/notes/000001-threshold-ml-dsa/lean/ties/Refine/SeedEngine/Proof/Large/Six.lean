import Refine.SeedEngine.Proof.Large.Words
/-! # Sums, multiples and products in the field of P^6 elements -/
noncomputable section
namespace Refine.SeedEngine.Large
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Proof.Residue

/-- A loop that writes each of six places from its first value. -/
theorem each_six {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) (Array U64 6#usize))) (put : Array U64 6#usize → σ)
    (Q : ℕ → U64 → Prop) (s : Array U64 6#usize)
    (hs : ∀ (i : Usize) it it' (x : Array U64 6#usize), i.val < 6 → nextOf it = ok (some i, it') → x.val[i.val]! = s.val[i.val]! →
      body (it, put x) ⦃ r => ∃ v, Q i.val v ∧ r = .cont (it', put (x.set i v)) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, put x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, 6#usize⟩, put s) ⦃ r => ∀ j < 6, Q j r.val[j]! ⦄ := by
  refine index_loop body (fun k t => ∃ x, t = put x ∧ (∀ j < k, Q j x.val[j]!) ∧ ∀ j, k ≤ j → x.val[j]! = s.val[j]!) _ _ _ _ (by simp)
    ⟨s, rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨x, rfl, h1, h2⟩
    refine spec_mono (hs i it it' x hi e (h2 _ le_rfl)) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, _, rfl, fun j hj => ?_, fun j hj => ?_⟩
    · by_cases c : j = i.val
      · rw [c, set_same _ _ _ hi]; exact hv
      · rw [set_other _ _ _ (Ne.symm c)]; exact h1 j (by omega)
    · rw [set_other _ _ _ (by omega)]; exact h2 j (by omega)
  · rintro it it' _ e ⟨x, rfl, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨_, h, h1⟩

theorem defaultSix_eq : large.Six.Insts.CoreDefaultDefault.default = ok (Array.repeat 6#usize 0#u64) := by
  simp [large.Six.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]; rfl
theorem isSix_zero : IsSix (Array.repeat 6#usize 0#u64) 0 :=
  isSix_of (fun _ => 0) (fun i _ => isP_of_val (n := 0) (by rw [Array.repeat_val]; exact replicate_zero rfl _ _) P_pos)
    (by simp [inSix_zero])
@[step] theorem defaultSix_spec : large.Six.Insts.CoreDefaultDefault.default ⦃ r => IsSix r 0 ⦄ := by
  rw [defaultSix_eq, spec_ok]; exact isSix_zero

@[step] theorem embedSix_spec (c : U64) (hc : c.val < P) : large.Six.embed c ⦃ r => IsSix r (inSix (resP c)) ⦄ := by
  unfold large.Six.embed
  refine (spec_ok _).2 (isSix_of (fun i => if i = 0 then resP c else 0) (fun i hi => ?_) (by simp [sum_range_succ, inSix_zero]))
  interval_cases i
  · exact isP_self hc
  all_goals exact isP_zero
@[step] theorem plusSix_spec (a b : large.Six) (ha : RedP a.val) (hb : RedP b.val) :
    large.Six.plus a b ⦃ r => IsSix r (elSix a + elSix b) ⦄ := by
  unfold large.Six.plus large.Six.plus_loop
  refine spec_bind (each_six _ (fun x => (a, b, x)) (fun i v => IsP v (resP a.val[i]! + resP b.val[i]!)) _ ?_ ?_) fun r h => ?_
  · intro i it it' x hi e _
    simp only [large.Six.plus_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec a i hi) fun u eu => spec_bind (at_spec b i hi) fun v ev => ?_
    subst eu ev
    refine spec_bind (addP_spec _ _ (redP_get ha _) (redP_get hb _)) fun w hw => ?_
    step as ⟨y, ey⟩
    exact ⟨w, hw, by rw [ey]⟩
  · intro it it' x e
    simp [large.Six.plus_loop.body, e]
  · refine (spec_ok _).2 (isSix_of _ h ?_)
    simp only [elSix_sum, inSix_add]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
@[step] theorem minusSix_spec (a b : large.Six) (ha : RedP a.val) (hb : RedP b.val) :
    large.Six.minus a b ⦃ r => IsSix r (elSix a - elSix b) ⦄ := by
  unfold large.Six.minus large.Six.minus_loop
  refine spec_bind (each_six _ (fun x => (a, b, x)) (fun i v => IsP v (resP a.val[i]! - resP b.val[i]!)) _ ?_ ?_) fun r h => ?_
  · intro i it it' x hi e _
    simp only [large.Six.minus_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec a i hi) fun u eu => spec_bind (at_spec b i hi) fun v ev => ?_
    subst eu ev
    refine spec_bind (subP_spec _ _ (redP_get ha _) (redP_get hb _)) fun w hw => ?_
    step as ⟨y, ey⟩
    exact ⟨w, hw, by rw [ey]⟩
  · intro it it' x e
    simp [large.Six.minus_loop.body, e]
  · refine (spec_ok _).2 (isSix_of _ h ?_)
    simp only [elSix_sum, inSix_sub]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
@[step] theorem scaleSix_spec (a : large.Six) (c : U64) (ha : RedP a.val) (hc : c.val < P) :
    large.Six.scale a c ⦃ r => IsSix r (elSix a * inSix (resP c)) ⦄ := by
  unfold large.Six.scale large.Six.scale_loop
  refine spec_bind (each_six _ (fun x => (a, x)) (fun i v => IsP v (resP a.val[i]! * resP c)) _ ?_ ?_) fun r h => ?_
  · intro i it it' x hi e _
    simp only [large.Six.scale_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec a i hi) fun u eu => ?_
    subst eu
    refine spec_bind (mulP _ _ (isP_self (redP_get ha _)) (isP_self hc)) fun w hw => ?_
    step as ⟨y, ey⟩
    exact ⟨w, hw, by rw [ey]⟩
  · intro it it' x e
    simp [large.Six.scale_loop.body, e]
  · refine (spec_ok _).2 (isSix_of _ h ?_)
    simp only [elSix_sum, inSix_mul]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring

/-- What row i, up to column m, adds to the coefficient t of a product. -/
def Six.row (a b : ℕ → ℕ) (i m t : ℕ) : ℕ := if i ≤ t ∧ t < i + m then a i * b (t - i) else 0
theorem Six.rows (a b : ℕ → ℕ) : ∑ i ∈ range 6, (((∑ k ∈ range 6, Six.row a b k 6 i) + (∑ k ∈ range 6, Six.row a b k 6 (6 + i)) * 31 : ℕ) : Six) *
    genS ^ i = (∑ i ∈ range 6, (a i : Six) * genS ^ i) * ∑ i ∈ range 6, (b i : Six) * genS ^ i := by
  have e : ∀ w : ℕ → ℕ, ∑ i ∈ range 6, ((w i + w (6 + i) * 31 : ℕ) : Six) * genS ^ i = ∑ t ∈ range (6 + 6), (w t : Six) * genS ^ t := fun w => by
    rw [sum_range_add, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [pow_add, genS_pow]; push_cast; ring
  rw [e fun t => ∑ k ∈ range 6, Six.row a b k 6 t]
  simp only [sum_range_succ, sum_range_zero, Six.row]
  norm_num
  ring
theorem add_mul_wide (s : U128) (x y : U64) (h : s.val + x.val * y.val < 2 ^ 128) :
    (core.num.U128.wrapping_add s (core.num.U128.wrapping_mul (UScalar.cast .U128 x) (UScalar.cast .U128 y))).val = s.val + x.val * y.val := by
  rw [core.num.U128.wrapping_add, UScalar.wrapping_add_val_eq, mul_words x y (by omega), size128'', Nat.mod_eq_of_lt h]
@[step] theorem timesSix_spec (a b : large.Six) (ha : RedP a.val) (hb : RedP b.val) :
    large.Six.times a b ⦃ r => IsSix r (elSix a * elSix b) ⦄ := by
  let A : ℕ → ℕ := fun i => (a.val[i]!).val
  let B : ℕ → ℕ := fun i => (b.val[i]!).val
  have row_le : ∀ i m t, Six.row A B i m t ≤ 2 ^ 98 := fun i m t => by
    unfold Six.row; split
    · exact (mul_lt_P (redP_get ha _) (redP_get hb _)).le
    · exact Nat.zero_le _
  have rows_le : ∀ k t, ∑ i ∈ range k, Six.row A B i 6 t ≤ k * 2 ^ 98 := fun k t => by
    simpa using sum_le_card_nsmul (range k) (fun i => Six.row A B i 6 t) _ fun i _ => row_le i 6 t
  unfold large.Six.times large.Six.times_loop0
  refine spec_bind (index_loop _ (fun k (z : large.Six × large.Six × Array U128 12#usize) => z.1 = a ∧ z.2.1 = b ∧
      ∀ t < 12, (z.2.2.val[t]!).val = ∑ i ∈ range k, Six.row A B i 6 t)
    (fun w : Array U128 12#usize => ∀ t < 12, (w.val[t]!).val = ∑ i ∈ range 6, Six.row A B i 6 t) _ _ _ (by simp)
    ⟨rfl, rfl, fun t _ => by rw [Array.repeat_val]; exact replicate_zero rfl _ _⟩ ?_ ?_) fun w hw => ?_
  · rintro i it it' ⟨a', b', w⟩ hi e ⟨ea, eb, hw⟩
    have hi : i.val < 6 := hi
    dsimp only at ea eb hw
    subst a' b'
    simp only [large.Six.times_loop0.body, e, bind_tc_ok]
    unfold large.Six.times_loop0_loop0
    refine spec_bind (index_loop _ (fun m (z : large.Six × large.Six × Array U128 12#usize) => z.1 = a ∧ z.2.1 = b ∧
        ∀ t < 12, (z.2.2.val[t]!).val = ∑ k ∈ range i.val, Six.row A B k 6 t + Six.row A B i.val m t)
      (fun z : large.Six × large.Six × Array U128 12#usize => z.1 = a ∧ z.2.1 = b ∧
        ∀ t < 12, (z.2.2.val[t]!).val = ∑ k ∈ range (i.val + 1), Six.row A B k 6 t) _ _ _ (by simp)
      ⟨rfl, rfl, fun t ht => by rw [hw t ht, Six.row, if_neg (by simp), add_zero]⟩ ?_ ?_) ?_
    · rintro j jt jt' ⟨a', b', v⟩ hj e' ⟨ea, eb, hv⟩
      have hj : j.val < 6 := hj
      dsimp only at ea eb hv
      subst a' b'
      simp only [large.Six.times_loop0_loop0.body, e', lift, bind_tc_ok]
      step as ⟨p, hp⟩
      refine spec_bind (at_spec v p (by show _ < 12; omega)) fun u eu => spec_bind (at_spec a i hi) fun x ex =>
        spec_bind (at_spec b j hj) fun y ey => ?_
      step as ⟨p', hp'⟩
      step as ⟨z, ez⟩
      refine ⟨_, rfl, rfl, rfl, fun t ht => ?_⟩
      dsimp only
      have u0 := hv p.val (by omega)
      rw [← eu, Six.row, if_neg (by omega), add_zero] at u0
      have := rows_le i.val p.val
      have xy : x.val * y.val < 2 ^ 98 := by rw [ex, ey]; exact mul_lt_P (redP_get ha _) (redP_get hb _)
      rw [ez]
      by_cases c : p'.val = t
      · rw [← c, set_same _ _ _ (by show _ < 12; omega), add_mul_wide _ _ _ (by omega), u0, hp', ← hp, Six.row, if_pos (by omega), ex, ey,
          show p.val - i.val = j.val by omega]
      · rw [set_other _ _ _ c, hv t ht, Six.row, Six.row]
        congr 1
        exact if_congr (by omega) rfl rfl
    · rintro jt jt' ⟨_, _, v⟩ e' ⟨rfl, rfl, hv⟩
      simp only [large.Six.times_loop0_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, fun t ht => by rw [sum_range_succ]; exact hv t ht⟩
    · rintro ⟨_, _, v⟩ ⟨rfl, rfl, hv⟩
      exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, hv⟩
  · rintro it it' ⟨_, _, w⟩ e ⟨rfl, rfl, hw⟩
    simp only [large.Six.times_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hw⟩
  rw [defaultSix_eq, bind_tc_ok]
  unfold large.Six.times_loop1
  refine spec_mono (each_six _ id (fun i v => IsP v (((∑ k ∈ range 6, Six.row A B k 6 i) + (∑ k ∈ range 6, Six.row A B k 6 (6 + i)) * 31 : ℕ) : Fp))
    _ ?_ ?_) fun r h => isSix_of _ h ?_
  · intro i it it' x hi e _
    simp only [large.Six.times_loop1.body, e, lift, bind_tc_ok, id]
    refine spec_bind (at_spec w i (by show _ < 12; omega)) fun u eu => ?_
    step as ⟨p, hp⟩
    refine spec_bind (at_spec w p (by show _ < 12; omega)) fun v ev => ?_
    have l1 := rows_le 6 i.val
    have l2 := rows_le 6 (6 + i.val)
    have e1 := hw i.val (by omega)
    have e2 := hw p.val (by omega)
    rw [← eu] at e1
    rw [← ev, hp] at e2
    have e3 : (core.num.U128.wrapping_add u (core.num.U128.wrapping_mul v (UScalar.cast .U128 large.TWIST))).val = u.val + v.val * 31 := by
      rw [core.num.U128.wrapping_add, UScalar.wrapping_add_val_eq, core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, size128'',
        U64.cast_U128_val_eq, show large.TWIST.val = 31 by simp [large.TWIST]]
      omega
    refine spec_bind (reduceP _ (by rw [e3]; omega)) fun y hy => ?_
    step as ⟨z, ez⟩
    exact ⟨y, by rwa [e3, e1, e2] at hy, by rw [ez]⟩
  · intro it it' x e
    simp [large.Six.times_loop1.body, e]
  · simp only [elSix_sum, inSix_nat, inSix_resP]
    exact Six.rows A B

theorem plusSix {x y} (a b : large.Six) (ha : IsSix a x) (hb : IsSix b y) : large.Six.plus a b ⦃ r => IsSix r (x + y) ⦄ :=
  ha.2 ▸ hb.2 ▸ plusSix_spec a b ha.1 hb.1
theorem minusSix {x y} (a b : large.Six) (ha : IsSix a x) (hb : IsSix b y) : large.Six.minus a b ⦃ r => IsSix r (x - y) ⦄ :=
  ha.2 ▸ hb.2 ▸ minusSix_spec a b ha.1 hb.1
theorem timesSix {x y} (a b : large.Six) (ha : IsSix a x) (hb : IsSix b y) : large.Six.times a b ⦃ r => IsSix r (x * y) ⦄ :=
  ha.2 ▸ hb.2 ▸ timesSix_spec a b ha.1 hb.1
theorem scaleSix {x y} (a : large.Six) (c : U64) (ha : IsSix a x) (hc : IsP c y) : large.Six.scale a c ⦃ r => IsSix r (x * inSix y) ⦄ :=
  ha.2 ▸ hc.2 ▸ scaleSix_spec a c ha.1 hc.1

end Refine.SeedEngine.Large
