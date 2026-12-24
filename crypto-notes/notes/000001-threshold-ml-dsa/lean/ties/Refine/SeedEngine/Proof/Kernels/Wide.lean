import Refine.SeedEngine.Proof.Kernels.Cells
/-! # The kernel for numbers of eight bytes -/
noncomputable section
namespace Refine.SeedEngine.Proof.Kernels
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Gr
open Roots (set_same set_other sget)
variable {M : Usize}

instance : Inhabited draw.kernels.Factor := ⟨⟨default, default, default⟩⟩
/-- f holds the parts of v in all lanes. -/
def IsFactor (f : draw.kernels.Factor) (v : ℕ) : Prop := (∀ i < 4, (f.half.val[i]!).val = v) ∧
  ∀ i < 16, (f.high.val[i]!).val = v / 2 ^ 32 % 2 ^ 16 ∧ (f.low.val[i]!).val = v % 2 ^ 16

theorem factors_spec (hM : M.val ≤ 8) (w : Array (Array U64 8#usize) 8#usize) :
    draw.kernels.factors M w ⦃ r => ∀ g < 8, ∀ c < M.val, IsFactor r.val[c]!.val[g]! (weightAt w g c) ⦄ := by
  unfold draw.kernels.factors draw.kernels.factors_loop0
  refine spec_bind (Pₘ := fun _ => True) (by
    simp [draw.kernels.Factor.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default]) fun f _ => ?_
  refine index_loop _ (fun k (r : Array (Array draw.kernels.Factor 8#usize) M) => ∀ g < k, ∀ c < M.val, IsFactor r.val[c]!.val[g]! (weightAt w g c))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro g it it' x hg nx p
    have hg : g.val < 8 := group_val ▸ hg
    simp only [draw.kernels.factors_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    unfold draw.kernels.factors_loop0_loop0
    refine spec_bind (fill_loop _ (fun c (v : Array draw.kernels.Factor 8#usize) => IsFactor v.val[g.val]! (weightAt w g.val c) ∧
      ∀ k, k ≠ g.val → v.val[k]! = x.val[c]!.val[k]!) _ _ _ (by simp) le_rfl ?_ ?_) fun r ⟨q, _⟩ => (spec_ok _).2 ⟨_, rfl, fun k hk c hc => ?_⟩
    · rintro c it it' y - hc nx - e
      simp only [draw.kernels.factors_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget w g hg,
        aget w.val[g.val]! c (by show _ < 8; omega), amut y c hc, lift]
      step as ⟨i, hi⟩
      simp only [aset y.val[c.val]! g _ hg, bind_tc_ok, spec_ok]
      refine ⟨_, ?_, fun k hk => ?_, rfl⟩
      · rw [aset_at _ _ _ hg, if_pos rfl]
        refine ⟨fun j hj => by rw [repeat_at 4#usize _ hj]; rfl, fun j hj => ?_⟩
        rw [repeat_at 16#usize _ hj, repeat_at 16#usize _ hj, UScalar.cast_val_eq, UScalar.cast_val_eq, hi, Nat.shiftRight_eq_div_pow]
        exact ⟨rfl, rfl⟩
      · rw [aset_at _ _ _ hg, if_neg hk, e _ (.inr le_rfl)]
    · rintro it it' y nx
      simp only [draw.kernels.factors_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    · by_cases e : k = g.val
      · exact e ▸ (q c (by simp) hc).1
      · rw [(q c (by simp) hc).2 k e]; exact p k (by omega) c hc
  · rintro it it' x nx p
    simp only [draw.kernels.factors_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [group_val] at p⟩

theorem two48 : (2 : Zn 48) ^ 64 = 0 := two_pow_zero (two_pow_Z 48) (by norm_num)
theorem half_val (x : U64) : (UScalar.cast .U64 (UScalar.cast .U32 x)).val = x.val % 2 ^ 32 := by rw [U32.cast_U64_val_eq, UScalar.cast_val_eq]; rfl

theorem halves_spec (s x : Array U64 16#usize) (h : Array U64 4#usize) : draw.kernels.add_halves s x h ⦃ r => ∀ i < 16,
    ((r.val[i]!).val : Zn 48) = (s.val[i]!).val + ((x.val[i]!).val % 2 ^ 32 : ℕ) * ((h.val[i % 4]!).val % 2 ^ 32 : ℕ) ⦄ := by
  have := side_val
  unfold draw.kernels.add_halves draw.kernels.add_halves_loop
  refine spec_mono (fill_loop _ (fun i (v : U64) => (v.val : Zn 48) = (s.val[i]!).val + ((x.val[i]!).val % 2 ^ 32 : ℕ) * ((h.val[i % 4]!).val % 2 ^ 32 : ℕ))
    _ _ _ (by simp) (by show _ ≤ 16; omega) ?_ ?_) fun r q i hi => q.1 i (by simp) (by omega)
  · rintro i it it' y - hi nx - e
    have hi : i.val < 16 := by omega
    simp only [draw.kernels.add_halves_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget x i hi, aget y i hi, lift]
    step as ⟨j, hj⟩
    simp only [aget h j (by show _ < 4; omega), aset y i _ hi, bind_tc_ok, spec_ok]
    refine ⟨_, ?_, rfl⟩
    rw [add64 two48, mul64 two48, half_val, half_val, e _ (.inr le_rfl), hj]
  · rintro it it' y nx
    simp only [draw.kernels.add_halves_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
theorem cross_spec (s : Array U16 16#usize) (x : draw.kernels.Cell) (w : draw.kernels.Factor) : draw.kernels.add_cross s x w ⦃ r => ∀ i < 16,
    (r.val[i]!).val = ((s.val[i]!).val + ((x.low.val[i]!).val * (w.high.val[i]!).val + (x.high.val[i]!).val * (w.low.val[i]!).val)) % 2 ^ 16 ⦄ := by
  have := side_val
  unfold draw.kernels.add_cross draw.kernels.add_cross_loop
  refine spec_mono (fill_loop _ (fun i (v : U16) => v.val =
    ((s.val[i]!).val + ((x.low.val[i]!).val * (w.high.val[i]!).val + (x.high.val[i]!).val * (w.low.val[i]!).val)) % 2 ^ 16)
    _ _ _ (by simp) (by show _ ≤ 16; omega) ?_ ?_) fun r q i hi => q.1 i (by simp) (by omega)
  · rintro i it it' y - hi nx - e
    have hi : i.val < 16 := by omega
    simp only [draw.kernels.add_cross_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget x.low i hi, aget x.high i hi, aget w.low i hi,
      aget w.high i hi, aget y i hi, lift, aset y i _ hi, spec_ok]
    refine ⟨_, val_of_z (ty := .U16) ?_, rfl⟩
    have two := two_pow_Z 16
    rw [e _ (.inr le_rfl)]
    exact (wadd (ty := .U16) two ..).trans (congrArg _ ((wadd (ty := .U16) two ..).trans (congrArg₂ _ (wmul (ty := .U16) two ..) (wmul (ty := .U16) two ..))) |>.trans
      (by push_cast; rfl))
  · rintro it it' y nx
    simp only [draw.kernels.add_cross_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

theorem shift (a : ℕ) : (2 : Zn 48) ^ 32 * (a % 2 ^ 16 : ℕ) = 2 ^ 32 * a := by
  conv_rhs => rw [← Nat.mod_add_div a (2 ^ 16)]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add, ← mul_assoc, ← pow_add, two_pow_Z, zero_mul, add_zero]
/-- The parts add up to the product modulo 2^48. -/
theorem parts (x v : ℕ) : ((x % 2 ^ 32 : ℕ) : Zn 48) * (v % 2 ^ 32 : ℕ) +
    2 ^ 32 * (((x % 2 ^ 16 : ℕ) : Zn 48) * (v / 2 ^ 32 % 2 ^ 16 : ℕ) + (x / 2 ^ 32 % 2 ^ 16 : ℕ) * (v % 2 ^ 16 : ℕ)) = x * v := by
  have hx : (x : Zn 48) = (x % 2 ^ 32 : ℕ) + 2 ^ 32 * (x / 2 ^ 32 : ℕ) := by exact_mod_cast congrArg (Nat.cast (R := Zn 48)) (Nat.mod_add_div x (2 ^ 32)).symm
  have hv : (v : Zn 48) = (v % 2 ^ 32 : ℕ) + 2 ^ 32 * (v / 2 ^ 32 : ℕ) := by exact_mod_cast congrArg (Nat.cast (R := Zn 48)) (Nat.mod_add_div v (2 ^ 32)).symm
  have a := shift x
  have b := shift (v / 2 ^ 32)
  have c := shift (x / 2 ^ 32)
  have d := shift v
  have t : (2 : Zn 48) ^ 32 * 2 ^ 32 = 0 := by rw [← pow_add]; exact two48
  generalize (2 : Zn 48) ^ 32 = T at *
  generalize ((x % 2 ^ 32 : ℕ) : Zn 48) = x0 at *
  generalize ((v % 2 ^ 32 : ℕ) : Zn 48) = v0 at *
  generalize ((x / 2 ^ 32 : ℕ) : Zn 48) = x1 at *
  generalize ((v / 2 ^ 32 : ℕ) : Zn 48) = v1 at *
  generalize ((v / 2 ^ 32 % 2 ^ 16 : ℕ) : Zn 48) = v1' at *
  generalize ((v % 2 ^ 16 : ℕ) : Zn 48) = v0' at *
  rw [hx] at a ⊢
  rw [hv] at d ⊢
  linear_combination v1' * a + (x0 + T * x1) * b + v0' * c + x1 * d + x1 * v1 * t

/-- The sum of a lane modulo 2^48. -/
def tot (t : draw.kernels.Total) (l : ℕ) : Zn 48 := totalAt t l
theorem add_spec (s : draw.kernels.Total) {x : draw.kernels.Cell} {f : draw.kernels.Factor} {v : ℕ} (hx : IsCell x) (hf : IsFactor f v) :
    draw.kernels.Total.add s x f ⦃ r => ∀ l < 16, tot r l = tot s l + (x.all.val[l]!).val * v ⦄ := by
  unfold draw.kernels.Total.add
  refine spec_bind (halves_spec ..) fun a ha => spec_bind (cross_spec ..) fun b hb => (spec_ok _).2 fun l hl => ?_
  have e : quarter l < 16 := by unfold quarter; omega
  have c := hx l hl
  simp only [nats_at] at c
  simp only [tot, totalAt, nats_at, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [ha l hl, hb _ e, shift, c.1, c.2, (hf.2 _ e).1, (hf.2 _ e).2, hf.1 _ (Nat.mod_lt _ (by norm_num)), ← parts (x.all.val[l]!).val v]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; ring

/-- What the eight seeds add to lane l of block h. -/
def gain (x : Array (Array draw.kernels.Cell 8#usize) 2#usize) (v : ℕ → ℕ) (k h l : ℕ) : Zn 48 :=
  ∑ g ∈ range k, ((x.val[h]!.val[g]!.all.val[l]!).val : Zn 48) * v g

theorem pair_spec (s : Slice draw.kernels.Total) (x : Array (Array draw.kernels.Cell 8#usize) 2#usize) (w : Array draw.kernels.Factor 8#usize)
    (c : Usize) (v : ℕ → ℕ) (hc : c.val < M.val) (hs : s.val.length = 2 * M.val) (hx : ∀ h < 2, ∀ g < 8, IsCell x.val[h]!.val[g]!)
    (hw : ∀ g < 8, IsFactor w.val[g]! (v g)) : draw.kernels.add_pair M s x w c ⦃ r => r.val.length = s.val.length ∧
      ∀ h < 2, ∀ d < M.val, ∀ l < 16, tot r.val[M.val * h + d]! l = tot s.val[M.val * h + d]! l + if d = c.val then gain x v 8 h l else 0 ⦄ := by
  have big := s.property
  have := group_val
  unfold draw.kernels.add_pair draw.kernels.add_pair_loop
  simp only [sget s c (by omega), bind_tc_ok]
  step as ⟨i, hi⟩
  simp only [sget s i (by omega), bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (r : draw.kernels.Total × draw.kernels.Total) => ∀ l < 16,
    tot r.1 l = tot s.val[c.val]! l + gain x v k 0 l ∧ tot r.2 l = tot s.val[i.val]! l + gain x v k 1 l)
    (fun r => ∀ l < 16, tot r.1 l = tot s.val[c.val]! l + gain x v 8 0 l ∧ tot r.2 l = tot s.val[i.val]! l + gain x v 8 1 l)
    _ _ _ (by simp) (by simp [gain]) ?_ ?_) ?_
  · rintro k it it' ⟨a, b⟩ hk nx p
    simp only [draw.kernels.add_pair_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, core.hint.black_box]
    step as ⟨g, hg⟩
    have hg : g.val = k.val := by rw [hg, Nat.mod_eq_of_lt hk]
    have g8 : g.val < 8 := by omega
    simp only [aget x 0#usize (show 0 < 2 by norm_num), aget x 1#usize (show 1 < 2 by norm_num), aget w g g8,
      aget x.val[(0#usize : Usize).val]! g g8, aget x.val[(1#usize : Usize).val]! g g8, bind_tc_ok]
    refine spec_bind (add_spec a (hx 0 (by norm_num) _ g8) (hw _ g8)) fun a' ha => spec_bind (add_spec b (hx 1 (by norm_num) _ g8) (hw _ g8))
      fun b' hb => (spec_ok _).2 ⟨_, rfl, fun l hl => ?_⟩
    rw [ha l hl, hb l hl, (p l hl).1, (p l hl).2, hg]
    simp only [gain, sum_range_succ, add_assoc]
    exact ⟨rfl, rfl⟩
  · rintro it it' ⟨a, b⟩ nx p
    simp only [draw.kernels.add_pair_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [group_val] at p⟩
  rintro ⟨a, b⟩ p
  simp only [Std.uncurry_apply_pair]
  step as ⟨t, ht⟩
  step as ⟨j, hj⟩
  have tl : t.val.length = s.val.length := by simp [ht]
  step as ⟨r, hr⟩
  refine ⟨by simp [hr, tl], fun h hh d hd l hl => ?_⟩
  rw [hr, Slice.set_val_eq, ht, Slice.set_val_eq]
  by_cases e : d = c.val
  · subst e
    rw [if_pos rfl]
    interval_cases h
    · rw [set_other _ (by omega), mul_zero, zero_add, set_same (by omega), (p l hl).1]
    · rw [mul_one, ← hj, set_same (by simp; omega), (p l hl).2, hi, hj]
  · rw [if_neg e, add_zero, set_other _ (by interval_cases h <;> omega), set_other _ (by interval_cases h <;> omega)]

theorem pairs_spec (s : Slice draw.kernels.Total) (x : Array (Array draw.kernels.Cell 8#usize) 2#usize)
    (w : Array (Array draw.kernels.Factor 8#usize) M) (v : ℕ → ℕ → ℕ) (hs : s.val.length = 2 * M.val) (hx : ∀ h < 2, ∀ g < 8, IsCell x.val[h]!.val[g]!)
    (hw : ∀ g < 8, ∀ c < M.val, IsFactor w.val[c]!.val[g]! (v g c)) : draw.kernels.add_pairs s x w ⦃ r => r.val.length = s.val.length ∧
      ∀ h < 2, ∀ d < M.val, ∀ l < 16, tot r.val[M.val * h + d]! l = tot s.val[M.val * h + d]! l + gain x (v · d) 8 h l ⦄ := by
  unfold draw.kernels.add_pairs draw.kernels.add_pairs_loop
  refine index_loop _ (fun k (r : Slice draw.kernels.Total) => r.val.length = s.val.length ∧ ∀ h < 2, ∀ d < M.val, ∀ l < 16,
    tot r.val[M.val * h + d]! l = tot s.val[M.val * h + d]! l + if d < k then gain x (v · d) 8 h l else 0) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro c it it' y hc nx ⟨l0, p⟩
    simp only [draw.kernels.add_pairs_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget w c hc]
    refine spec_bind (pair_spec y x _ c (v · c.val) hc (l0.trans hs) hx fun g hg => hw g hg _ hc) fun r ⟨rl, q⟩ =>
      (spec_ok _).2 ⟨_, rfl, rl.trans l0, fun h hh d hd l hl => ?_⟩
    rw [q h hh d hd l hl, p h hh d hd l hl, add_assoc]
    congr 1
    rcases lt_trichotomy d c.val with e | rfl | e
    · rw [if_pos e, if_neg e.ne, if_pos (by omega), add_zero]
    · rw [if_neg (lt_irrefl _), if_pos rfl, if_pos (by omega), zero_add]
    · rw [if_neg (by omega), if_neg e.ne', if_neg (by omega), add_zero]
  · rintro it it' y nx ⟨l0, p⟩
    simp only [draw.kernels.add_pairs_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l0, fun h hh d hd l hl => by rw [p h hh d hd l hl, if_pos hd]⟩

theorem all_spec (hM : M.val ≤ 8) (s : Slice draw.kernels.Total) (x : Slice (Array (Array draw.kernels.Cell 8#usize) 2#usize))
    (w : Array (Array draw.kernels.Factor 8#usize) M) (v : ℕ → ℕ → ℕ) (n : Usize) (hs : 2 * M.val * n.val ≤ s.val.length) (hn : n.val ≤ x.val.length)
    (hx : ∀ b < n.val, ∀ h < 2, ∀ g < 8, IsCell x.val[b]!.val[h]!.val[g]!) (hw : ∀ g < 8, ∀ c < M.val, IsFactor w.val[c]!.val[g]! (v g c)) :
    draw.kernels.add_wide s x w n ⦃ r => r.val.length = s.val.length ∧ (∀ b < n.val, ∀ h < 2, ∀ d < M.val, ∀ l < 16,
      tot r.val[2 * M.val * b + (M.val * h + d)]! l = tot s.val[2 * M.val * b + (M.val * h + d)]! l + gain x.val[b]! (v · d) 8 h l) ∧
      ∀ j, 2 * M.val * n.val ≤ j → r.val[j]! = s.val[j]! ⦄ := by
  have big := s.property
  have := @usize_big
  unfold draw.kernels.add_wide draw.kernels.add_wide_loop
  refine index_loop _ (fun k (r : Slice draw.kernels.Total) => r.val.length = s.val.length ∧ (∀ b < k, ∀ h < 2, ∀ d < M.val, ∀ l < 16,
      tot r.val[2 * M.val * b + (M.val * h + d)]! l = tot s.val[2 * M.val * b + (M.val * h + d)]! l + gain x.val[b]! (v · d) 8 h l) ∧
      ∀ j, 2 * M.val * k ≤ j → r.val[j]! = s.val[j]!) _ _ _ _ (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro b it it' y hb nx ⟨l0, p, q⟩
    have top := row_le (W := 2 * M.val) hb
    rw [mul_comm n.val] at top
    simp only [draw.kernels.add_wide_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget x b (by omega)]
    step as ⟨i, hi⟩
    have e0 : i.val * b.val = 2 * M.val * b.val := by rw [hi]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have e1 : i2.val * i3.val = 2 * M.val * b.val + 2 * M.val := by rw [h3, h2, Nat.mul_succ]
    step as ⟨i4, h4⟩
    step as ⟨u, back, hu, ul, hback⟩
    replace hback (s' : Slice draw.kernels.Total) : (back s').val = y.val.setSlice! i1.val s'.val := by rw [hback]; simp
    have ul : u.val.length = 2 * M.val := by have : u.val.length = _ := ul; omega
    refine spec_bind (pairs_spec u _ w v ul (hx _ hb) hw) fun r ⟨rl, t⟩ => (spec_ok _).2 ⟨_, rfl, by rw [hback, List.length_setSlice!, l0],
      fun a ha h hh d hd l hl => ?_, fun j hj => ?_⟩
    · have lt : M.val * h + d < 2 * M.val := by interval_cases h <;> omega
      rw [hback, write_at (by omega), rl, ul, h1, e0]
      simp only [in_row lt]
      split
      · subst a
        rw [Nat.add_sub_cancel_left, t h hh d hd l hl, hu, List.getElem!_slice _ _ _ _ (by omega), h1, e0, q _ (by omega)]
      · exact p a (by omega) h hh d hd l hl
    · rw [Nat.mul_succ] at hj
      rw [hback, write_at (by omega), if_neg (by omega), q j (by omega)]
  · rintro it it' y nx p
    simp only [draw.kernels.add_wide_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p⟩

theorem wide_spec (cells : Slice (Array draw.kernels.Cell 8#usize)) (count M : Usize) (s : Slice draw.kernels.Total)
    (w : Array (Array U64 8#usize) 8#usize) (hM : M.val ≤ 8) (hc : 2 * ((count.val + 31) / 32) ≤ cells.val.length)
    (hs : M.val * (2 * ((count.val + 31) / 32)) ≤ s.val.length) (hx : ∀ b < 2 * ((count.val + 31) / 32), ∀ g < 8, IsCell cells.val[b]!.val[g]!) :
    draw.kernels.wide M s cells w count ⦃ r => r.val.length = s.val.length ∧
      (∀ b < 2 * ((count.val + 31) / 32), ∀ c < M.val, ∀ l < 16, tot r.val[M.val * b + c]! l = tot s.val[M.val * b + c]! l +
        ∑ g ∈ range 8, ((cells.val[b]!.val[g]!.all.val[l]!).val : Zn 48) * weightAt w g c) ∧
      ∀ j, M.val * (2 * ((count.val + 31) / 32)) ≤ j → r.val[j]! = s.val[j]! ⦄ := by
  obtain ⟨all, rest, e, al, ap⟩ := chunks_spec 2#usize (by simp) cells
  have al : all.val.length = cells.val.length / 2 := al
  have := side_val
  unfold draw.kernels.wide
  simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (factors_spec hM w) fun f hf => ?_
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have hn : n.val = (count.val + 31) / 32 := by rw [hn, hi, this]; rfl
  rw [← hn] at hc hs hx ⊢
  have at2 (b h : ℕ) (hb : b < n.val) (hh : h < 2) : all.val[b]!.val[h]! = cells.val[2 * b + h]! := by
    rw [ap b (by omega)]; exact piece_at _ _ hh
  have e2 : M.val * (2 * n.val) = 2 * M.val * n.val := by ring
  refine spec_mono (all_spec hM s all f (weightAt w) n (e2 ▸ hs) (by omega) (fun b hb h hh g hg => by rw [at2 b h hb hh]; exact hx _ (by omega) g hg) hf)
    fun r ⟨l0, p, q⟩ => ⟨l0, fun b hb c hc l hl => ?_, fun j hj => q j (e2 ▸ hj)⟩
  have := p (b / 2) (by omega) (b % 2) (by omega) c hc l hl
  rwa [gain, at2 _ _ (by omega) (by omega), Nat.div_add_mod, ← add_assoc, mul_comm 2 M.val, mul_assoc, ← mul_add, Nat.div_add_mod] at this

theorem lane_spec (t : draw.kernels.Total) (l : Usize) (h : l.val < 16) : draw.kernels.Total.lane t l ⦃ r => r.val = totalAt t l.val % 2 ^ 64 ⦄ := by
  unfold draw.kernels.Total.lane
  simp only [aget t.all l h, bind_tc_ok]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  simp only [aget t.high i4 (by show _ < 16; omega), lift, bind_tc_ok]
  step as ⟨i7, h7⟩
  have := (t.high.val[i4.val]!).hBounds
  rw [show core.num.U64.wrapping_add t.all.val[l.val]! i7 = UScalar.wrapping_add t.all.val[l.val]! i7 from rfl, UScalar.wrapping_add_val_eq,
    Scalar.size_eq, h7, U16.cast_U64_val_eq, totalAt, nats_at, nats_at, show quarter l.val = i4.val by unfold quarter; omega, Nat.shiftLeft_eq]
  simp only [U64.size, U64.numBits, UScalarTy.numBits] at this ⊢
  rw [Nat.add_mod_mod, mul_comm]

theorem zeros {ty : UScalarTy} (N : Usize) {x : UScalar ty} (h : x.val = 0) (c : ℕ) : (nats (Array.repeat N x).val)[c]! = 0 := by
  rw [nats_at]
  by_cases d : c < N.val
  · rw [repeat_at _ _ d, h]
  · rw [getElem!_neg (Array.repeat N x).val c (by simpa using d)]; simp

theorem wideSums_holds : WideSums := by
  refine ⟨?_, ?_, lane_spec, fun cells count => ⟨fun g x => split_spec cells count g x, fun M s w hM hc hs hx =>
    spec_mono (wide_spec cells count M s w hM hc hs hx) fun r ⟨l0, p, q⟩ => ⟨l0, fun b hb c hc l hl => ?_, q⟩⟩⟩
  · simp only [draw.kernels.Cell.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, bind_tc_ok, spec_ok]
    intro l _
    rw [zeros _ rfl, zeros _ rfl]
    exact ⟨rfl, rfl⟩
  · simp only [draw.kernels.Total.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default, bind_tc_ok, spec_ok]
    intro l
    rw [totalAt, zeros _ rfl, zeros _ rfl, mul_zero, add_zero]
  · rw [← ZMod.natCast_eq_natCast_iff]
    simp only [nats_at, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
    exact p b hb c hc l hl

end Refine.SeedEngine.Proof.Kernels
