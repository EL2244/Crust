import Refine.NunatakCores.Proof.Profile.Matrix
/-! # The ranges of lines and places -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
variable {p : Profile}

@[step] theorem div_euclid_spec (x y : I64) (hy : 0 < y.val) : core.num.I64.div_euclid x y ⦃ r => r.val = x.val / y.val ⦄ := by
  unfold core.num.I64.div_euclid
  rw [if_neg (by omega)]
  have h1 : |x.val / y.val| ≤ |x.val| := Int.abs_ediv_le_abs _ _
  have h2 : x.val < 0 ∨ 0 ≤ x.val / y.val := by
    by_cases c : x.val < 0
    · exact .inl c
    · exact .inr (Int.ediv_nonneg (by omega) hy.le)
  have h3 : 0 ≤ x.val ∨ x.val / y.val < 0 := by
    by_cases c : 0 ≤ x.val
    · exact .inl c
    · exact .inr (Int.ediv_neg_of_neg_of_pos (by omega) hy)
  have b : IScalar.inBounds .I64 (x.val / y.val) := by
    have := x.hBounds
    simp only [IScalar.inBounds]
    rcases abs_cases x.val with a | a <;> rcases abs_cases (x.val / y.val) with b | b <;> omega
  have := IScalar.tryMkOpt_eq .I64 (x.val / y.val)
  unfold IScalar.tryMk
  cases h : IScalar.tryMkOpt .I64 (x.val / y.val) with
  | none => rw [h] at this; exact absurd b this
  | some y => rw [h] at this; exact (spec_ok _).2 this.1
theorem hcast_small {ty} (x : UScalar ty) (h : x.val < 2 ^ 32) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.I64_numBits_eq, Int.bmod_def]
  omega
theorem ceiling_spec (a w : I64) (b : ℕ) (ha : |a.val| ≤ 2 ^ 60) (hw : w.val = 2 ^ b) : profile.ceiling a w ⦃ r => r.val = ceilDiv a.val b ⦄ := by
  unfold profile.ceiling ceilDiv
  have := abs_le.1 ha
  step as ⟨x, hx⟩
  have : 0 < w.val := by rw [hw]; positivity
  step as ⟨y, hy⟩
  have : |y.val| ≤ 2 ^ 60 := by rw [hy]; exact (Int.abs_ediv_le_abs _ _).trans (by rwa [hx, abs_neg])
  have := abs_le.1 this
  step as ⟨z, hz⟩
  rw [hz, hy, hx, hw]
theorem shift_cast (i : Usize) (x : U32) (hi : i.val ≤ 23) (h : x.val = 1 <<< i.val % U32.size) : (UScalar.hcast .I64 x).val = 2 ^ i.val := by
  have : 2 ^ i.val ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) hi
  have e : x.val = 2 ^ i.val := by
    rw [h, Nat.shiftLeft_eq, Nat.one_mul]
    refine Nat.mod_eq_of_lt ?_
    simp only [U32.size, U32.numBits, UScalarTy.numBits]
    omega
  rw [hcast_small x (by omega), e]; push_cast; rfl
theorem kappas_spec (plus minus c : I64) (b : Usize) (h1 : |plus.val| ≤ 32) (h2 : |minus.val| ≤ 32) (h3 : |c.val| ≤ 8) (hb : b.val ≤ 23) :
    profile.kappas plus minus c b ⦃ x y => (x.val, y.val) = kap plus.val minus.val c.val b.val ⦄ := by
  unfold profile.kappas
  step as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨cell, hcell⟩
  step as ⟨a', ha'⟩
  step as ⟨whole, hwhole⟩
  step as ⟨Q, hQ⟩
  have e1 : cell.val = 2 ^ (23 - b.val) := by rw [hcell, shift_cast i a (by omega) ha, hi]
  have e2 : whole.val = 2 ^ b.val := by rw [hwhole, shift_cast b a' hb ha']
  have e3 : Q.val = q := by rw [hQ]; simp [mldsa.ring.Q]
  have b1 : |cell.val| ≤ 2 ^ 23 := by rw [e1, abs_of_pos (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have b2 : |whole.val| ≤ 2 ^ 23 := by rw [e2, abs_of_pos (by positivity)]; exact pow_le_pow_right₀ (by norm_num) hb
  have b3 : |Q.val| ≤ 2 ^ 23 := by rw [e3]; norm_num [q]
  have mul : ∀ {x y X Y : ℤ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have p1 := abs_le.1 h1
  have p2 := abs_le.1 h2
  have p3 := abs_le.1 h3
  have := abs_le.1 (mul h2 b1)
  step as ⟨i3, k3⟩
  step as ⟨i4, k4⟩
  have := abs_le.1 (mul (show |i4.val| ≤ 2 ^ 29 from abs_le.2 (by omega)) b2)
  step as ⟨i5, k5⟩
  have := abs_le.1 (mul h3 b3)
  step as ⟨i6, k6⟩
  step as ⟨i7, k7⟩
  refine spec_bind (ceiling_spec i7 whole b.val (abs_le.2 (by omega)) e2) fun x hx => ?_
  have := abs_le.1 (mul h1 b1)
  step as ⟨i8, k8⟩
  step as ⟨i9, k9⟩
  have := abs_le.1 (mul (show |i9.val| ≤ 2 ^ 29 from abs_le.2 (by omega)) b2)
  step as ⟨i10, k10⟩
  step as ⟨i11, k11⟩
  have := abs_le.1 (mul (show |i11.val| ≤ 9 from abs_le.2 (by omega)) b3)
  step as ⟨i12, k12⟩
  step as ⟨i13, k13⟩
  refine spec_bind (ceiling_spec i13 whole b.val (abs_le.2 (by omega)) e2) fun y hy => ?_
  simp only [spec_ok, kap, uncurry'_pair]
  rw [hx, hy, k7, k5, k4, k3, k6, k13, k10, k9, k8, k12, k11, e1, e2, e3]

theorem sums_loop (m : Rows32) (r D : Usize) (row : List ℤ) (hr : r.val < m.val.length) (e0 : ints m.val[r.val].val = row) (hD : D.val = row.length)
    (h32 : row.length ≤ 32) (hb : ∀ x ∈ row, |x| ≤ 1) :
    profile.Profile.ranges_loop0_loop0 ⟨0#usize, D⟩ m r 0#i64 0#i64 ⦃ a b => a.val = (row.map (max · 0)).sum ∧ b.val = (row.map fun x => max (-x) 0).sum ⦄ := by
  unfold profile.Profile.ranges_loop0_loop0
  have l : m.val[r.val].val.length = row.length := by rw [← e0, ints_length]
  refine index_loop _ (fun k (x : I64 × I64) => x.1.val = ((row.take k).map (max · 0)).sum ∧ x.2.val = ((row.take k).map fun x => max (-x) 0).sum ∧
    |x.1.val| ≤ k ∧ |x.2.val| ≤ k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [profile.Profile.ranges_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    subst hv
    step as ⟨x, hx⟩
    have ex : row[i.val] = x.val := by subst e0; simp [ints, hx]
    have := abs_le.1 (hb _ (ex ▸ List.getElem_mem _))
    have := abs_le.1 h3
    have := abs_le.1 h4
    refine spec_bind (max32_spec x) fun y hy => ?_
    step as ⟨y', hy'⟩
    have ey : y'.val = max x.val 0 := by rw [hy', ← hy]; scalar_tac
    step as ⟨a', ha'⟩
    step as ⟨v, hv⟩
    subst hv
    step as ⟨x2, hx2⟩
    obtain rfl : x2 = x := by rw [hx, hx2]
    step as ⟨n, hn⟩
    refine spec_bind (max32_spec n) fun z hz => ?_
    step as ⟨z', hz'⟩
    have ez : z'.val = max (-x2.val) 0 := by rw [hz', ← hn, ← hz]; scalar_tac
    step as ⟨b', hb'⟩
    refine ⟨_, rfl, ?_, ?_, abs_le.2 (by push_cast; omega), abs_le.2 (by push_cast; omega)⟩
    · rw [List.take_succ_eq_append_getElem (by omega), ex]; simp [ha', h1, ey]
    · rw [List.take_succ_eq_append_getElem (by omega), ex]; simp [hb', h2, ez]
  · rintro it it' ⟨a, b⟩ e ⟨h1, h2, -⟩
    simp only [profile.Profile.ranges_loop0_loop0.body, e, bind_tc_ok]
    rw [hD, List.take_length] at h1 h2
    exact ⟨_, rfl, h1, h2⟩

theorem ranges_spec' (h : Cores p) : Profile.ranges p ⦃ r => r.val.map ranges = (List.range (lines p)).map (onLine p) ⦄ := by
  have := @usize_big
  obtain ⟨-, b1, b2, -⟩ := h.lines_le
  obtain ⟨d2, d3, d4, -⟩ := h.digits
  have := h.f_le
  unfold Profile.ranges
  step with chain_spec' as ⟨c, hc⟩
  step with t_spec' as ⟨i, hi⟩
  step as ⟨t, ht⟩
  have et : t.val = T p := by rw [ht, ← hi]; unfold T at hi; exact hcast_small i (by omega)
  step with matrix_spec' as ⟨m, n, hm, hn⟩
  have lm : m.val.length = lines p := by simpa using congrArg List.length hm
  have ln : n.val.length = lines p := by simpa using congrArg List.length hn
  unfold Profile.ranges_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec profile.Range) => r.val.map ranges = (List.range k).map (onLine p)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro r it it' out hr e hout
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hr
    have lo : out.val.length = r.val := by simpa using congrArg List.length hout
    simp only [Profile.ranges_loop0.body, e, bind_tc_ok]
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.sums_le (r := r.val) (by omega)
    step as ⟨k, hk⟩
    have ek : k.val = (chain p).lost r.val := by
      have := congrArg (·[r.val]!) hn
      simp only [ints_get _ (show r.val < n.val.length by omega)] at this
      rw [hk, this]; simp [show r.val < lines p by omega]
    have er : ints m.val[r.val].val = (chain p).row r.val := by
      have := congrArg (·[r.val]!) hm
      simpa [hr, show r.val < lines p by omega] using this
    have lr : ((chain p).row r.val).length = (chain p).D := by simp [Adds.row]
    refine spec_bind (sums_loop m r c.summands _ hr er (by rw [lr, hc.1]) (by omega) s6) ?_
    rintro ⟨a, b⟩ ⟨ea, eb⟩
    replace ea : a.val = plusOf (chain p) r.val := ea
    replace eb : b.val = minusOf (chain p) r.val := eb
    have ba : |a.val| ≤ 32 := abs_le.2 (by omega)
    have bb : |b.val| ≤ 32 := abs_le.2 (by omega)
    refine spec_bind (kappas_spec a b k _ ba bb (ek ▸ s5) (by omega)) ?_
    rintro ⟨x1, x2⟩ ex
    refine spec_bind (kappas_spec a b k _ ba bb (ek ▸ s5) (by omega)) ?_
    rintro ⟨y1, y2⟩ ey
    replace ex : (x1.val, x2.val) = _ := ex
    replace ey : (y1.val, y2.val) = _ := ey
    rw [ea, eb, ek, ← kappas_eq] at ex ey
    have sb := (h.block_small (r := r.val) (by omega)).1
    have sm (h : Row p) := h.onLine_small (r := r.val) (by omega)
    step as ⟨f, hf⟩
    refine spec_bind (Pₘ := fun z : (I64 × I64) × I64 × I64 × I64 × I64 =>
      ranges ⟨z.1, (z.2.1, z.2.2.1), (z.2.2.2.1, z.2.2.2.2)⟩ = onLine p r.val) ?_ ?_
    · simp only [Small, onLine, ← ex, ← ey] at sb sm ⊢
      split
      · rw [if_pos (hf.1 ‹_›)] at sb ⊢
        have := abs_lt.1 sb
        step as ⟨u, hu⟩
        simp [ranges, hu]
      · have nc := mt hf.2 ‹_›
        have : p.form = .Exact := by cases e : p.form <;> simp_all
        replace h := h.resolve_right fun w => nc w.form
        replace sm := sm h
        rw [if_neg nc] at sm ⊢
        have := abs_lt.1 sm.1
        have := abs_lt.1 sm.2.1
        have := abs_lt.1 sm.2.2.1
        have := abs_lt.1 sm.2.2.2.1
        have := h.maskSum_le
        have : T p ≤ 9 := by unfold T; omega
        step as ⟨R, R', hR, hR'⟩
        clear ht
        step*
        simp [ranges, *]
    · rintro ⟨z1, z2, z3, z4, z5⟩ hz
      step as ⟨out', ho⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho, List.range_succ, List.map_append, List.map_append, hout]
      simpa using hz
  · rintro it it' out e hout
    simp only [Profile.ranges_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [lm] using hout⟩

@[step] theorem ranges_spec (h : Row p) : Profile.ranges p ⦃ r => r.val.map ranges = (List.range (lines p)).map (onLine p) ⦄ :=
  ranges_spec' (.inl h)
theorem places_spec' (W : Words64) (h : Cores p) : Profile.places p ⦃ a b =>
    a.val.map ranges = (List.range 1280).map (atNonce p) ∧ b.val.map ranges = (List.range 1536).map (atCore p) ⦄ := by
  have := @usize_big
  have := h.block_eq
  have en : profile.NONCE.val = 1280 := by simp [profile.NONCE]
  have ec : profile.CORE.val = 1536 := by simp [profile.CORE]
  have pos : ∀ n, 256 ≤ n → 0 < groups p n := fun n hn => Nat.div_pos (by have := h.lines_le; omega) h.lines_le.1
  unfold Profile.places
  step with ranges_spec' as ⟨all, hall⟩
  have la : all.val.length = lines p := by simpa using congrArg List.length hall
  have at' : ∀ i (hi : i < all.val.length), ranges all.val[i] = onLine p i := fun i hi => by
    have := congrArg (·[i]?) hall
    simpa [hi, show i < lines p by omega] using this
  step with groups_spec' as ⟨first, h1⟩
  step with block_spec' as ⟨n, hn⟩
  step with groups_spec' as ⟨second, h2⟩
  rw [en] at h1
  rw [hn] at h2
  refine spec_bind (Pₘ := fun a : alloc.vec.Vec profile.Range => a.val.map ranges = (List.range 1280).map (atNonce p)) ?_ fun a ha => ?_
  · unfold Profile.places_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec profile.Range) => r.val.map ranges = (List.range k).map (atNonce p)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro l it it' out hl e hout
      have lo : out.val.length = l.val := by simpa using congrArg List.length hout
      simp only [Profile.places_loop0.body, e, bind_tc_ok]
      have := pos 1280 (by omega)
      have := h.line_lt (n := 1280) (l := l.val) (by omega)
      step as ⟨i, hi⟩
      rw [h1] at hi
      step as ⟨x, hx⟩
      step as ⟨out', ho⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho, List.range_succ, List.map_append, List.map_append, hout, hx]
      simp [at', hi, atNonce]
    · rintro it it' out e hout
      simp only [Profile.places_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, en ▸ hout⟩
  refine spec_bind (Pₘ := fun a : alloc.vec.Vec profile.Range => a.val.map ranges = (List.range 1536).map (atCore p)) ?_ fun b hb => ?_
  · unfold Profile.places_loop1
    refine index_loop _ (fun k (r : alloc.vec.Vec profile.Range) => r.val.map ranges = (List.range k).map (atCore p)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro l it it' out hl e hout
      have lo : out.val.length = l.val := by simpa using congrArg List.length hout
      simp only [Profile.places_loop1.body, e, bind_tc_ok]
      have := pos (block p) (by omega)
      have := h.line_lt (n := block p) (l := l.val % block p) (Nat.mod_lt _ (by omega))
      step with block_spec' as ⟨n', hn'⟩
      step as ⟨j, hj⟩
      step as ⟨i, hi⟩
      rw [h2, hj, hn'] at hi
      step as ⟨x, hx⟩
      step as ⟨out', ho⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho, List.range_succ, List.map_append, List.map_append, hout, hx]
      simp [at', hi, atCore]
    · rintro it it' out e hout
      simp only [Profile.places_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, ec ▸ hout⟩
  exact ⟨ha, hb⟩
@[step] theorem places_spec (W : Words64) (h : Row p) : Profile.places p ⦃ a b =>
    a.val.map ranges = (List.range 1280).map (atNonce p) ∧ b.val.map ranges = (List.range 1536).map (atCore p) ⦄ :=
  places_spec' W (.inl h)

end Refine.NunatakCores.Proof
