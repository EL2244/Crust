import Refine.LargeEngine.Proof.Points.Single
/-! # Inverses, traces, lanes, slots and points -/
noncomputable section
namespace Refine.LargeEngine.Proof.Points
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring)
open large_engine.points (Terms)
open Gr (aget)
open Roots (set_same set_other)
variable {Self : Type} {ty : UScalarTy} {B : base.Base Self (UScalar ty)} {ρ : Ring}

variable [L : Laws B ρ]
theorem power_spec (ne : ρ ≠ .Huge) {a out : Element} {x : Pt ρ} (ha : IsElem ρ a x) (ho : IsElem ρ out 1) :
    points.inverse_loop0 B ⟨1#usize, 8#usize⟩ out a ⦃ r => IsElem ρ r (x ^ 254) ⦄ := by
  unfold points.inverse_loop0
  refine index_loop _ (fun k (s : Element × Element) => 1 ≤ k ∧ IsElem ρ s.1 (x ^ (2 ^ k - 2)) ∧ IsElem ρ s.2 (x ^ 2 ^ (k - 1))) _ _ _ _
    (by simp) ⟨le_rfl, by simpa using ho, by simpa using ha⟩ ?_ ?_
  · rintro i it it' ⟨o, s⟩ hk nx ⟨h1, p, p'⟩
    have hk : i.val < 8 := hk
    generalize i.val = k at h1 p p' hk
    simp only [points.inverse_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (mul_spec ne p' p') fun s1 e1 => spec_bind (mul_spec ne p e1) fun o1 e2 => (spec_ok _).2 ⟨_, rfl, by omega, ?_, ?_⟩
    · rw [← pow_add, ← pow_add] at e2
      interval_cases k <;> exact e2
    · rw [← pow_add] at e1
      interval_cases k <;> exact e1
  · rintro it it' ⟨o, s⟩ nx ⟨-, p, -⟩
    simp only [points.inverse_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p⟩
theorem newton_spec (ne : ρ ≠ .Huge) (nq : ρ ≠ .Q) {a out : Element} {x : Pt ρ} (ha : IsElem ρ a x) (ho : IsElem ρ out (x ^ 254))
    (b : Usize) (bit : ρ = .Bit → b.val = 0) (z : (2 : Pt ρ) ^ 2 ^ b.val = 0) :
    points.inverse_loop1 B ⟨0#usize, b⟩ a out ⦃ r => IsElem ρ r (Ring.inverse x) ⦄ := by
  have o := order_point nq x
  unfold points.inverse_loop1
  refine index_loop _ (fun k (s : Element) => ∃ y, IsElem ρ s y ∧ (IsUnit x → (2 : Pt ρ) ^ 2 ^ k ∣ x * y - 1) ∧ (¬ IsUnit x → y = 0)) _ _ _ _
    (by simp) ⟨_, ho, fun u => by simpa using o.1 u, fun u => ?_⟩ ?_ ?_
  · obtain ⟨t, rfl⟩ := o.2 u
    rw [mul_pow, pow_zero_of_le (two_pow_huge nq) (by norm_num), zero_mul]
  · rintro k it it' s hk nx ⟨y, hy, p, p'⟩
    simp only [points.inverse_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have two : IsScalar ρ 2#u64 2 := ⟨by cases ρ <;> first | trivial | exact absurd (bit rfl) (by omega),
      by rw [scalar_eq ne]; rfl⟩
    refine spec_bind (constant_spec two) fun a1 e1 => spec_bind (mul_spec ne ha hy) fun a2 e2 => spec_bind (sub_spec ne e1 e2) fun a3 e3 =>
      spec_bind (mul_spec ne hy e3) fun a4 e4 => (spec_ok _).2 ⟨_, rfl, _, e4, fun u => ?_, fun u => by rw [p' u, zero_mul]⟩
    rw [pow_succ 2 k.val, mul_comm (2 ^ k.val), Int.cast_ofNat]
    exact newton_step (p u)
  · rintro it it' s nx ⟨y, hy, p, p'⟩
    simp only [points.inverse_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    by_cases u : IsUnit x
    · have := p u
      rw [z, zero_dvd_iff, sub_eq_zero] at this
      rwa [inverse_eq this]
    · rwa [Ring.inverse_non_unit _ u, ← p' u]
theorem inverse_spec (ne : ρ ≠ .Huge) {a : Element} {x : Pt ρ} (ha : IsElem ρ a x) : points.inverse B a ⦃ r => IsElem ρ r (Ring.inverse x) ⦄ := by
  unfold points.inverse
  simp only [L.ring, ne_huge ne, bind_tc_ok, massert, if_true]
  by_cases nq : ρ = .Q
  · subst nq
    simp only [eq_same, bind_tc_ok, if_true, aget a _ (show (0#usize : Usize).val < _ by simp)]
    refine spec_bind (L.inverse ne _ _ (elem_at ha (c := 0) (by norm_num))) ?_
    rintro r ⟨y, hy, e⟩
    refine spec_mono (constant_spec hy) fun s hs => ?_
    rwa [inverse_Q (e (.inl rfl)), ← eq_coord_Q] at hs
  · simp only [eq_other nq, bind_tc_ok, Bool.false_eq_true, if_false]
    refine spec_bind (one_spec (ρ := ρ)) fun o ho => spec_bind (power_spec ne ha ho) fun o1 h1 => ?_
    by_cases bit : ρ = .Bit
    · subst bit
      simp only [eq_same, bind_tc_ok, if_true]
      exact newton_spec ne nq ha h1 _ (fun _ => rfl) (by simpa using two_bit)
    · simp only [eq_other bit, bind_tc_ok, Bool.false_eq_true, if_false]
      exact newton_spec ne nq ha h1 _ (fun e => absurd e bit) (two_pow_wide nq ne)

/-- The trace of z^k on integers. -/
def traceOf (ρ : Ring) (k : ℕ) : ℤ := ∑ c ∈ range (coords ρ), powerAt (k + c) c
omit L in
theorem traceOf_eq {N : ℕ} [Fact (N ∣ pub ρ)] {k : ℕ} (h : ρ = .Q → k = 0) : (traceAt ρ k 1 : ZMod N) = traceOf ρ k := by
  rw [traceAt, traceOf]
  push_cast
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.1 hc
  rw [mul_one, ← elem_powerAt _ fun e => by subst e; have := h rfl; rw [coords_Q] at hc; omega, coord_elem_mod _ hc]
theorem trace_row (ne : ρ ≠ .Huge) (out : Array U64 15#usize) (k w : Usize) (hk : k.val < 15) (hw : w.val = coords ρ) {a : Element}
    (ha : IsRow ρ a.val (powerAt k.val)) (ho : IsScalar ρ out.val[k.val]! 0) :
    points.traces_loop0_loop0 B ⟨0#usize, w⟩ out k a ⦃ r => IsScalar ρ r.val[k.val]! (traceOf ρ k.val) ∧ ∀ j, j ≠ k.val → r.val[j]! = out.val[j]! ⦄ := by
  have le := coords_le ρ
  unfold points.traces_loop0_loop0
  refine index_loop _ (fun c (s : Array U64 15#usize × Element) => IsScalar ρ s.1.val[k.val]! (∑ d ∈ range c, powerAt (k.val + d) d) ∧
    (∀ j, j ≠ k.val → s.1.val[j]! = out.val[j]!) ∧ IsRow ρ s.2.val (powerAt (k.val + c))) _ _ _ _ (by simp) ⟨ho, fun _ _ => rfl, ha⟩ ?_ ?_
  · rintro c it it' ⟨o, s⟩ hc nx ⟨p, p', p''⟩
    dsimp only at p p' p''
    have hc : c.val < 8 := by omega
    have ol : o.val.length = 15 := o.property
    simp only [points.traces_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget o k hk, aget s c hc]
    refine spec_bind (L.add ne _ _ _ _ p (row_eight.1 p'' _ hc)) fun u hu => ?_
    step as ⟨y, hy⟩
    refine spec_bind (double_power p'' fun e => absurd e ne) fun s1 h1 => (spec_ok _).2 ⟨_, rfl, ?_, fun j hj => ?_, h1⟩
    · rwa [hy, Array.set_val_eq, set_same (by omega), sum_range_succ]
    · rw [hy, Array.set_val_eq, set_other _ (Ne.symm hj), p' j hj]
  · rintro it it' ⟨o, s⟩ nx ⟨p, p', -⟩
    simp only [points.traces_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [traceOf, ← hw], p'⟩
theorem traces_row (ne : ρ ≠ .Huge) : points.traces B ⦃ r => IsRow ρ r.val (traceOf ρ) ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  unfold points.traces points.traces_loop0
  refine spec_bind (constant_row (scalar_one ρ)) fun a ha => ?_
  refine index_loop _ (fun k (s : Array U64 15#usize × Element) => (∀ j < k, IsScalar ρ s.1.val[j]! (traceOf ρ j)) ∧
    (∀ j, k ≤ j → j < 15 → IsScalar ρ s.1.val[j]! 0) ∧ IsRow ρ s.2.val (powerAt k)) _ _ _ _ (by simp)
    ⟨by simp, fun j _ hj => zero_at hj, ha⟩ ?_ ?_
  · rintro k it it' ⟨o, s⟩ hk nx ⟨p, p', p''⟩
    dsimp only at p p' p''
    have hk : k.val < 15 := hk
    simp only [points.traces_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, L.ring, ew]
    refine spec_bind (trace_row ne o k w hk hw p'' (p' _ le_rfl hk)) fun o1 ⟨e1, e2⟩ =>
      spec_bind (double_power p'' fun e => absurd e ne) fun s1 h1 => (spec_ok _).2 ⟨_, rfl, fun j hj => ?_, fun j h h' => ?_, h1⟩
    · by_cases c : j = k.val
      · rwa [c]
      · rw [e2 j c]; exact p j (by omega)
    · rw [e2 j (by omega)]; exact p' j (by omega) h'
  · rintro it it' ⟨o, s⟩ nx ⟨p, -, -⟩
    simp only [points.traces_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, row_iff.2 fun c hc => p c (hc.trans_eq o.property)⟩
theorem traces_spec (ne : ρ ≠ .Huge) : points.traces B ⦃ r => (∀ c ∈ r.val, Good ρ c) ∧
    ∀ k (h : k < r.val.length), (ρ = .Q → k = 0) → IsScalar ρ r.val[k] (traceAt ρ k 1) ⦄ :=
  spec_mono (traces_row ne) fun _ hr => ⟨row_good hr, fun k h e => scalar_congr (hr k h) (traceOf_eq e).symm⟩

omit L in
theorem entry_eq (T : Array Element 4#usize) (b c : ℕ) : entry T b c = ((T.val[b]!).val[c]!).val := by
  rw [entry, ← Gr.nats_at, List.getElem!_eq_getElem?_getD (l := nats _), List.getD_eq_getElem?_getD]; rfl
theorem lane_in_spec (ne : ρ ≠ .Huge) (b : Usize) (hb : b.val < 4) : points.lane_in B b ⦃ r => IsElem ρ r (laneIn ρ b.val) ⦄ := by
  unfold points.lane_in points.lane_in_loop
  refine spec_bind (one_spec (ρ := ρ)) fun a ha => ?_
  have fill (n : Usize) (hn : n.val ≤ 8) (h : ρ = .Q → n.val = 0) := fill_loop (fun x => points.lane_in_loop.body B b x.1 x.2)
    (fun c (v : U64) => IsScalar ρ v (entry points.IN b.val c)) 0#usize n a (by simp) hn (by
      rintro i it it' x - hi nx - -
      have hi' : i.val < 8 := by omega
      simp only [points.lane_in_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget points.IN b hb, aget (points.IN.val[b.val]!) i hi']
      refine spec_bind (L.of _ fun e => by have := h e; omega) fun u hu => ?_
      step as ⟨y, hy⟩
      exact ⟨u, by rwa [entry_eq, ← scalar_eq ne], by rw [hy]⟩) (by
      rintro it it' x nx
      simp only [points.lane_in_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok])
  by_cases nq : ρ = .Q
  · subst nq
    simp only [L.ring, eq_same, bind_tc_ok, if_true]
    exact spec_mono (fill 0#usize (by simp) fun _ => rfl) fun r hr => row_eight.2 fun c hc => hr.2 c (.inr (by simp)) ▸ elem_at ha hc
  · simp only [L.ring, eq_other nq, bind_tc_ok, Bool.false_eq_true, if_false]
    refine spec_mono (fill 8#usize (by simp) fun e => absurd e nq) fun r hr => ?_
    rw [laneIn_eq nq]
    exact elem_of_full nq (row_eight.2 fun c hc => hr.1 c (by simp) hc)
theorem lane_out_spec (ne : ρ ≠ .Huge) (b : Usize) (hb : b.val < 4) : points.lane_out B b ⦃ r => IsRow ρ r.val (laneOut ρ b.val) ⦄ := by
  unfold points.lane_out points.lane_out_loop
  refine spec_bind (constant_row (scalar_one ρ)) fun a ha => ?_
  have fill (n : Usize) (hn : n.val ≤ 8) (h : ρ = .Q → n.val = 0) := fill_loop (fun x => points.lane_out_loop.body B b x.1 x.2)
    (fun c (v : U64) => IsScalar ρ v (entry points.OUT b.val c)) 0#usize n a (by simp) hn (by
      rintro i it it' x - hi nx - -
      have hi' : i.val < 8 := by omega
      simp only [points.lane_out_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget points.OUT b hb, aget (points.OUT.val[b.val]!) i hi']
      refine spec_bind (L.of _ fun e => by have := h e; omega) fun u hu => ?_
      step as ⟨y, hy⟩
      exact ⟨u, by rwa [entry_eq, ← scalar_eq ne], by rw [hy]⟩) (by
      rintro it it' x nx
      simp only [points.lane_out_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok])
  by_cases nq : ρ = .Q
  · subst nq
    simp only [L.ring, eq_same, bind_tc_ok, if_true]
    exact spec_mono (fill 0#usize (by simp) fun _ => rfl) fun r hr => row_eight.2 fun c hc => hr.2 c (.inr (by simp)) ▸ row_eight.1 ha c hc
  · simp only [L.ring, eq_other nq, bind_tc_ok, Bool.false_eq_true, if_false]
    refine spec_mono (fill 8#usize (by simp) fun e => absurd e nq) fun r hr => ?_
    rw [laneOut_eq nq]
    exact row_eight.2 fun c hc => hr.1 c (by simp) hc

theorem slot_spec (t : Terms) (j : Usize) (hj : j.val < 256) : Terms.slot B t j ⦃ r => IsElem ρ r (slotAt ρ j.val) ⦄ := by
  unfold Terms.slot
  by_cases nq : ρ = .Q
  · subst nq
    simp only [L.ring, eq_same, bind_tc_ok, if_true, lift]
    have e := usize_cast_u64 j
    refine spec_bind (L.neg (by simp) _ _ (scalar_Q (by rw [e]; simp only [q]; omega))) fun u hu => spec_mono (constant_spec hu) fun r hr => ?_
    rwa [e, Int.cast_neg, Int.cast_natCast] at hr
  · simp only [L.ring, eq_other nq, bind_tc_ok, Bool.false_eq_true, if_false]
    rw [slotAt_eq nq]
    exact digits_spec nq j hj
omit L in
theorem number_spec (t : Terms) (j : Usize) : Terms.number t j ⦃ r => r.val = numberAt t j.val ⦄ := by
  unfold Terms.number
  step as ⟨i, hi⟩
  rw [aget t.numbers i (by show _ < 256; omega), bind_tc_ok, spec_ok, numberAt, ← hi]
  simp
theorem point_spec (t : Terms) (j : Usize) (hj : t.base.val + numberAt t j.val < 256) :
    Terms.point B t j ⦃ r => IsElem ρ r (pointAt t ρ j.val) ⦄ := by
  unfold Terms.point
  by_cases nq : ρ = .Q
  · subst nq
    simp only [L.ring, eq_same, bind_tc_ok, if_true, lift]
    refine spec_bind (number_spec t j) fun u hu => ?_
    have e := usize_cast_u64 u
    step as ⟨v, hv⟩
    refine spec_mono (constant_spec (scalar_Q (a := v) (by simp only [q]; omega))) fun r hr => ?_
    rwa [hv, e, hu, Int.cast_natCast] at hr
  · simp only [L.ring, eq_other nq, bind_tc_ok, Bool.false_eq_true, if_false]
    refine spec_bind (number_spec t j) fun u hu => ?_
    step as ⟨v, hv⟩
    rw [pointAt_eq nq, ← hu, ← hv]
    exact digits_spec nq v (by omega)

end Refine.LargeEngine.Proof.Points
