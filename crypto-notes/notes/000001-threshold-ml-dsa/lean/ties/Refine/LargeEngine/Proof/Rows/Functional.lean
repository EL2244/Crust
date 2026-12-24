import Refine.LargeEngine.Proof.Rows.Kit
/-! # Ways to read slots -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

theorem sliced_spec (op : Op) : check.rows.sliced op ⦃ r => (r = true ↔ Sliced op) ⦄ := by
  cases op <;> simp [check.rows.sliced, Sliced]
theorem tested_spec (P : Plan) (ρ : Ring) (blind : Wire) (i : Usize) (h : i.val < P.nodes.val.length) :
    check.rows.tested P ρ blind i ⦃ r => (r = true ↔ Tested P ρ blind i.val) ⦄ := by
  unfold check.rows.tested Tested
  step with node_spec P i h as ⟨n, hn⟩
  step as ⟨b, hb⟩
  subst hn
  split
  · step with node_spec P i h as ⟨n, hn⟩
    subst hn
    step with sliced_spec as ⟨c, hc⟩
    split
    · simp only [spec_ok, bne_iff_ne, ne_eq, ← hb, ← hc, *, true_and]
      exact not_congr ⟨fun e => by rw [e], UScalar.eq_of_val_eq⟩
    · simp [← hc, *]
  · simp [← hb, *]

/-- The items that leave the rest c, block by block. -/
theorem sum_rests {M : Type} [CommRing M] {w c : ℕ} (hc : c < w) (g : ℕ → M) (σ : M) {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ Ico (w * a) (w * b), g i * (if i % w = c then σ else 0) = ∑ k ∈ Ico a b, g (w * k + c) * σ := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h, ← ih, ← sum_Ico_consecutive _ (Nat.mul_le_mul_left w h) (Nat.mul_le_mul_left w b.le_succ)]
    congr 1
    rw [sum_Ico_eq_sum_range, show w * b.succ - w * b = w by rw [Nat.mul_succ]; omega, sum_eq_single c]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc, if_pos rfl]
    · intro d hd ne
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hd), if_neg ne, mul_zero]
    · intro e; exact absurd (mem_range.2 hc) e

section
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {ρ : Ring} [Laws B ρ] (h : ρ ≠ .Huge)
include h
theorem trace_spec (i : Usize) (hi : i.val < 8) (hq : ρ = .Q → i.val = 0) :
    check.rows.trace B i ⦃ r => AreValues ρ r fun c => traceAt ρ (i.val + c) 1 ⦄ := by
  have W := words64 B
  unfold check.rows.trace
  step as ⟨s, back, hs, hback⟩
  step with Calls.points.traces_spec B h as ⟨a, _, ha⟩
  step as ⟨j, hj⟩
  have la : a.val.length = 15 := a.property
  step as ⟨s1, hs1, hs1'⟩
  step as ⟨s2, hs2⟩
  intro c hc
  have := coords_le ρ
  have e : (back s2).val[c]! = a.val[i.val + c]'(by omega) := by
    have l1 : s1.val.length = 8 := by have : s1.val.length = j.val - i.val := hs1'; omega
    rw [hback, hs2, Array.from_slice_val _ _ l1, bang (by omega)]
    simp [hs1, List.slice]
  rw [e]
  exact value_of_scalar h (ha _ _ fun q => by rw [q, coords_Q] at hc; have := hq q; omega)

variable (q : ρ ≠ .Q)
include q
theorem less_out_spec (row : Element) (f : ℕ → ℤ) (a : U64) (x : ℤ) (b : Usize) (hr : IsRow ρ row.val f) (ha : IsScalar ρ a x) (hb : b.val < 4) :
    check.rows.less_out B row a b ⦃ r => IsRow ρ r.val fun c => f c - x * laneOut ρ b.val c ⦄ := by
  have W := words64 B
  have w := coords_eq q
  unfold check.rows.less_out check.rows.less_out_loop
  step as ⟨r, hr'⟩
  subst hr'
  step as ⟨n, hn⟩
  refine index_loop _ (fun k (o : Element) => IsRow r o.val fun c => if c < k then f c - x * laneOut r b.val c else f c) _ _ _ _ (by simp)
    (by simpa using hr) ?_ ?_
  · rintro c it it' o hc e ho
    simp only [check.rows.less_out_loop.body, e, bind_tc_ok]
    step with Turns.array_at o c (by scalar_tac) as ⟨u, hu⟩
    step with Calls.points.lane_out_spec B h b hb as ⟨p, hp⟩
    step with Turns.array_at p c (by scalar_tac) as ⟨v, hv⟩
    step with Calls.Base.mul_spec B a v x _ h ha (hv ▸ row_eight.1 hp c.val (by omega)) as ⟨m, hm⟩
    step with Calls.Base.neg_spec B m _ h hm as ⟨m', hm'⟩
    step with Calls.Base.add_spec B u m' _ _ h (hu ▸ row_eight.1 ho c.val (by omega)) hm' as ⟨z, hz⟩
    step with Turns.array_put o c z (by scalar_tac) as ⟨o', ho'⟩
    refine ⟨_, rfl, row_eight.2 fun d hd => ?_⟩
    have lo : o.val.length = 8 := o.property
    rw [ho', bang_set _ _ _ _ (by omega)]
    split
    · subst d
      simpa [sub_eq_add_neg] using hz
    · simpa only [show d < c.val + 1 ↔ d < c.val by omega] using row_eight.1 ho d hd
  · rintro it it' o e ho
    simp only [check.rows.less_out_loop.body, e, bind_tc_ok]
    have lo : o.val.length = 8 := o.property
    exact ⟨_, rfl, row_congr ho fun c hc => by rw [if_pos (by omega)]⟩
theorem off_lanes_spec (k : Usize) (hk : k.val < 8) : check.rows.off_lanes B k ⦃ r => IsRow ρ r.val fun c =>
    (if k.val = c then 1 else 0) - ∑ b ∈ range (lanes ρ), coord ρ (laneIn ρ b) k.val * laneOut ρ b c ⦄ := by
  have W := words64 B
  have w := coords_eq q
  have l : lanes ρ = 4 := by cases ρ <;> first | rfl | exact absurd rfl q
  unfold check.rows.off_lanes check.rows.off_lanes_loop
  step with Usize.ShiftLeft_spec 1#usize k (by cases System.Platform.numBits_eq <;> omega) as ⟨i, hi, _⟩
  have p : 2 ^ k.val < 2 ^ 8 := Nat.pow_lt_pow_right (by omega) hk
  have ei : i.val = 2 ^ k.val := by
    rw [hi, Nat.mod_eq_of_lt] <;> simp only [Nat.shiftLeft_eq] <;> scalar_tac
  step with Calls.points.digits_spec i (by omega) as ⟨row, hrow⟩
  step as ⟨r, hr'⟩
  subst hr'
  step as ⟨n, hn⟩
  refine index_loop _ (fun m (o : Element) => IsRow r o.val fun c =>
    (if k.val = c then 1 else 0) - ∑ b ∈ range m, coord r (laneIn r b) k.val * laneOut r b c) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine row_congr (hrow r q) fun c hc => ?_
    have lo : row.val.length = 8 := row.property
    rw [← elem_digits q (by omega), coord_elem_mod _ (by omega), ei, Nat.testBit_two_pow]
    by_cases e : k.val = c <;> simp [e]
  · rintro b it it' o hb e ho
    simp only [check.rows.off_lanes_loop.body, e, bind_tc_ok]
    step with Calls.points.lane_in_spec B h b (by omega) as ⟨p, hp⟩
    step with Turns.array_at p k (by scalar_tac) as ⟨v, hv⟩
    step with less_out_spec B h q o _ v _ b ho (hv ▸ elem_at hp hk) (by omega) as ⟨o', ho'⟩
    exact ⟨_, rfl, by simpa only [sum_range_succ, sub_add_eq_sub_sub] using ho'⟩
  · rintro it it' o e ho
    simp only [check.rows.off_lanes_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [hn] at ho⟩
end

variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K

theorem outer_spec (a : L) (x : Chk ρ) (p : Element) (v : ℕ → ℤ) (h : I.one a x) (hp : AreValues ρ p v) :
    check.rows.outer C a p ⦃ r => I.ten r fun c => x * v c ⦄ := by
  unfold check.rows.outer
  step as ⟨o, ho⟩
  exact spec_mono (Check.add_outer_spec C o a p _ x v ho h hp) fun r hr => by simpa using hr
theorem first_lane_spec (a : L) (x : Chk ρ) (h : I.one a x) :
    check.rows.first_lane C a ⦃ r => I.ten r fun c => if c = 0 then x else 0 ⦄ := by
  unfold check.rows.first_lane
  step as ⟨o, ho⟩
  exact spec_mono (Check.set_lane_spec C o _ 0#usize a x ho h (coords_pos ρ)) fun r hr =>
    Check.ten_congr C hr fun c _ => by simp [Function.update_apply]

section
variable (values : Slice L) {n : ℕ} {f : ℕ → Chk ρ} (hv : Are I.one values.val n f) (hn : n < 2 ^ 32)
include hv hn
theorem coordinates_spec (s first : Usize) (hs : coords ρ * s.val + coords ρ ≤ n) (hf : first.val ≤ 1) :
    check.rows.coordinates C values s first ⦃ r => I.ten r fun c => if first.val ≤ c then f (coords ρ * s.val + c) else 0 ⦄ := by
  have W := words64 C.baseHeldInst.BaseInst
  have := coords_pos ρ
  unfold check.rows.coordinates check.rows.coordinates_loop
  step as ⟨r, hr⟩
  subst hr
  step as ⟨w, hw⟩
  step as ⟨o, ho⟩
  refine index_loop _ (fun k t => first.val ≤ k ∧ I.ten t fun c => if first.val ≤ c ∧ c < k then f (coords r * s.val + c) else 0) _ _ _ _
    (by omega) ⟨le_rfl, Check.ten_congr C ho fun c _ => by rw [if_neg (by omega)]; rfl⟩ ?_ ?_
  · rintro c it it' o hc e ⟨hk, h⟩
    simp only [check.rows.coordinates_loop.body, e, bind_tc_ok]
    step with mul64 w s (by rw [hw]; omega) as ⟨i, hi⟩
    rw [hw] at hi
    step with add64 i c (by omega) as ⟨j, hj⟩
    step with hv.index (i := j) (by omega) as ⟨t, ht⟩
    step with Check.set_lane_spec C o _ c t _ h ht (by omega) as ⟨o', ho'⟩
    refine ⟨_, rfl, by omega, Check.ten_congr C ho' fun d _ => ?_⟩
    rw [Function.update_apply]
    split
    · subst d; rw [if_pos (by omega), hj, hi]
    · exact if_congr (by omega) rfl rfl
  · rintro it it' o e ⟨_, h⟩
    simp only [check.rows.coordinates_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, Check.ten_congr C h fun c hc => if_congr (by omega) rfl rfl⟩
theorem all_values_spec (s : Usize) (hs : lanes ρ * s.val + lanes ρ ≤ n) :
    check.rows.all_values C values s ⦃ r => I.ten r fun c => ∑ b ∈ range (lanes ρ), f (lanes ρ * s.val + b) * laneOut ρ b c ⦄ := by
  have W := words64 C.baseHeldInst.BaseInst
  have : lanes ρ ≤ 4 := by cases ρ <;> simp [lanes]
  unfold check.rows.all_values check.rows.all_values_loop
  step as ⟨r, hr⟩
  subst hr
  step as ⟨w, hw⟩
  step as ⟨o, ho⟩
  refine index_loop _ (fun k t => I.ten t fun c => ∑ b ∈ range k, f (lanes r * s.val + b) * laneOut r b c) _ _ _ _ (by simp) ho ?_ ?_
  · rintro c it it' o hc e h
    simp only [check.rows.all_values_loop.body, e, bind_tc_ok]
    step with mul64 w s (by rw [hw]; omega) as ⟨i, hi⟩
    rw [hw] at hi
    step with add64 i c (by omega) as ⟨j, hj⟩
    step with hv.index (i := j) (by omega) as ⟨t, ht⟩
    step with Calls.points.lane_out_spec C.baseHeldInst.BaseInst K.computes c (by omega) as ⟨p, hp⟩
    step with Check.add_outer_spec C o t p _ _ _ h ht (values_of_row K.computes hp) as ⟨o', ho'⟩
    exact ⟨_, rfl, by simpa only [sum_range_succ, hj, hi] using ho'⟩
  · rintro it it' o e h
    simp only [check.rows.all_values_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [hw] at h⟩
omit hn in
theorem level_loop_spec (a b w : Usize) (o : T) (sign : U64) (σ : ℤ) (hw : w.val = coords ρ) (ho : I.ten o 0) (hs : IsValue ρ sign σ)
    (hab : a.val ≤ b.val) (hb : b.val ≤ n) : check.rows.level_loop C ⟨a, b⟩ values w o sign ⦃ r =>
      I.ten r fun c => ∑ i ∈ Ico a.val b.val, f i * (if i % coords ρ = c then (σ : Chk ρ) else 0) ⦄ := by
  have := coords_pos ρ
  have := coords_le ρ
  unfold check.rows.level_loop
  refine index_loop _ (fun k t => a.val ≤ k ∧ I.ten t fun c => ∑ i ∈ Ico a.val k, f i * (if i % coords ρ = c then (σ : Chk ρ) else 0)) _ _ _ _
    hab ⟨le_rfl, Check.ten_congr C ho fun _ _ => by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨hk, h⟩
    simp only [check.rows.level_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    rw [hw] at hj
    have : j.val < coords ρ := hj ▸ Nat.mod_lt _ (by omega)
    step with Turns.array_put (Array.repeat 8#usize 0#u64) j sign (by scalar_tac) as ⟨p, hp⟩
    step with hv.index (i := i) (by omega) as ⟨t, ht⟩
    have pv : AreValues ρ p fun c => if j.val = c then σ else 0 := fun c hc => by
      rw [hp, bang_set _ _ _ _ (by simp; omega)]
      beta_reduce
      split
      · exact hs
      · rw [Array.repeat_val, bang (by simp; omega), List.getElem_replicate]
        exact value_zero ρ
    step with Check.add_outer_spec C o t p _ _ _ h ht pv as ⟨o', ho'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    simpa only [sum_Ico_succ_top hk, hj, Int.cast_ite, Int.cast_zero] using ho'
  · rintro it it' o e ⟨_, h⟩
    simp only [check.rows.level_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem level_spec (slots s : Usize) (hl : n = slots.val * coords ρ) (hs : s.val < slots.val) : check.rows.level C values slots s ⦃ r =>
    I.ten r fun c => if s.val = 0 then -∑ k ∈ Ico 1 slots.val, f (coords ρ * k + c) else f (coords ρ * s.val + c) ⦄ := by
  have W := words64 C.baseHeldInst.BaseInst
  have := coords_pos ρ
  have m : coords ρ * (s.val + 1) ≤ coords ρ * slots.val := Nat.mul_le_mul_left _ hs
  have m' : s.val + 1 ≤ coords ρ * (s.val + 1) := Nat.le_mul_of_pos_left _ this
  rw [mul_comm] at hl
  unfold check.rows.level
  step as ⟨r, hr⟩
  subst hr
  step as ⟨w, hw⟩
  step as ⟨o, ho⟩
  rw [Nat.mul_succ] at m m'
  split
  · subst s
    step with mul64 w slots (by rw [hw]; omega) as ⟨i, hi⟩
    rw [hw] at hi
    step with Calls.Base.minus_spec C.baseHeldInst.BaseInst as ⟨u, hu⟩
    refine spec_mono (level_loop_spec C values hv w i w o u _ hw ho (value_of_scalar K.computes hu) (by simp at m; omega) (by omega))
      fun t ht => Check.ten_congr C ht fun c hc => ?_
    have := sum_rests hc f ((-1 : ℤ) : Chk r) (a := 1) (b := slots.val) hs
    rw [mul_one] at this
    simp only [hw, hi, this]
    simp
  · step with mul64 w s (by rw [hw]; omega) as ⟨i, hi⟩
    step with add64 s 1#usize (by simp; omega) as ⟨j, hj⟩
    step with mul64 w j (by rw [hw, hj, Nat.mul_succ]; omega) as ⟨k, hk⟩
    rw [hw] at hi
    rw [hw, hj] at hk
    refine spec_mono (level_loop_spec C values hv i k w o 1#u64 _ hw ho (value_of_scalar K.computes (scalar_one r))
      (by rw [hk, Nat.mul_succ]; omega) (by rw [hk, Nat.mul_succ]; omega)) fun t ht => Check.ten_congr C ht fun c hc => ?_
    rw [hi, hk, sum_rests hc f _ (Nat.le_succ _), if_neg (by scalar_tac)]
    simp
theorem lane_rows_spec (q : ρ ≠ .Q) (s : Usize) (hs : coords ρ * s.val + coords ρ ≤ n) : check.rows.lane_rows C values s ⦃ r =>
    I.ten r fun c => ∑ k ∈ range (coords ρ), f (coords ρ * s.val + k) *
      ((if k = c then 1 else 0) - ∑ b ∈ range (lanes ρ), coord ρ (laneIn ρ b) k * laneOut ρ b c : ℤ) ⦄ := by
  have W := words64 C.baseHeldInst.BaseInst
  have := coords_le ρ
  unfold check.rows.lane_rows check.rows.lane_rows_loop
  step as ⟨r, hr⟩
  subst hr
  step as ⟨w, hw⟩
  step as ⟨o, ho⟩
  refine index_loop _ (fun m t => I.ten t fun c => ∑ k ∈ range m, f (coords r * s.val + k) *
    ((if k = c then 1 else 0) - ∑ b ∈ range (lanes r), coord r (laneIn r b) k * laneOut r b c : ℤ)) _ _ _ _ (by simp) ho ?_ ?_
  · rintro c it it' o hc e h
    simp only [check.rows.lane_rows_loop.body, e, bind_tc_ok]
    step with mul64 w s (by rw [hw]; omega) as ⟨i, hi⟩
    rw [hw] at hi
    step with add64 i c (by omega) as ⟨j, hj⟩
    step with hv.index (i := j) (by omega) as ⟨t, ht⟩
    step with off_lanes_spec C.baseHeldInst.BaseInst K.computes q c (by omega) as ⟨p, hp⟩
    step with Check.add_outer_spec C o t p _ _ _ h ht (values_of_row K.computes hp) as ⟨o', ho'⟩
    exact ⟨_, rfl, by simpa only [sum_range_succ, hj, hi] using ho'⟩
  · rintro it it' o e h
    simp only [check.rows.lane_rows_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [hw] at h⟩
theorem equal_spec (slots : Usize) (hl : n = slots.val * coords ρ) (hs : 0 < slots.val) : check.rows.equal C values slots ⦃ r =>
    I.ten r fun c => if c = 0 then -∑ k ∈ Ico 1 slots.val, f (coords ρ * k) else f c ⦄ := by
  have W := words64 C.baseHeldInst.BaseInst
  have := coords_pos ρ
  have m : 1 * coords ρ ≤ slots.val * coords ρ := Nat.mul_le_mul_right _ hs
  unfold check.rows.equal check.rows.equal_loop
  step as ⟨r, hr⟩
  subst hr
  step as ⟨w, hw⟩
  step with coordinates_spec C values hv hn 0#usize 1#usize (by simp; omega) (by simp) as ⟨o, ho⟩
  refine index_loop _ (fun m t => 1 ≤ m ∧ I.ten t fun c => if c = 0 then -∑ k ∈ Ico 1 m, f (coords r * k) else f c) _ _ _ _ hs
    ⟨le_rfl, Check.ten_congr C ho fun c _ => by cases c <;> simp⟩ ?_ ?_
  · rintro c it it' o hc e ⟨hk, h⟩
    have : coords r * c.val < coords r * slots.val := Nat.mul_lt_mul_of_pos_left hc this
    rw [mul_comm _ slots.val] at this
    simp only [check.rows.equal_loop.body, e, bind_tc_ok]
    step with mul64 w c (by rw [hw]; omega) as ⟨i, hi⟩
    rw [hw] at hi
    step with hv.index (i := i) (by omega) as ⟨t, ht⟩
    step with Calls.Base.minus_spec C.baseHeldInst.BaseInst as ⟨u, hu⟩
    step with Calls.points.constant_spec u _ hu as ⟨p, hp⟩
    step with Check.add_outer_spec C o t p _ _ (fun c => if c = 0 then -1 else 0) h ht
      (values_congr (values_of_elem K.computes hp) fun d _ => by rw [coord_int]; split <;> simp) as ⟨o', ho'⟩
    refine ⟨_, rfl, by omega, Check.ten_congr C ho' fun d _ => ?_⟩
    rw [sum_Ico_succ_top hk, hi]
    split <;> simp [add_comm]
  · rintro it it' o e ⟨_, h⟩
    simp only [check.rows.equal_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
omit hv hn in
theorem none_spec {g : Ten ρ} (e : ∀ c, g c = 0) : C.NONE ⦃ r => I.ten r g ⦄ :=
  spec_mono (Check.NONE_spec C) fun _ h => Check.ten_congr C h fun c _ => (e c).symm
theorem domain_spec (shape : Shape) (slots s : Usize) (hr : ReadOk ρ (.Off shape)) (hl : n = slots.val * coords ρ) (hs : s.val < slots.val) :
    check.rows.domain C shape values slots s ⦃ t => I.ten t (domainAt ρ f slots.val s.val shape) ⦄ := by
  have := coords_pos ρ
  have m : (s.val + 1) * coords ρ ≤ slots.val * coords ρ := Nat.mul_le_mul_right _ hs
  have m' : s.val + 1 ≤ (s.val + 1) * coords ρ := Nat.le_mul_of_pos_right _ this
  rw [Nat.succ_mul, mul_comm] at m m'
  have z : s = 0#usize ↔ s.val = 0 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  have up := fun first hf => coordinates_spec C values hv hn s first (by omega) hf
  cases shape <;> simp only [check.rows.domain, z]
  case Lanes => exact lane_rows_spec C values hv hn (fun q => (hr.2 q).1 rfl) s (by omega)
  case Whole => exact none_spec C fun _ => rfl
  case OneWhole => exact none_spec C fun _ => rfl
  case Plain => exact spec_mono (up 1#usize (by simp)) fun t ht => Check.ten_congr C ht fun c _ => by cases c <;> simp [domainAt]
  case Level => exact level_spec C values hv hn slots s hl hs
  case Equal =>
    split
    · exact spec_mono (equal_spec C values hv hn slots hl (by omega)) fun t ht => Check.ten_congr C ht fun c _ => by simp [domainAt, *]
    · exact spec_mono (up 0#usize (by simp)) fun t ht => Check.ten_congr C ht fun c _ => by simp [domainAt, *]
  case Low k =>
    split
    · step with hv.index (i := s) (by omega) as ⟨t, ht⟩
      have : k.val ≤ s.val := by scalar_tac
      exact spec_mono (first_lane_spec C t _ ht) fun t ht => Check.ten_congr C ht fun c _ => by simp [domainAt, this]
    · have : ¬ k.val ≤ s.val := by scalar_tac
      exact none_spec C fun _ => by simp [domainAt, this]
  case OneLanes =>
    split
    · exact spec_mono (lane_rows_spec C values hv hn (fun q => (hr.2 q).2.1 rfl) s (by omega)) fun t ht =>
        Check.ten_congr C ht fun c _ => by simp only [domainAt, if_pos ‹s.val = 0›]
    · exact none_spec C fun _ => by simp [domainAt, *]
  case OnePlain =>
    split
    · exact spec_mono (up 1#usize (by simp)) fun t ht => Check.ten_congr C ht fun c _ => by cases c <;> simp [domainAt, *]
    · exact none_spec C fun _ => by simp [domainAt, *]
  case OneTrace =>
    split
    · step with hv.index (i := 0#usize) (by simp; omega) as ⟨t, ht⟩
      step with trace_spec C.baseHeldInst.BaseInst K.computes 0#usize (by simp) (by simp) as ⟨a, ha⟩
      exact spec_mono (outer_spec C t _ a _ ht ha) fun t ht => Check.ten_congr C ht fun c _ => by simp [domainAt, traceIn, *]
    · exact none_spec C fun _ => by simp [domainAt, *]
end

theorem functional_spec (r : Read) (values : Slice L) (val : List (Chk ρ)) (slots s : Usize) (hr : ReadOk ρ r)
    (hv : List.Forall₂ I.one values.val val) (hl : val.length = slots.val * coords ρ) (hs : s.val < slots.val) (hn : slots.val ≤ 256) :
    check.rows.functional C r values slots s ⦃ t => I.ten t (functional ρ (val.getD · 0) slots.val s.val r) ⦄ := by
  have W := words64 C.baseHeldInst.BaseInst
  have hv := Are.of_forall hv 0
  have cap : slots.val * coords ρ ≤ 256 * 8 := Nat.mul_le_mul hn (coords_le ρ)
  have z : s = 0#usize ↔ s.val = 0 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  have one : C.node 1#usize ⦃ t => I.one t 1 ⦄ := spec_mono (Check.node_spec C 1#usize (by simp)) fun t ht => knot_one ρ ▸ ht
  have four : lanes ρ ≤ 4 := by cases ρ <;> simp [lanes]
  cases r with
  | Out =>
    refine all_values_spec C values hv (by omega) s ?_
    have : lanes ρ ≤ coords ρ := by cases ρ <;> simp [lanes, coords]
    rw [hl, ← Nat.mul_succ, mul_comm]
    exact Nat.mul_le_mul hs this
  | Lane b =>
    simp only [check.rows.functional, z]
    split
    · step with one as ⟨t, ht⟩
      step with Calls.points.lane_out_spec C.baseHeldInst.BaseInst K.computes b (lt_of_lt_of_le hr four) as ⟨p, hp⟩
      exact spec_mono (outer_spec C t _ p _ ht (values_of_row K.computes hp)) fun t ht => Check.ten_congr C ht fun c _ => by simp [functional, *]
    · exact none_spec C fun _ => by simp [functional, *]
  | Seat b o =>
    obtain ⟨q, hb, ho⟩ := hr
    rw [coords_eq q] at hl
    cases o <;> simp only [check.rows.functional]
    all_goals
      step with mul64 4#usize s (by simp; omega) as ⟨i, hi⟩
      step with add64 i b (by omega) as ⟨j, hj⟩
      step with hv.index (i := j) (by omega) as ⟨t, ht⟩
      rw [hj, hi] at ht
    · step with Calls.points.lane_out_spec C.baseHeldInst.BaseInst K.computes 0#usize (by simp) as ⟨p, hp⟩
      exact outer_spec C t _ p _ ht (values_of_row K.computes hp)
    · step with trace_spec C.baseHeldInst.BaseInst K.computes _ (ho _ rfl) (absurd · q) as ⟨a, ha⟩
      exact outer_spec C t _ a _ ht ha
  | First i =>
    simp only [check.rows.functional, z]
    split
    · step with one as ⟨t, ht⟩
      step with trace_spec C.baseHeldInst.BaseInst K.computes i hr.2 (absurd · hr.1) as ⟨a, ha⟩
      exact spec_mono (outer_spec C t _ a _ ht ha) fun t ht => Check.ten_congr C ht fun c _ => by simp [functional, traceIn, *]
    · exact none_spec C fun _ => by simp [functional, *]
  | Off shape => exact domain_spec C values hv (by omega) shape slots s hr hl hs
  | Unit =>
    simp only [check.rows.functional]
    step with one as ⟨t, ht⟩
    step with trace_spec C.baseHeldInst.BaseInst K.computes 0#usize (by simp) (by simp) as ⟨a, ha⟩
    exact spec_mono (outer_spec C t _ a _ ht ha) fun t ht => Check.ten_congr C ht fun c _ => by simp [functional, traceIn]

end Refine.LargeEngine.Sides
