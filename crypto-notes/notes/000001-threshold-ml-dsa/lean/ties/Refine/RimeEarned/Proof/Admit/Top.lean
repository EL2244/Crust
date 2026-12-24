import Refine.RimeEarned.Proof.Admit.Rows
import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Signed
/-! # Admission -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Adm
open Chol
def slope (chi b X : ℕ) : ℕ := (chi * b * X) ⌈/⌉ 2 ^ 19
def gap (a s : ℕ) (c : R) (t : ℕ) : ℤ := 2 ^ 48 + (a : ℤ) * 2 ^ 33 - s * Spec c t
variable (ρ) in
def y1 (c : R) : ℕ → ℤ := gap ρ.a1 (slope ρ.chi ρ.b1 ρ.X1) c
variable (ρ) in
def y0 (c : R) : ℕ → ℤ := gap ρ.a2 (slope ρ.chi ρ.bA ρ.X2) c
variable (ρ) in
def yW (c : R) : ℕ → ℤ := gap ρ.a2 (slope ρ.chi ρ.bW ρ.X2) c
variable (ρ) in
def gain (c : R) (t : ℕ) : ℕ := (2 ^ 24 * slope ρ.chi (ρ.bB - ρ.bA) ρ.X2 * Spec c t) ⌈/⌉ (y0 ρ c t).toNat
def roots (y : ℕ → ℤ) : ℕ × ℤ := product ((List.range 128).map (y · |>.toNat))
/-- The product of step 4, with all its exponents. -/
def total (ρ : Row) (c : R) (dg : ℕ → List ℕ) : ℕ × ℤ :=
  let P := product (List.replicate ρ.l (roots (y1 ρ c)).1 ++ List.replicate (ρ.k - 1) (roots (y0 ρ c)).1 ++ [(roots (yW ρ c)).1] ++
    (List.range (ρ.k - 1)).flatMap dg)
  (P.1, P.2 + ρ.l * (roots (y1 ρ c)).2 + (ρ.k - 1 : ℕ) * (roots (y0 ρ c)).2 + (roots (yW ρ c)).2)
theorem admits_iff (ρ : Row) (I : List ℕ) (c : R) : Admits ρ I c ↔ (∀ t < 128, 0 < y1 ρ c t ∧ 0 < y0 ρ c t ∧ 0 < yW ρ c t) ∧
    ∑ t ∈ range 128, gain ρ c t < 2 ^ 31 ∧ ∃ dg ∈ every (ρ.k - 1) fun r => factor (entry (gain ρ c) ρ.m I (r + 1)) ρ.m,
      (ρ.fm : ℚ) * 2 ^ (48 * 128 * (ρ.l + ρ.k) + 30 * ρ.nR - ρ.fe : ℤ) ≤ (total ρ c dg).1 * 2 ^ (total ρ c dg).2 := by
  delta Admits total roots gain y1 y0 yW gap slope entry kr
  exact Iff.rfl
def SlopeFits (chi b X : ℕ) : Prop := b * X < 2 ^ 64 ∧ slope chi b X < 2 ^ 40
theorem rows_admit : ∀ ρ ∈ rows, (ρ.a1 < 2 ^ 20 ∧ ρ.a2 < 2 ^ 20 ∧ 0 < ρ.fm ∧ ρ.fm < 2 ^ 62 ∧ ρ.fe < 2 ^ 20) ∧
    SlopeFits ρ.chi ρ.b1 ρ.X1 ∧ SlopeFits ρ.chi ρ.bA ρ.X2 ∧ SlopeFits ρ.chi (ρ.bB - ρ.bA) ρ.X2 ∧
    SlopeFits ρ.chi ρ.bW ρ.X2 := by
  simp only [SlopeFits, slope, Nat.ceilDiv_eq_add_pred_div]
  decide +kernel
theorem slope_spec (chi b X : U64) (h : SlopeFits chi.val b.val X.val) :
    admit.slope chi b X ⦃ r => r.val = slope chi.val b.val X.val ⦄ := by
  obtain ⟨h3, h4⟩ := h
  unfold admit.slope
  refine spec_bind (wide_u64 _) fun i2 e2 => ?_
  refine spec_bind (U64.mul_spec (by scalar_tac)) fun i3 e3 => ?_
  refine spec_bind (wide_u64 _) fun i4 e4 => ?_
  have m : chi.val * (b.val * X.val) < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' chi.hBounds h3
  refine spec_bind (U128.mul_spec (by rw [e2, e4, e3]; scalar_tac)) fun i5 e5 => ?_
  step as ⟨i6, e6⟩
  have e6 : i6.val = 2 ^ 19 := by rw [e6, Nat.one_shiftLeft, U128.size, U128.numBits]; rfl
  refine spec_bind (wide_ceil_spec _ _ (by omega)) fun be hbe => ?_
  have eb : be.val = slope chi.val b.val X.val := by rw [hbe, e5, e6, e2, e4, e3, slope, Nat.mul_assoc]
  step as ⟨i7, e7⟩
  have e7 : i7.val = 2 ^ 40 := by rw [e7, Nat.one_shiftLeft, U128.size, U128.numBits]; rfl
  have lt : be < i7 := by show be.val < i7.val; omega
  simp only [massert, lt, if_true, bind_tc_ok]
  rw [← eb]
  exact UScalar.hcast_inBounds_spec .I64 be (by have : be.val < 2 ^ 40 := by omega
                                                clear * - this; scalar_tac)
structure IsAdmit (y : admit.Admit) (ρ : Row) : Prop where
  (al1 : y.al1.val = 2 ^ 48 + (ρ.a1 : ℤ) * 2 ^ 33) (al2 : y.al2.val = 2 ^ 48 + (ρ.a2 : ℤ) * 2 ^ 33)
  (be1 : y.be1.val = slope ρ.chi ρ.b1 ρ.X1) (beW : y.be_w.val = slope ρ.chi ρ.bW ρ.X2) (beA : y.be_a.val = slope ρ.chi ρ.bA ρ.X2)
  (beD : y.be_d.val = slope ρ.chi (ρ.bB - ρ.bA) ρ.X2) (fm : y.fm.val = ρ.fm) (fe : y.fe.val = ρ.fe)
  (l1 : y.l1.val = ρ.l) (scored : y.scored.val = ρ.k - 1)
theorem new_spec (h : IsRow x ρ) : admit.Admit.new x ⦃ (IsAdmit · ρ) ⦄ := by
  obtain ⟨⟨a1, a2, -⟩, s1, s2, s3, s4⟩ := rows_admit ρ h.1
  have ends := i64_ends
  have lt := h.sizes.b.2.1
  have ea1 := h.a1
  have ea2 := h.a2
  unfold admit.Admit.new
  step as ⟨i, e⟩
  rw [shl_fit 1 48 (by norm_num)] at e
  refine spec_bind (UScalar.hcast_inBounds_spec .I64 x.a1 (by clear * - a1 ea1; scalar_tac)) fun i1 e1 => ?_
  step as ⟨i2, e2⟩
  rw [shl_fit _ 33 (by omega)] at e2
  refine spec_bind (I64.add_spec (by omega) (by omega)) fun i3 e3 => ?_
  step as ⟨i4, e4⟩
  rw [shl_fit 1 48 (by norm_num)] at e4
  refine spec_bind (UScalar.hcast_inBounds_spec .I64 x.a2 (by clear * - a2 ea2; scalar_tac)) fun i5 e5 => ?_
  step as ⟨i6, e6⟩
  rw [shl_fit _ 33 (by omega)] at e6
  refine spec_bind (I64.add_spec (by omega) (by omega)) fun i7 e7 => ?_
  refine spec_bind (slope_spec _ _ _ (by rwa [h.chi, h.b1, h.x1])) fun i8 e8 => ?_
  refine spec_bind (slope_spec _ _ _ (by rwa [h.chi, h.bw, h.x2])) fun iw ew => ?_
  refine spec_bind (slope_spec _ _ _ (by rwa [h.chi, h.ba, h.x2])) fun i9 e9 => ?_
  refine spec_bind (U64.sub_spec (by rw [h.ba, h.bb]; omega)) fun i10 e10 => ?_
  have e10 : i10.val = ρ.bB - ρ.bA := by rw [← h.ba, ← h.bb]; omega
  refine spec_bind (slope_spec _ _ _ (by rwa [h.chi, e10, h.x2])) fun i11 e11 => ?_
  refine spec_bind (I64.Insts.CoreConvertFromU32.from_spec _) fun i12 e12 => ?_
  refine spec_bind (l1_spec h) fun i13 e13 => spec_bind (scored_spec h) fun i14 e14 => ?_
  rw [spec_ok]
  exact ⟨by show i3.val = _; omega, by show i7.val = _; omega, by rw [← h.chi, ← h.b1, ← h.x1]; exact e8,
    by rw [← h.chi, ← h.bw, ← h.x2]; exact ew,
    by rw [← h.chi, ← h.ba, ← h.x2]; exact e9, by rw [← h.chi, ← e10, ← h.x2]; exact e11, h.fm, by rw [← h.fe]; exact e12,
    e13, e14⟩
theorem roots_spec (v : Array U64 128#usize) {Y : ℕ → ℤ} (hv : NatsAre 128 v.val fun t => (Y t).toNat) (pos : ∀ t < 128, 0 < (Y t).toNat)
    {u} (hu : IsProduct u (2 ^ 62, -62) 62) : admit.times_all u v.to_slice ⦃ (IsProduct · (roots Y) (2 ^ 14)) ⦄ := by
  have l : v.to_slice.length = 128 := by simp
  have e : nats v.to_slice.val = (List.range 128).map fun t => (Y t).toNat := by rw [to_slice_val]; exact hv
  refine spec_mono (times_all_spec hu _ (by omega) fun y hy => ?_) fun p hp => ?_
  · rw [e] at hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    exact pos t (List.mem_range.1 ht)
  · rw [e] at hp; exact hp.mono (by omega)
theorem repeat_spec {n : ℕ} (hn : n ≤ 7) {w W b u U b'} (hw : IsProduct w W b) (hu : IsProduct u U b') (hb : b' ≤ 2 ^ 12)
    (v : alloc.vec.Vec U64) (hv : v.val = List.replicate n w.v) :
    admit.times_all u v.deref ⦃ (IsProduct · ((List.replicate n W.1).foldl timesStep U) (b' + 448)) ⦄ := by
  have l : v.deref.length = n := by show v.deref.val.length = n; rw [deref_val, hv, List.length_replicate]
  have e : nats v.deref.val = List.replicate n W.1 := by rw [deref_val, hv]; simp [nats, hw.1]
  refine spec_mono (times_all_spec hu _ (by omega) fun y hy => ?_) fun p hp => ?_
  · rw [e] at hy
    have := hw.2.2.1
    rw [List.eq_of_mem_replicate hy]; omega
  · rw [e] at hp; exact hp.mono (by omega)
theorem exponents_spec {p q1 q0 qw P Q1 Q0 QW} (hp : IsProduct p P (2 ^ 21)) (h1 : IsProduct q1 Q1 (2 ^ 14)) (h0 : IsProduct q0 Q0 (2 ^ 14))
    (hw : IsProduct qw QW (2 ^ 14)) (a b : Usize) (ha : a.val ≤ 7) (hb : b.val ≤ 7) : (do
      let i1 ← UScalar.hcast .I64 a * q1.x
      let i2 ← p.x + i1
      let i4 ← UScalar.hcast .I64 b * q0.x
      let i5 ← i2 + i4
      let i6 ← i5 + qw.x
      ok (some { p with x := i6 }) : Result (Option admit.Product))
    ⦃ r => ∃ w, r = some w ∧ IsProduct w (P.1, P.2 + a.val * Q1.2 + b.val * Q0.2 + QW.2) (2 ^ 22) ⦄ := by
  have cast (a : Usize) (ha : a.val ≤ 7) : (UScalar.hcast .I64 a).val = a.val := by
    have := UScalar.hcast_inBounds_spec .I64 a (by scalar_tac)
    simpa [lift] using this
  have m1 := abs_le.1 (Signed.mul_le (a := a.val) (α := 7) (by rw [Nat.abs_cast]; exact_mod_cast ha) h1.2.2.2.2)
  have m0 := abs_le.1 (Signed.mul_le (a := b.val) (α := 7) (by rw [Nat.abs_cast]; exact_mod_cast hb) h0.2.2.2.2)
  have ends := i64_ends
  obtain ⟨w1, w2, w3, w4, w5⟩ := hp
  obtain ⟨-, x1, -, -, r1⟩ := h1
  obtain ⟨-, x0, -, -, r0⟩ := h0
  obtain ⟨-, xw, -, -, rw'⟩ := hw
  rw [abs_le] at w5 r1 r0 rw'
  refine spec_bind (I64.mul_spec (by rw [cast a ha, x1]; omega) (by rw [cast a ha, x1]; omega)) fun i ei => ?_
  rw [cast a ha, x1] at ei
  refine spec_bind (I64.add_spec (by omega) (by omega)) fun i1 e1 => ?_
  refine spec_bind (I64.mul_spec (by rw [cast b hb, x0]; omega) (by rw [cast b hb, x0]; omega)) fun i2 e2 => ?_
  rw [cast b hb, x0] at e2
  refine spec_bind (I64.add_spec (by omega) (by omega)) fun i3 e3 => ?_
  refine spec_bind (I64.add_spec (by omega) (by omega)) fun i4 e4 => ?_
  exact (spec_ok _).2 ⟨_, rfl, w1, by show i4.val = _; omega, w3, w4, by rw [abs_le]; dsimp only; omega⟩
theorem pos_of_toNat {y : ℤ} (h : 0 < y.toNat) : 0 < y := by omega
theorem product_spec (hρ : ρ ∈ rows) {y T z u I} (hy : IsAdmit y ρ) (hT : spectrum.Tables.new = ok T) (s : Array U32 128#usize)
    (hs : NatsAre 128 s.val (Spec z)) (hz : ∀ t < 128, Spec z t ≤ 2 ^ 17) (hu : IsPlaces ρ u I) :
    admit.Admit.product y T s u ⦃ r => match r with
      | none => ¬ Admits ρ I z
      | some p => (∀ t < 128, 0 < y1 ρ z t ∧ 0 < y0 ρ z t ∧ 0 < yW ρ z t) ∧ ∑ t ∈ range 128, gain ρ z t < 2 ^ 31 ∧
        ∃ dg, every (ρ.k - 1) (fun r => factor (entry (gain ρ z) ρ.m I (r + 1)) ρ.m) = some dg ∧ IsProduct p (total ρ z dg) (2 ^ 22) ⦄ := by
  obtain ⟨⟨a1, a2, -⟩, s1, s2, s3, s4⟩ := rows_admit ρ hρ
  have t1 := s1.2
  have t2 := s2.2
  have t4 := s4.2
  unfold admit.Admit.product
  refine spec_bind (factors_spec _ _ s _ hs hz (by rw [hy.al1]; omega) (by rw [hy.be1]; omega)) fun v1 h1 => ?_
  refine spec_bind (factors_spec _ _ s _ hs hz (by rw [hy.al2]; omega) (by rw [hy.beA]; omega)) fun v0 h0 => ?_
  refine spec_bind (factors_spec _ _ s _ hs hz (by rw [hy.al2]; omega) (by rw [hy.beW]; omega)) fun vw hw => ?_
  rw [hy.al1, hy.be1] at h1
  rw [hy.al2, hy.beA] at h0
  rw [hy.al2, hy.beW] at hw
  change NatsAre 128 _ fun t => (yW ρ z t).toNat at hw
  change NatsAre 128 _ fun t => (y1 ρ z t).toNat at h1
  change NatsAre 128 _ fun t => (y0 ρ z t).toNat at h0
  refine spec_bind (positive_spec _ _ h1) fun b1 p1 => ?_
  cases b1 with
  | false =>
    rw [if_neg Bool.false_ne_true, spec_ok]
    exact fun c => Bool.false_ne_true (p1.2 fun t ht => by have := ((admits_iff ..).1 c).1 t ht; omega)
  | true =>
  rw [if_pos rfl]
  refine spec_bind (positive_spec _ _ h0) fun b0 p0 => ?_
  cases b0 with
  | false =>
    rw [if_neg Bool.false_ne_true, spec_ok]
    exact fun c => Bool.false_ne_true (p0.2 fun t ht => by have := ((admits_iff ..).1 c).1 t ht; omega)
  | true =>
  rw [if_pos rfl]
  refine spec_bind (positive_spec _ _ hw) fun bw pw => ?_
  cases bw with
  | false =>
    rw [if_neg Bool.false_ne_true, spec_ok]
    exact fun c => Bool.false_ne_true (pw.2 fun t ht => by have := ((admits_iff ..).1 c).1 t ht; omega)
  | true =>
  rw [if_pos rfl]
  have pw := pw.1 rfl
  have p1 := p1.1 rfl
  have p0 := p0.1 rfl
  refine spec_bind (gains_spec _ _ s v0 _ _ hs hz h0 p0 ⟨hy.beD, s3.2⟩) fun o ho => ?_
  by_cases c : ∑ t ∈ range 128, gain ρ z t < 2 ^ 31
  swap
  · rw [ho.2 c]
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact fun d => c ((admits_iff ..).1 d).2.1
  obtain ⟨a, rfl, ha⟩ := ho.1 c
  clear ho
  simp only [branch_some, bind_tc_ok, lift]
  refine spec_bind (kernel_spec hT a _ ha c) fun k hk => ?_
  refine spec_bind unit_spec fun u1 hu1 => ?_
  refine spec_bind (roots_spec v1 h1 p1 hu1) fun q1 hq1 => ?_
  refine spec_bind unit_spec fun u2 hu2 => ?_
  refine spec_bind (roots_spec v0 h0 p0 hu2) fun q0 hq0 => ?_
  refine spec_bind unit_spec fun uw huw => ?_
  refine spec_bind (roots_spec vw hw pw huw) fun qw hqw => ?_
  have hk' := (rows_sizes ρ hρ).k
  have hm := (rows_sizes ρ hρ).m
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun r1 hr1 => ?_
  refine spec_bind unit_spec fun u3 hu3 => ?_
  refine spec_bind (repeat_spec (n := ρ.l) (by omega) hq1 hu3 (by norm_num) r1 (hy.l1 ▸ hr1.1)) fun q4 hq4 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun r0 hr0 => ?_
  refine spec_bind (repeat_spec (n := ρ.k - 1) (by omega) hq0 hq4 (by norm_num) r0 (hy.scored ▸ hr0.1)) fun q5 hq5 => ?_
  refine spec_bind (admit_times_spec hq5 (by norm_num) qw.v (by have := hqw.1; have := hqw.2.2.1; omega)) fun q6 hq6 => ?_
  rw [hqw.1] at hq6
  refine spec_bind (rows_spec hq6 (by norm_num) k c hk (placed hu) hm.2 (by omega) (by omega)) fun o1 ho1 => ?_
  generalize e : (every (ρ.k - 1) fun r => factor (entry (gain ρ z) ρ.m I (r + 1)) ρ.m) = all at ho1
  cases ho1 with
  | none =>
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    intro d
    obtain ⟨-, -, dg, hd, -⟩ := (admits_iff ..).1 d
    rw [e] at hd; cases hd
  | @some p dg hp =>
  simp only [branch_some, bind_tc_ok]
  refine spec_mono (exponents_spec hp hq1 hq0 hqw _ _ (by rw [hy.l1]; omega) (by rw [hy.scored]; omega)) ?_
  rintro _ ⟨w, rfl, hw'⟩
  refine ⟨fun t ht => ⟨pos_of_toNat (p1 t ht), pos_of_toNat (p0 t ht), pos_of_toNat (pw t ht)⟩, c, dg, rfl, ?_⟩
  simp only [total, product_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hy.l1, hy.scored] at hw'
  exact hw'
theorem admits_row (hρ : ρ ∈ rows) {y T z u I} (hy : IsAdmit y ρ) (hT : spectrum.Tables.new = ok T) (s : Array U32 128#usize)
    (hs : NatsAre 128 s.val (Spec z)) (hz : ∀ t < 128, Spec z t ≤ 2 ^ 17) (hu : IsPlaces ρ u I) :
    admit.Admit.admits y T s u ⦃ r => (r = true ↔ Admits ρ I z) ⦄ := by
  obtain ⟨⟨-, -, f0, f1, f2⟩, -⟩ := rows_admit ρ hρ
  have hk := (rows_sizes ρ hρ).k
  have hR := (rows_sizes ρ hρ).nR
  have la : u.at.len.val = ρ.nR := hu.length
  have l1 := hy.l1
  have sc := hy.scored
  have ends := i64_ends
  have := @usize_big
  unfold admit.Admit.admits
  refine spec_bind (Usize.mul_spec (by show 48 * 128 ≤ _; omega)) fun i ei => ?_
  have ei : i.val = 6144 := ei
  refine spec_bind (Usize.add_spec (by omega)) fun i1 e1 => ?_
  refine spec_bind (Usize.add_spec (by show _ + 1 ≤ _; omega)) fun i2 e2 => ?_
  have e2 : i2.val = ρ.l + ρ.k := by have : i2.val = i1.val + 1 := e2; omega
  refine spec_bind (Usize.mul_spec (by rw [ei]; omega)) fun i3 e3 => ?_
  rw [ei] at e3
  refine spec_bind (Usize.mul_spec (by show 30 * _ ≤ _; omega)) fun i5 e5 => ?_
  have e5 : i5.val = 30 * ρ.nR := la ▸ e5
  refine spec_bind (Usize.add_spec (by omega)) fun unit eu => ?_
  have bu : unit.val ≤ 2 ^ 20 := by omega
  refine spec_bind (product_spec hρ hy hT s hs hz hu) fun o ho => ?_
  cases o with
  | none => simpa using ho
  | some p =>
    obtain ⟨c1, c2, dg, e, w1, w2, w3, w4, -⟩ := ho
    have fe := hy.fe
    dsimp only
    refine spec_bind (UScalar.hcast_inBounds_spec .I64 unit (by clear * - bu; scalar_tac)) fun i6 e6 => ?_
    refine spec_bind (I64.sub_spec (by omega) (by omega)) fun i4 e4 => ?_
    refine spec_mono (reaches_spec _ _ _ _ (w1 ▸ ⟨w3, w4⟩) (hy.fm ▸ ⟨f0, f1⟩) (by rw [abs_lt]; omega)) fun r hr => ?_
    rw [hr, admits_iff, hy.fm, w1, w2, show i4.val = 48 * 128 * (ρ.l + ρ.k) + 30 * ρ.nR - ρ.fe by omega, e]
    exact ⟨fun f => ⟨c1, c2, dg, rfl, f⟩, fun ⟨_, _, _, h, f⟩ => by cases h; exact f⟩
end Adm
end Refine.RimeEarned
