import Refine.Glaze.Proof.Parts.Units
import Refine.Glaze.Proof.Rotation
import Refine.Mldsa.Proof.Wipe
import Refine.Glaze.Statement.Parts.Latent
/-! # The direction, the shell and the latent -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

/-- The norm of the normal values, with 112 bits after the point. -/
def normOf (z : List ℤ) : ℕ := Nat.sqrt ((sq z).toNat * 2 ^ 64)
/-- Its inverse, as the code reads it. -/
def inverseOf (z : List ℤ) : ℤ := (longDiv (2 ^ 104) 0 (normOf z) : ℤ).bmod (2 ^ 128)
theorem direction_eq (z : List ℤ) : Sample.direction z = z.map fun x => rounded (x * inverseOf z) 120 := rfl
theorem inverse_abs (z : List ℤ) : |inverseOf z| ≤ 2 ^ 127 := by
  have a := Int.le_bmod (x := longDiv (2 ^ 104) 0 (normOf z)) (m := 2 ^ 128) (by norm_num)
  have b := Int.bmod_lt (x := longDiv (2 ^ 104) 0 (normOf z)) (m := 2 ^ 128) (by norm_num)
  unfold inverseOf
  rw [abs_le]; constructor <;> omega
theorem norm_lt (z : List ℤ) : sq z * 2 ^ 64 < ((normOf z : ℤ) + 1) ^ 2 := by
  have := Nat.lt_succ_sqrt' ((sq z).toNat * 2 ^ 64)
  have e : ((sq z).toNat : ℤ) = sq z := Int.toNat_of_nonneg (sq_nonneg' z)
  rw [← e]; exact_mod_cast this
theorem norm_le (z : List ℤ) : (normOf z : ℤ) ^ 2 ≤ sq z * 2 ^ 64 := by
  have := Nat.sqrt_le' ((sq z).toNat * 2 ^ 64)
  have e : ((sq z).toNat : ℤ) = sq z := Int.toNat_of_nonneg (sq_nonneg' z)
  rw [← e]; exact_mod_cast this
theorem norm_small {z : List ℤ} (h : sq z ≤ 2 ^ 177) : normOf z < 2 ^ 121 := by
  have := norm_le z
  by_contra c
  have c : (2 : ℤ) ^ 121 ≤ normOf z := by exact_mod_cast not_lt.1 c
  have := pow_le_pow_left₀ (by norm_num) c 2
  omega
theorem inverse_eq {z : List ℤ} (h : sq z ≤ 2 ^ 177) (big : 2 ^ 105 < normOf z) : inverseOf z = (2 ^ 232 / normOf z : ℕ) := by
  have s := norm_small h
  unfold inverseOf
  generalize normOf z = n at s big
  have lt : 2 ^ 232 / n < 2 ^ 127 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  rw [longDiv_eq (by omega) (by omega) (by norm_num), show 2 ^ 104 * 2 ^ 128 + 0 = 2 ^ 232 by norm_num]
  generalize 2 ^ 232 / n = v at lt
  exact Int.bmod_eq_of_le (by omega) (by omega)
/-- The inverse times the norm is at most 2^201, however small the norm. -/
theorem inverse_sq {z : List ℤ} (h : sq z ≤ 2 ^ 177) : inverseOf z ^ 2 * sq z ≤ 2 ^ 201 * 2 ^ 201 := by
  have s0 := sq_nonneg' z
  have lt := norm_lt z
  by_cases big : 2 ^ 105 < normOf z
  · rw [inverse_eq h big]
    have m : ((2 ^ 232 / normOf z : ℕ) : ℤ) * normOf z ≤ 2 ^ 232 := by exact_mod_cast Nat.div_mul_le_self _ _
    have big : (2 : ℤ) ^ 105 < normOf z := by exact_mod_cast big
    have v0 := Int.natCast_nonneg (2 ^ 232 / normOf z)
    generalize ((2 ^ 232 / normOf z : ℕ) : ℤ) = v at m v0
    generalize (normOf z : ℤ) = n at m big lt
    have a : (v * n) ^ 2 ≤ (2 ^ 232) ^ 2 := pow_le_pow_left₀ (mul_nonneg v0 (by omega)) m 2
    have b : (n + 1) ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
    have c : v ^ 2 * (sq z * 2 ^ 64) ≤ v ^ 2 * (2 * n) ^ 2 := mul_le_mul_of_nonneg_left (lt.le.trans b) (by positivity)
    linarith
  · have n : (normOf z : ℤ) + 1 ≤ 2 ^ 106 := by omega
    have a := pow_le_pow_left₀ (by positivity) n 2
    have b : inverseOf z ^ 2 ≤ (2 ^ 127) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (inverse_abs z) 2
    have c : sq z ≤ 2 ^ 148 := by omega
    exact (mul_le_mul b c s0 (by positivity)).trans (by norm_num)
theorem entry_le {z : List ℤ} (h : sq z ≤ 2 ^ 177) {x : ℤ} (hx : x ∈ z) : |rounded (x * inverseOf z) 120| ≤ 2 ^ 81 := by
  refine rounded_le (by norm_num) (abs_le_of_sq_le_sq' (b := 2 ^ 81 * 2 ^ 120) ?_ (by norm_num) |> abs_le.2)
  have := mul_le_mul_of_nonneg_left (le_sq hx) (sq_nonneg (inverseOf z))
  have := inverse_sq h
  linarith
theorem direction_sq {z : List ℤ} (hl : z.length = 257) (h : sq z ≤ 2 ^ 177) : sq (Sample.direction z) ≤ 2 ^ 168 := by
  have a := sq_rounded z (fun x => x * inverseOf z) (inverseOf z) 120 (by norm_num) fun x => mul_comm _ _
  have b := inverse_sq h
  rw [← direction_eq, hl] at a
  push_cast at a
  linarith

theorem draws_le {f : Flow} : ∀ {n i : ℕ} {p}, draws (Normal.standard f) n i = some p →
    (∀ x ∈ p.1, |x| < 2 ^ 84) ∧ i + n * 24 ≤ p.2
  | 0, i, p, h => by cases h; simp
  | n + 1, i, p, h => by
    simp only [draws, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨xs, j⟩, h1, ⟨x, k⟩, h2, rfl⟩ := h
    have a := draws_le h1
    have b := standard_le h2
    refine ⟨fun y hy => ?_, by dsimp only at a b ⊢; omega⟩
    rcases List.mem_append.1 hy with c | c
    · exact a.1 y c
    · rw [List.mem_singleton.1 c]; exact b.1
theorem normals_sq {z : List ℤ} (hl : z.length = 257) (h : ∀ x ∈ z, |x| < 2 ^ 84) : sq z ≤ 2 ^ 177 := by
  have := sq_le_of_abs fun x hx => (h x hx).le
  rw [hl] at this
  exact this.trans (by norm_num)

theorem fix_loop_spec (g : Vec I128) (v : I128) (hl : g.val.length = 257) (h : ∀ x ∈ ints g.val, |rounded (x * v.val) 120| ≤ 2 ^ 81)
    (d : Vec I128) (a : Vec I64) (hd : d.val = []) (ha : a.val = []) :
    latent.fix_loop ⟨0#usize, rotation.DIM⟩ g v d a ⦃ r => ints r.1.val = (ints g.val).map (fun x => rounded (x * v.val) 120) ∧
      ints r.2.val = (ints r.1.val).map (roundedUp · 68) ⦄ := by
  have hD := dim_val
  have hB := bits_val
  have hI : latent.fix.INVERSE.val = 120 := by simp [latent.fix.INVERSE]
  have hA : params.DIRECTION_BITS.val = 12 := by simp [params.DIRECTION_BITS]
  have big := usize_big
  unfold latent.fix_loop
  refine index_loop _ (fun t s => ints s.1.val = ((ints g.val).take t).map (fun x => rounded (x * v.val) 120) ∧
    ints s.2.val = (ints s.1.val).map (roundedUp · 68)) _ _ _ _ (by simp) (by simp [hd, ha, ints]) ?_ ?_
  · rintro i it it' ⟨d, a⟩ hi e ⟨h1, h2⟩
    have hi : i.val < 257 := hD ▸ hi
    dsimp only at h1 h2
    have l1 : d.val.length = i.val := by have := congrArg List.length h1; simp at this; omega
    have l2 : a.val.length = i.val := by have := congrArg List.length h2; simp at this; omega
    simp only [latent.fix_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have hx : x.val ∈ ints g.val := by rw [ex]; exact List.mem_map_of_mem (List.getElem_mem _)
    have s := h _ hx
    step with mul_shift_spec x v latent.fix.INVERSE (by omega) (by omega) (by rw [hI]; exact s.trans_lt (by norm_num)) as ⟨u, eu⟩
    rw [hI] at eu
    rw [← eu] at s
    have s' := abs_le.1 s
    step as ⟨d', ed⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have v4 : i4.val = 2 ^ 67 := by rw [e4, show i3.val = 67 by omega, shl_eq]; exact (bmod128 (by norm_num)).trans (by norm_num)
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have v7 : i7.val = roundedUp u.val 68 := by rw [e7, show i6.val = 68 by omega, Scalar.shr_eq, e5, v4]; rfl
    have w : |roundedUp u.val 68| ≤ 2 ^ 13 := roundedUp_le (by norm_num) (s.trans (by norm_num))
    step as ⟨i8, e8⟩
    step as ⟨a', ea⟩
    refine ⟨_, rfl, ?_, ?_⟩ <;> dsimp only
    · rw [ed, List.take_add_one, List.getElem?_eq_getElem (by simpa using (by omega : i.val < g.val.length))]
      simp only [ints, List.map_append, List.map_cons, List.map_nil, Option.toList_some, List.getElem_map] at h1 ⊢
      rw [h1, eu, ex]
    · rw [ea, ed]
      simp only [ints, List.map_append, List.map_cons, List.map_nil] at h2 ⊢
      rw [h2, e8, cast_down (by rw [v7]; exact w.trans_lt (by norm_num)), v7]
  · rintro it it' ⟨d, a⟩ e ⟨h1, h2⟩
    simp only [latent.fix_loop.body, e, bind_tc_ok]
    rw [hD, List.take_of_length_le (by simp [hl])] at h1
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩

theorem wipe_i128 (m : Vec I128) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes) m ⦃ _ => True ⦄ := by
  obtain ⟨l, hl⟩ := Mldsa.each_returns (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩) m.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hl]

theorem to_usize {y : U64} (h : y.val < 2 ^ 32) : (UScalar.cast .Usize y).val = y.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) ?_))
  cases System.Platform.numBits_eq <;> simp [*]
theorem low5 {x y : U64} (h : y.val = (x &&& 31#u64).val) : (UScalar.cast .Usize y).val = x.val % 32 := by
  have : (x &&& 31#u64).val = x.val % 2 ^ 5 := Scalar.and_low (by simp)
  rw [to_usize (by omega)]; omega

theorem fixes : Fixes := by
  refine ⟨fun d f i hd => ?_, ?_⟩
  · have hD := dim_val
    have hB := bits_val
    have hI : latent.fix.INVERSE.val = 120 := by simp [latent.fix.INVERSE]
    unfold latent.fix Sample.fix
    have run := vector_wide_runs d rotation.DIM hd
    rw [hD] at run
    generalize ho : draws (Normal.standard f) 257 i = o at run
    refine Runs.map run ?_
    rintro ⟨g, d1⟩ ⟨z, j⟩ hz ⟨e, g1⟩
    replace hz := ho.trans hz
    dsimp only at e g1 ⊢
    have hl : z.length = 257 := draws_length hz
    have hs := normals_sq hl (draws_le hz).1
    subst e
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have v3 : i3.val = 2 ^ 104 := by
      rw [e3, show i2.val = 104 by omega, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U128.size, U128.numBits]
    step with norm_spec (alloc.vec.Vec.deref g) (by rw [deref_val]; exact hs.trans_lt (by norm_num)) as ⟨n, en⟩
    rw [deref_val] at en
    step with wide_div_any i3 0#u128 n as ⟨w, ew⟩
    step as ⟨v, ev⟩
    have vv : v.val = inverseOf (ints g.val) := by rw [ev, UScalar.hcast_val_eq, ew, v3, en]; rfl
    step with fix_loop_spec g v (by simpa using hl) (fun x hx => vv ▸ entry_le hs hx)
      (alloc.vec.Vec.with_capacity I128 rotation.DIM) (alloc.vec.Vec.with_capacity I64 rotation.DIM) rfl rfl as ⟨dir, a, ed, ea⟩
    step with wipe_i128
    step as ⟨i6, d2, e6, g2⟩
    step as ⟨i7, e7⟩
    step as ⟨j1, ej1⟩
    step as ⟨i8, d3, e8, g3⟩
    step as ⟨i9, e9⟩
    step as ⟨j2, ej2⟩
    refine ⟨?_, g3⟩
    rw [vv, ← direction_eq] at ed
    simp only [fixedOf]
    rw [ea, ed, ej1, ej2, low5 e7, low5 e9, e6, e8]
  · rintro f i y hy
    obtain ⟨⟨z, j⟩, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    have hl : z.length = 257 := draws_length hz
    have le := draws_le hz
    have hs := normals_sq hl le.1
    refine ⟨⟨by simp [direction_eq, hl], direction_sq hl hs, by simp [direction_eq, hl], fun v hv => ?_,
      Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩, by have := le.2; dsimp only at this ⊢; omega⟩
    simp only [direction_eq, List.mem_map] at hv
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hv
    exact (roundedUp_le (B := 2 ^ 13) (by norm_num) ((entry_le hs hx).trans (by norm_num))).trans_lt (by norm_num)

theorem shell_lt {j j' : ℕ} {s : ℕ × ℕ} : Sample.shell j j' s < 63 := by unfold Sample.shell; split <;> omega
theorem shell_spec (x : latent.Fixed) (s : latent.Toss) (h1 : x.j.val < 32) (h2 : x.j2.val < 32) (h3 : s.shift.val < 32)
    (h4 : s.shift2.val < 32) :
    latent.shell x s ⦃ r => r.val = Sample.shell x.j.val x.j2.val (s.shift.val, s.shift2.val) ∧ r.val < 63 ⦄ := by
  have big := usize_big
  unfold latent.shell
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  have v1 : i1.val = i.val % 2 ^ 5 := by rw [e1]; exact Scalar.and_low (by simp)
  step as ⟨t, et⟩
  have et : t.val = i1.val := by rw [et, usize_cast_u64]
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have v3 : i3.val = i2.val % 2 ^ 5 := by rw [e3]; exact Scalar.and_low (by simp)
  step as ⟨p, ep⟩
  have ep : p.val = i3.val := by rw [ep, usize_cast_u64]
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  have z : i4.val = 0 ↔ t.val = 31 := by rw [e4, UScalar.val_xor, Nat.xor_eq_zero_iff]; rfl
  have v6 : i6.val = if t.val = 31 then p.val else 0 := by
    rw [e6, (Scalar.Mask.of_val (c := i4.val = 0) e5).and_left]; simp only [z]
  have : i6.val ≤ 31 := by rw [v6]; split <;> omega
  step as ⟨i7, e7⟩
  have v : (UScalar.cast .Usize i7).val = i7.val := to_usize (by omega)
  have : i7.val = Sample.shell x.j.val x.j2.val (s.shift.val, s.shift2.val) := by
    rw [e7, v6, Sample.shell]; dsimp only; split <;> split <;> omega
  rw [v, this]
  exact ⟨rfl, shell_lt⟩
theorem shells : Shells := ⟨shell_spec, fun _ _ => rfl⟩

theorem draw_loop_spec (rho : I128) (g : Vec I128) (hl : g.val.length = 257)
    (h : ∀ x ∈ ints g.val, |rounded (rho.val * x) 64| < 2 ^ 127) :
    latent.draw_loop ⟨0#usize, rotation.DIM⟩ rho g ⦃ r => ints r.val = (ints g.val).map fun x => rounded (rho.val * x) 64 ⦄ := by
  have hD := dim_val
  unfold latent.draw_loop
  refine index_loop _ (fun t s => s.val.length = 257 ∧ ∀ j < 257, (s.val[j]!).val =
    if j < t then rounded (rho.val * (g.val[j]!).val) 64 else (g.val[j]!).val) _ _ _ _ (by simp) ⟨hl, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < 257 := hD ▸ hi
    simp only [latent.draw_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have vx : x.val = (g.val[i.val]!).val := by
      have := h2 i.val hi
      rwa [if_neg (lt_irrefl _), getElem!_pos s.val i.val (by omega), ← ex] at this
    have hx : x.val ∈ ints g.val := by
      rw [vx, getElem!_pos g.val i.val (by omega)]; exact List.mem_map_of_mem (List.getElem_mem _)
    step with mul_spec' rho x (h _ hx) as ⟨y, ey⟩
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, by simp [eb, h1], fun j hj => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    by_cases c : j = i.val
    · subst c
      rw [if_pos (by omega), getElem!_pos _ _ (by simpa using (by omega : i.val < s.val.length)), List.getElem_set_self, ey, vx]
    · have := h2 j hj
      rw [getElem!_pos _ _ (by simpa using (by omega : j < s.val.length)), List.getElem_set_ne (Ne.symm c),
        ← getElem!_pos s.val j (by omega), this]
      split <;> split <;> first | rfl | omega
  · rintro it it' s e ⟨h1, h2⟩
    simp only [latent.draw_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [h1, hl]) fun j j1 j2 => ?_⟩
    have j3 : j < 257 := by simpa [h1] using j1
    have := h2 j j3
    rw [if_pos (by omega), getElem!_pos s.val j (by omega), getElem!_pos g.val j (by omega)] at this
    simpa [ints] using this

theorem latent_range (x : Fixed) (s r f i) (hx : ranges.fixed x) (hr : ranges.rotation r) :
    ranges.latent (Sample.latent x s r f i).1 := by
  obtain ⟨l, a⟩ := apply_le r x.direction hr hx.1 hx.2.1
  obtain ⟨r0, r1⟩ := radius_le (Sample.shell x.j x.j' s) f i shell_lt
  refine ⟨by simpa [Sample.latent] using l, r0, r1.trans (by norm_num), ?_⟩
  have b := sq_rounded (Rotation.apply r x.direction) (fun v => Normal.radius (Sample.shell x.j x.j' s) f i * v) _ 64 (by norm_num)
    fun _ => rfl
  have c : Normal.radius (Sample.shell x.j x.j' s) f i ^ 2 * sq (Rotation.apply r x.direction) ≤ (2 ^ 69) ^ 2 * 2 ^ 169 :=
    mul_le_mul (pow_le_pow_left₀ r0 r1.le 2) a (sq_nonneg' _) (by positivity)
  rw [l] at b
  push_cast at b
  show sq (List.map _ _) ≤ _
  linarith

theorem drawsLatent : DrawsLatent := by
  refine ⟨fun d f i x s r hd hx hr h3 h4 => ?_, fun x s r f i hx hr => ⟨latent_range x s r f i hx hr, fun t ht => ?_⟩⟩
  · obtain ⟨l, a⟩ := apply_le (rotOf r) (fixedOf x).direction hr hx.1 hx.2.1
    unfold latent.draw
    step with shell_spec x s hx.2.2.2.2.1 hx.2.2.2.2.2 h3 h4 as ⟨t, et, lt⟩
    step with radius_spec d t lt hd as ⟨rho, d1, er, g1⟩
    obtain ⟨r0, r1⟩ := radius_le t.val f i lt
    step with apply_spec r (alloc.vec.Vec.deref x.direction) hr (by simpa [fixedOf] using hx.1) (by rw [deref_val]; exact hx.2.1)
      as ⟨g, eg⟩
    rw [deref_val] at eg
    change ints g.val = Rotation.apply (rotOf r) (fixedOf x).direction at eg
    rw [← eg] at l a
    rw [← er] at r0 r1
    step with draw_loop_spec rho g (by simpa using l) (fun v hv => (rounded_le (B := 2 ^ 90) (by norm_num)
      ((abs_mul_le (A := 2 ^ 69) (B := 2 ^ 85) (by rw [abs_of_nonneg r0]; exact r1.le)
        (abs_le_sq (by norm_num) (a.trans (by norm_num)) hv)).trans (by norm_num))).trans_lt (by norm_num)) as ⟨g', eg'⟩
    refine ⟨?_, g1⟩
    rw [latentOf, Sample.latent, eg', eg, er, et]; rfl
  · obtain ⟨l, -⟩ := apply_le r x.direction hr hx.1 hx.2.1
    simp only [Sample.latent]
    rw [getElem!_pos _ t (by simpa [l] using ht), List.getElem_map, ← getElem!_pos _ t (by omega)]
    generalize Normal.radius _ f i = ρ
    generalize (Rotation.apply r x.direction)[t]! = v
    have := abs_le.1 (rounded_real (ρ * v) (s := 64) (by norm_num))
    push_cast at this
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]

/-- The two errors of the inverse, on reals: n is the norm N rounded down, and v is 2^232 / n rounded down. -/
theorem direction_error {x N n v u : ℝ} (hx : |x| ≤ 2 ^ 84) (hN : |x| * 2 ^ 32 ≤ N) (big : 6 * 2 ^ 112 ≤ N) (n1 : n ≤ N)
    (n2 : N ≤ n + 1) (v1 : v * n ≤ 2 ^ 232) (v2 : 2 ^ 232 ≤ (v + 1) * n) (hu : |u - x * v / 2 ^ 120| ≤ 1 / 2) :
    |u / 2 ^ 80 - x * 2 ^ 32 / N| ≤ 1 / 2 ^ 81 + 1 / 2 ^ 114 := by
  have N0 : 0 < N := by linarith
  have n0 : 0 < n := by linarith
  have x0 := abs_nonneg x
  have lo : 2 ^ 232 / N - 1 ≤ v := by
    have : 2 ^ 232 / N ≤ 2 ^ 232 / n := div_le_div_of_nonneg_left (by norm_num) n0 n1
    have : 2 ^ 232 / n ≤ v + 1 := (div_le_iff₀ n0).2 v2
    linarith
  have hi : (v - 2 ^ 232 / N) * N ≤ 2 ^ 118 := by
    have v3 : v ≤ 2 ^ 118 := by
      by_contra c
      have := mul_lt_mul_of_pos_right (not_le.1 c) n0
      linarith
    have v0 : 0 ≤ v + 1 := by
      by_contra c
      have := mul_neg_of_neg_of_pos (not_le.1 c) n0
      linarith
    rw [sub_mul, div_mul_cancel₀ _ N0.ne']
    by_cases c : 0 ≤ v
    · nlinarith
    · nlinarith
  have d : |x * (v - 2 ^ 232 / N)| ≤ 2 ^ 86 := by
    rw [abs_mul]
    rcases le_total 0 (v - 2 ^ 232 / N) with c | c
    · rw [abs_of_nonneg c]; nlinarith
    · rw [abs_of_nonpos c]; nlinarith
  have e : x * 2 ^ 32 / N = x * (2 ^ 232 / N) / 2 ^ 200 := by field_simp
  rw [e]
  generalize 2 ^ 232 / N = w at d
  have d := abs_le.1 d
  have hu := abs_le.1 hu
  rw [abs_le]
  constructor <;> linarith [d.1, d.2, hu.1, hu.2]

theorem directs : Directs := by
  intro z hl hz big i hi
  have hs := normals_sq hl hz
  have lt := norm_lt z
  have n0 : 2 ^ 105 < normOf z := by
    by_contra c
    have n : (normOf z : ℤ) + 1 ≤ 2 ^ 106 := by omega
    have a := pow_le_pow_left₀ (by positivity) n 2
    omega
  have mem : z[i]! ∈ z := by rw [getElem!_pos z i (by omega)]; exact List.getElem_mem _
  rw [direction_eq, getElem!_pos _ i (by simpa [hl] using hi), List.getElem_map, ← getElem!_pos z i (by omega), inverse_eq hs n0]
  have u := rounded_real (z[i]! * (2 ^ 232 / normOf z : ℕ)) (s := 120) (by norm_num)
  have s0 : (0 : ℝ) ≤ sq z := by exact_mod_cast sq_nonneg' z
  have e : √(sq z : ℝ) * 2 ^ 32 = √((sq z : ℝ) * (2 ^ 32) ^ 2) := by rw [Real.sqrt_mul s0, Real.sqrt_sq (by norm_num)]
  have r0 : 0 < √(sq z : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast lt_of_lt_of_le (by norm_num) big)
  have := direction_error (x := (z[i]! : ℤ)) (N := √(sq z : ℝ) * 2 ^ 32) (n := normOf z) (v := (2 ^ 232 / normOf z : ℕ))
    (by exact_mod_cast (hz _ mem).le) ?_ ?_ ?_ ?_ (by exact_mod_cast Nat.div_mul_le_self _ _) ?_
    (by rw [Int.cast_mul, Int.cast_natCast] at u; exact u)
  · rwa [mul_div_mul_right _ _ (by norm_num)] at this
  · refine mul_le_mul_of_nonneg_right (Real.abs_le_sqrt ?_) (by norm_num)
    exact_mod_cast le_sq mem
  · have : (6 * 2 ^ 80 : ℝ) ≤ √(sq z : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast big)
    linarith
  · rw [e]; refine Real.le_sqrt_of_sq_le ?_
    have := norm_le z
    rw [← pow_mul]; exact_mod_cast this
  · rw [e]; refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← pow_mul]; exact_mod_cast lt.le
  · have := Nat.lt_div_mul_add (a := 2 ^ 232) (b := normOf z) (by omega)
    rw [add_mul, one_mul]; exact_mod_cast this.le

end Refine.Glaze
