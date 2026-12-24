import Refine.NunatakCores.Proof.View.Limits
import Refine.NunatakCores.Proof.Values.Grid
/-! # A new view, and its reading -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
open Fips204 (R Rq ml65 real power2Round w1Encode toRq sampleInBall)
open Refine.Mldsa (vi vq rq si centre1 norm1 intProduct AllUnder AllRed used ballLoop)
variable {L : view.Limits} {p : Profile} {t : Vector Rq 6}

theorem q_val : mldsa.ring.Q.val = q := by simp [mldsa.ring.Q]
theorem form_cases {f : Form} : f = .Exact ∨ f = .Coarse := by cases f <;> simp
theorem set_map {α β : Type} (f : α → β) {x : List α} {n i : ℕ} {g : ℕ → β} {z : β} (v : α) (hi : i < n)
    (h : x.map f = (List.range n).map fun k => if k < i then g k else z) (hv : f v = g i) :
    (x.set i v).map f = (List.range n).map fun k => if k < i + 1 then g k else z := by
  rw [List.map_set, h]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  split_ifs <;> first | rfl | omega | (subst_vars; exact hv)
theorem keep_map {β : Type} {x : List β} {n i : ℕ} {g : ℕ → β} {z : β} (h : x = (List.range n).map fun k => if k < i then g k else z) (hv : g i = z) :
    x = (List.range n).map fun k => if k < i + 1 then g k else z := by
  rw [h]
  refine List.map_congr_left fun k _ => ?_
  split_ifs <;> first | rfl | omega | (rw [show k = i by omega, hv])
theorem done_map {β : Type} {x : List β} {d : List ℕ} {g : ℕ → β} {z : β}
    (h : x = (List.range d.length).map fun k => if k < d.length then g d[k]! else z) : x = d.map g := by
  rw [h]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have : k < d.length := by simpa using h2
  simp [this]
theorem mem_of_map {α β γ : Type} {f : α → γ} {g : β → γ} {x : List α} {y : List β} (e : x.map f = y.map g) {a : α} (h : a ∈ x) :
    ∃ b ∈ y, g b = f a := List.mem_map.1 (e ▸ List.mem_map_of_mem h)
theorem start_map {α β : Type} (f : α → β) (a : α) (n : ℕ) (g : ℕ → β) :
    (List.replicate n a).map f = (List.range n).map fun k => if k < 0 then g k else f a := by
  refine List.ext_getElem (by simp) fun k h1 h2 => by simp

@[step] theorem newView_spec (W : Words64) (difference : Slice U32) (mu : Array U8 64#usize) (h : Row p) (hL : IsLimits L p t)
    (hd : difference.val.length = 1536) :
    view.View.new L difference mu ⦃ v => FitView v ∧ shown v = opening p (nats difference.val) (bytes mu.val) ⦄ := by
  have hc := core_val
  have hq := q_val
  obtain ⟨-, -, -, -, d1, d2, -, d3⟩ := h.digits
  unfold view.View.new view.View.new_loop
  rw [hL.profile]
  step with UScalar.cast_inBounds_spec as ⟨Q, hQ⟩
  rw [hq] at hQ
  step as ⟨x0, e0⟩
  step as ⟨hi, e1⟩
  step as ⟨re, e2⟩
  let D := nats difference.val
  have hD : D.length = 1536 := by simp [D, hd]
  let f0 (d : ℕ) : ℕ := if p.form = .Exact then 16 * d % q else 16 * cell p * d % q
  let f1 (d : ℕ) : ℕ := (if p.form = .Exact then nearest d p.middle.val / 2 ^ p.middle.val else d / 2 ^ (p.cell_bits.val - 4)) % 16
  let f2 (d : ℕ) : ℤ := if p.form = .Exact then remainder d p.middle.val else 0
  let I (i : ℕ) (s : alloc.vec.Vec U32 × alloc.vec.Vec U8 × alloc.vec.Vec I64) : Prop :=
    (s.1.val.map (·.val) = (List.range 1536).map fun k => if k < i then f0 D[k]! else 0) ∧
    (s.2.1.val.map (·.val) = (List.range 1536).map fun k => if k < i then f1 D[k]! else 0) ∧
    s.2.2.val.map (·.val) = (List.range 1536).map fun k => if k < i then f2 D[k]! else 0
  refine spec_bind (index_loop _ I (I 1536) _ _ _ (by simp) ?_ ?_ ?_) ?_
  · exact ⟨by rw [e0, hc]; exact start_map .., by rw [e1, hc]; exact start_map .., by rw [e2, hc]; exact start_map ..⟩
  · rintro l it it' ⟨a, b, c⟩ hl e ⟨h0, h1, h2⟩
    have l0 : a.val.length = 1536 := by simpa using congrArg List.length h0
    have l1 : b.val.length = 1536 := by simpa using congrArg List.length h1
    have l2 : c.val.length = 1536 := by simpa using congrArg List.length h2
    simp only [view.View.new_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have ex : x.val = D[l.val]! := by rw [hx, getElem!_pos D _ (by omega)]; simp [D, nats]
    have : x.val < 2 ^ 32 := x.hBounds
    step with UScalar.cast_inBounds_spec as ⟨d, hd'⟩
    step as ⟨u, hu⟩
    split
    · have ef := hu.1 ‹_›
      step as ⟨y, hy⟩
      rw [← hx] at hy
      subst y
      step as ⟨j, r, hj, hr⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have : i3.val < q := by rw [hi3, hQ]; exact Nat.mod_lt _ (by norm_num)
      step as ⟨_, back0, _, hb0⟩
      step with UScalar.cast_inBounds_spec as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨_, back1, _, hb1⟩
      step as ⟨i7, hi7⟩
      step as ⟨_, back2, _, hb2⟩
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · simp only [hb0, alloc.vec.Vec.set_val_eq]
        exact set_map _ _ (by omega) h0 (by simp only [f0, if_pos ef]; rw [hi4, hi3, hi2, hd', hQ, ex])
      · simp only [hb1, alloc.vec.Vec.set_val_eq]
        refine set_map _ _ (by omega) h1 ?_
        simp only [f1, if_pos ef]
        rw [hi7, Rust.Scalar.and_low (k := 4) (by simp), hi6, UScalar.cast_val_eq, hi5, hj, ex, Nat.shiftRight_eq_div_pow]
        exact Nat.mod_mod_of_dvd _ (by simp [UScalarTy.numBits])
      · simp only [hb2, alloc.vec.Vec.set_val_eq]
        exact set_map _ _ (by omega) h2 (by simp only [f2, if_pos ef]; rw [hr, ex])
    · have ef := mt hu.2 ‹_›
      have := (h.coarse (form_cases.resolve_left ef)).1
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have e2 : i2.val = cell p := by rw [hi2, hi1, hQ, Nat.shiftRight_eq_div_pow, cell]
      have : i2.val ≤ q := by rw [e2, cell]; exact (Nat.div_le_self ..).trans (by norm_num)
      step as ⟨i3, hi3⟩
      have : i3.val * d.val ≤ 16 * q * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have : i5.val < q := by rw [hi5, hQ]; exact Nat.mod_lt _ (by norm_num)
      step as ⟨_, back0, _, hb0⟩
      step with UScalar.cast_inBounds_spec as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨_, back1, _, hb1⟩
      step as ⟨i10, hi10⟩
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · simp only [hb0, alloc.vec.Vec.set_val_eq]
        exact set_map _ _ (by omega) h0 (by simp only [f0, if_neg ef]; rw [hi6, hi5, hi4, hi3, hd', hQ, ex, e2])
      · simp only [hb1, alloc.vec.Vec.set_val_eq]
        refine set_map _ _ (by omega) h1 ?_
        simp only [f1, if_neg ef]
        rw [hi10, Rust.Scalar.and_low (k := 4) (by simp), hi9, UScalar.cast_val_eq, hi8, hi7, hd', ex, Nat.shiftRight_eq_div_pow]
        exact Nat.mod_mod_of_dvd _ (by simp [UScalarTy.numBits])
      · exact keep_map h2 (by simp only [f2, if_neg ef])
  · rintro it it' ⟨a, b, c⟩ e hI
    simp only [view.View.new_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hc ▸ hI⟩
  rintro ⟨a, b, c⟩ ⟨h0, h1, h2⟩
  dsimp only at h0 h1 h2
  rw [← hD] at h0 h1 h2
  have g0 := done_map h0
  have g1 := done_map h1
  have g2 := done_map h2
  have z (N : Usize) (m : ℕ) (hm : 0 < m) : AllUnder m (Array.repeat N (Array.repeat 256#usize 0#u32)).val N.val :=
    allUnder_iff.2 ⟨by simp, fun l hl => by rw [wordAt_zero N hl]; exact hm⟩
  have z0 (j : ℕ) (hj : j < 256) : ((Array.repeat 256#usize 0#u32).val[j]!).val = 0 := by
    have one (n i : ℕ) (h : i < n) : (List.replicate n 0#u32)[i]! = 0#u32 := by simp [h]
    rw [Array.repeat_val, one (256#usize : Usize).val _ hj]; rfl
  have zq : rq (Array.repeat 256#usize 0#u32) = .replicate 256 0 := by
    refine Mldsa.rq_ext fun j => ?_
    rw [Mldsa.fv, z0 j j.isLt]
    simp [Vector.get]
  have zr : Mldsa.Red (Array.repeat 256#usize 0#u32) := fun j hj => by rw [z0 j hj]; norm_num
  have zc (j : Fin 256) : (centre1 (rq (Array.repeat 256#usize 0#u32)))[j].natAbs = 0 := by
    rw [zq]; simp [centre1, Fips204.modpm]
  change ok _ ⦃ _ ⦄
  rw [spec_ok]
  refine ⟨⟨⟨by simpa [hD] using congrArg List.length g0, fun x hx => ?_⟩, ⟨by simpa [hD] using congrArg List.length g1, fun x hx => ?_⟩,
    ⟨by simpa [hD] using congrArg List.length g2, fun x hx => ?_⟩, .inl (by simp), z 6#usize 16 (by omega),
    ⟨zr, (Mldsa.norm1_le ..).2 fun j => (zc j).trans_le (Nat.zero_le _), (Finset.sum_eq_zero fun j _ => zc j).trans_le (Nat.zero_le _)⟩,
    z 6#usize _ (by norm_num), z 5#usize _ (by norm_num)⟩, ?_⟩
  · obtain ⟨d, -, e⟩ := mem_of_map g0 hx
    rw [← e]; simp only [f0]; split_ifs <;> exact Nat.mod_lt _ (by norm_num)
  · obtain ⟨d, -, e⟩ := mem_of_map g1 hx
    rw [← e]; exact Nat.mod_lt _ (by norm_num)
  · obtain ⟨d, -, e⟩ := mem_of_map g2 hx
    rw [← e]; simp only [f2]; split_ifs
    · exact remainder_le ..
    · simp
  · refine Shown.ext rfl g0 g1 g2 (by simp [shown, opening]) ?_ (by simp [shown, opening, bytes, byte]) zq ?_ ?_
    · exact (vi_eq ..).trans (byPlace_congr fun l hl => by rw [wordAt_zero 6#usize hl]; rfl)
    · exact (vq_eq ..).trans (byPlace_congr fun l hl => by rw [wordAt_zero 6#usize hl]; simp)
    · exact (vq_eq ..).trans (byPlace_congr fun l hl => by rw [wordAt_zero 5#usize hl]; simp)

theorem vq_inj {N : Usize} {v w : Array Mldsa.Poly N} (hv : AllRed v.val N.val) (hw : AllRed w.val N.val) (e : vq v.val N.val = vq w.val N.val) :
    v = w := words_ext fun l hl => by rw [← place_val hv hl, ← place_val hw hl, e]
theorem shown_inj {v v' : view.View} (h : FitView v) (h' : FitView v') (e : shown v = shown v') : v = v' := by
  have un {ty} {a b : List (UScalar ty)} (e : nats a = nats b) : a = b := List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) e
  have si {ty} {a b : List (IScalar ty)} (e : ints a = ints b) : a = b := List.map_injective_iff.2 (fun _ _ => IScalar.eq_of_val_eq) e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := Shown.ext_iff.1 e
  have c : v.c = v'.c := by
    refine Std.Array.ext _ _ (List.ext_getElem (by simp) fun j h1 h2 => UScalar.eq_of_val_eq ?_)
    have hj : j < 256 := by simpa using h1
    have := congrArg (fun x : Rq => x[j].val) e8
    simp only [shown, rq, Vector.getElem_ofFn, ZMod.val_natCast] at this
    rwa [Nat.mod_eq_of_lt (h.c.1 j hj), Nat.mod_eq_of_lt (h'.c.1 j hj), getElem!_pos v.c.val _ h1, getElem!_pos v'.c.val _ h2] at this
  have w1 : v.w1 = v'.w1 := words_ext fun l hl => by
    have := congrArg (place · l) e6
    simp only [shown] at this
    rw [place_vi (n := 6) _ hl, place_vi (n := 6) _ hl] at this
    exact_mod_cast this
  cases v; cases v'
  simp only [view.View.mk.injEq]
  exact ⟨Std.Array.ext _ _ (bytes_injective e1), alloc.vec.Vec.ext _ _ (un e2), alloc.vec.Vec.ext _ _ (un e3), alloc.vec.Vec.ext _ _ (si e4),
    alloc.vec.Vec.ext _ _ (bytes_injective e5), w1, Std.Array.ext _ _ (bytes_injective e7), c, vq_inj h.low h'.low e9, vq_inj h.psi h'.psi e10⟩

end Refine.NunatakCores.Proof
