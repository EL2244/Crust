import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Accept
import Refine.RimeEarned.Proof.Fixed
/-! # Sums of products mod 2^128 -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open ControlFlow Basics Signed Fx
namespace Exact
abbrev Long := Array I64 256#usize
/-- The word holds z mod 2^128. -/
def Mod (r : I128) (z : ℤ) : Prop := r.val ≡ z [ZMOD 2 ^ 128]
omit [rime_earned.Ext] in section
theorem bmod_mod (z : ℤ) (n : ℕ) : z.bmod n ≡ z [ZMOD n] := Int.bmod_emod
theorem Mod.val {r z} (h : Mod r z) : r.val = z.bmod (2 ^ 128) := by
  have b : -2 ^ 127 ≤ r.val ∧ r.val < 2 ^ 127 := r.hBounds
  have e : r.val.bmod (2 ^ 128) = r.val := Int.bmod_eq_of_le_mul_two (by push_cast; omega) (by push_cast; omega)
  rw [← e, ← Int.emod_bmod, ← Int.emod_bmod z]
  exact congrArg (Int.bmod · (2 ^ 128)) h
theorem Mod.of {r : I128} {z : ℤ} (h : r.val = z.bmod (2 ^ 128)) : Mod r z := by
  unfold Mod; rw [h]; exact bmod_mod z (2 ^ 128)
theorem Mod.add {a b A B} (ha : Mod a A) (hb : Mod b B) : Mod (core.num.I128.wrapping_add a b) (A + B) := by
  unfold Mod; rw [core.num.I128.wrapping_add_val_eq]; exact (bmod_mod _ (2 ^ 128)).trans (Int.ModEq.add ha hb)
theorem Mod.mul {a b A B} (ha : Mod a A) (hb : Mod b B) : Mod (core.num.I128.wrapping_mul a b) (A * B) := by
  unfold Mod; rw [core.num.I128.wrapping_mul_val_eq]; exact (bmod_mod _ (2 ^ 128)).trans (Int.ModEq.mul ha hb)
theorem Mod.refl {a : I128} {A : ℤ} (h : a.val = A) : Mod a A := by unfold Mod; rw [h]
theorem Mod.exact {r z} (h : Mod r z) (hz : |z| < 2 ^ 127) : r.val = z := h.val.trans (b128 hz)
theorem wide_val (k : U64) : (UScalar.hcast .I128 k).val = k.val := by
  have := lt64 k
  rw [UScalar.hcast_val_eq]; exact b128 (by rw [abs_lt]; omega)
end
theorem wide_spec (a b : I64) : test.wide a b ⦃ (Mod · (a.val * b.val)) ⦄ := by
  simp only [test.wide, lift, bind_tc_ok, spec_ok]
  exact (Mod.refl (core.convert.num.FromI128I64.from_val_eq a)).mul (Mod.refl (core.convert.num.FromI128I64.from_val_eq b))
theorem squares_mod (w : Slice Long) {n W} (hw : Holds n w.val W) : test.squares w ⦃ (Mod · (∑ p ∈ range (256 * n), W p ^ 2)) ⦄ := by
  unfold test.squares test.squares_loop0
  have la : w.len.val = n := by simpa using hw.1
  refine index_loop _ (fun k (s : I128) => Mod s (∑ p ∈ range (256 * k), W p ^ 2)) _ _ _ _ (by simp) (Mod.refl (by simp)) ?_ ?_
  · rintro l it it' s hl e hs
    rw [la] at hl
    simp only [test.squares_loop0.body, e, bind_tc_ok, test.squares_loop0_loop0]
    refine spec_bind (Pₘ := fun s : I128 => Mod s (∑ p ∈ range (256 * (l.val + 1)), W p ^ 2)) ?_ fun s' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
    refine index_loop _ (fun k (s : I128) => Mod s (∑ p ∈ range (256 * l.val + k), W p ^ 2)) _ _ _ _ (by simp) hs ?_ ?_
    · rintro j it it' s hj e hs
      have hj : j.val < 256 := hj
      simp only [test.squares_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (slice_read w l (by rw [hw.1]; omega)) fun a1 e1 => ?_
      refine spec_bind (array_index a1 j hj) fun u eu => ?_
      refine spec_bind (slice_read w l (by rw [hw.1]; omega)) fun a2 e2 => ?_
      refine spec_bind (array_index a2 j hj) fun v ev => ?_
      have eu : u.val = W (256 * l.val + j.val) := by rw [eu, e1, hw.at hl hj]
      have ev : v.val = W (256 * l.val + j.val) := by rw [ev, e2, hw.at hl hj]
      refine spec_bind (wide_spec u v) fun t ht => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [← Nat.add_assoc, sum_range_succ, sq]
      rw [eu, ev] at ht
      exact hs.add ht
    · rintro it it' s e hs
      simp only [test.squares_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro it it' s e hs
    simp only [test.squares_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, la ▸ hs⟩
theorem times_mod (k : U64) {y Y} (h : Mod y Y) : test.times k y ⦃ (Mod · (k.val * Y)) ⦄ := by
  simp only [test.times, lift, bind_tc_ok, spec_ok]
  exact (Mod.refl (wide_val k)).mul h
theorem along_spec (y : Slice SignedPoly) (w : Slice Long) {n Y W} (hy : Holds n y.val Y) (hw : Holds n w.val W) :
    test.along y w ⦃ (Mod · (∑ p ∈ range (256 * n), Y p * W p)) ⦄ := by
  unfold test.along test.along_loop0
  have la : w.len.val = n := by simpa using hw.1
  refine index_loop _ (fun k (s : I128) => Mod s (∑ p ∈ range (256 * k), Y p * W p)) _ _ _ _ (by simp) (Mod.refl (by simp)) ?_ ?_
  · rintro l it it' s hl e hs
    rw [la] at hl
    simp only [test.along_loop0.body, e, bind_tc_ok, test.along_loop0_loop0]
    refine spec_bind (Pₘ := fun s : I128 => Mod s (∑ p ∈ range (256 * (l.val + 1)), Y p * W p)) ?_ fun s' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
    refine index_loop _ (fun k (s : I128) => Mod s (∑ p ∈ range (256 * l.val + k), Y p * W p)) _ _ _ _ (by simp) hs ?_ ?_
    · rintro j it it' s hj e hs
      have hj : j.val < 256 := hj
      simp only [test.along_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (slice_read y l (by rw [hy.1]; omega)) fun a1 e1 => ?_
      refine spec_bind (array_index a1 j hj) fun u eu => ?_
      refine spec_bind (slice_read w l (by rw [hw.1]; omega)) fun a2 e2 => ?_
      refine spec_bind (array_index a2 j hj) fun v ev => ?_
      have eu : u.val = Y (256 * l.val + j.val) := by rw [eu, e1, hy.at hl hj]
      have ev : v.val = W (256 * l.val + j.val) := by rw [ev, e2, hw.at hl hj]
      refine spec_bind (wide_spec _ v) fun t ht => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [← Nat.add_assoc, sum_range_succ]
      rw [core.convert.num.FromI64I32.from_val_eq, eu, ev] at ht
      exact hs.add ht
    · rintro it it' s e hs
      simp only [test.along_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro it it' s e hs
    simp only [test.along_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, la ▸ hs⟩
theorem refined_spec (n : Slice SignedPoly) (w : Slice Long) {N W u I} (hρ : ρ.Sizes) (hn : Holds ρ.k n.val N) (hw : Holds ρ.k w.val W)
    (hu : IsPlaces ρ u I) : test.refined n w u ⦃ a b => Mod a (I.map (W · ^ 2)).sum ∧ Mod b (I.map fun p => N p * W p).sum ⦄ := by
  unfold test.refined test.refined_loop
  have la : u.at.len.val = ρ.nR := by simpa using hu.length
  have lI := hu.2.2.1
  refine index_loop _ (fun k (s : I128 × I128) => Mod s.1 ((I.take k).map (W · ^ 2)).sum ∧ Mod s.2 ((I.take k).map fun p => N p * W p).sum)
    _ _ _ _ (by simp) ⟨Mod.refl (by simp), Mod.refl (by simp)⟩ ?_ ?_
  · rintro i it it' ⟨s, t⟩ hi e ⟨hs, ht⟩
    rw [la] at hi
    obtain ⟨p0, -, p1, p3⟩ := hu.entry hρ hi
    simp only [test.refined_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (places_row_spec hρ hu i hi) fun l el => ?_
    refine spec_bind (vec_read u.at i p0) fun j ej => ?_
    have ej : (core.convert.num.FromUsizeU8.from j).val = (u.at.val[i.val]!).val := by rw [ej]; simp
    have p2 : (u.at.val[i.val]!).val < 256 := (u.at.val[i.val]!).hBounds
    have hj : (core.convert.num.FromUsizeU8.from j).val < (256#usize).val := by rw [ej]; exact p2
    have l6 : l.val < ρ.k := by generalize i.val / ρ.m = t at *; omega
    rw [← el] at p3
    have rw' (a : Long) (ea : a = w.val[l.val]!) (v : I64) (ev : v = a.val[(core.convert.num.FromUsizeU8.from j).val]!) :
        v.val = W I[i.val]! := by rw [ev, ea, ej, hw.at l6 p2, p3]
    refine spec_bind (slice_read w l (by rw [hw.1]; omega)) fun a1 e1 => spec_bind (array_index a1 _ hj) fun v1 f1 => ?_
    refine spec_bind (slice_read w l (by rw [hw.1]; omega)) fun a2 e2 => spec_bind (array_index a2 _ hj) fun v2 f2 => ?_
    refine spec_bind (wide_spec v1 v2) fun q hq => ?_
    refine spec_bind (slice_read n l (by rw [hn.1]; omega)) fun a3 e3 => spec_bind (array_index a3 _ hj) fun v3 f3 => ?_
    refine spec_bind (slice_read w l (by rw [hw.1]; omega)) fun a4 e4 => spec_bind (array_index a4 _ hj) fun v4 f4 => ?_
    refine spec_bind (wide_spec _ v4) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [rw' a1 e1 v1 f1, rw' a2 e2 v2 f2, ← sq] at hq
      rw [take_succ_get _ _ (by omega), List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; exact hs.add hq
    · have : v3.val = N I[i.val]! := by rw [f3, e3, ej, hn.at l6 p2, p3]
      rw [core.convert.num.FromI64I32.from_val_eq, this, rw' a4 e4 v4 f4] at hr
      rw [take_succ_get _ _ (by omega), List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; exact ht.add hr
  · rintro it it' ⟨s, t⟩ e hs
    simp only [test.refined_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hs⟩
theorem upTo_spec {ty n W} (w : Slice (Array (IScalar ty) 256#usize)) (hw : Holds n w.val W) (k : Usize) (hk : k.val ≤ n) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice _) w { «end» := k } ⦃ r => Holds k.val r.val W ⦄ := by
  have := hw.1
  step as ⟨r, e, _⟩
  have : r.val = w.val.take k.val := by rw [e]; simp [List.slice]
  rw [this]; exact hw.take hk
theorem from_spec {ty n W} (w : Slice (Array (IScalar ty) 256#usize)) (hw : Holds n w.val W) (k : Usize) (hk : k.val ≤ n) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice _) w { start := k }
      ⦃ r => Holds (n - k.val) r.val fun p => W (256 * k.val + p) ⦄ := by
  have := hw.1
  step as ⟨r, e, _⟩
  rw [e]; exact hw.drop hk
theorem second_spec (h : IsRow x ρ) {z t s Z T S} (hz : Mod z Z) (ht : Mod t T) (hs : Mod s S) :
    test.second x z t s ⦃ (Mod · (ρ.bW * Z + ρ.bA * T + (ρ.bB - ρ.bA : ℕ) * S)) ⦄ := by
  have b := h.sizes.b.2.1
  have ea := h.ba; have eb := h.bb
  unfold test.second
  refine spec_bind (times_mod x.bw hz) fun i m1 => spec_bind (times_mod x.ba ht) fun i1 m2 => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i3, g3⟩
  refine spec_bind (times_mod i3 hs) fun i4 m3 => (spec_ok _).2 ?_
  convert (m1.add m2).add m3 using 1
  rw [g3, h.bw, ea, eb]
theorem weigh_mod (h : IsRow x ρ) {o z t s O Z T S} (ho : Mod o O) (hz : Mod z Z) (ht : Mod t T) (hs : Mod s S) :
    test.weigh x o z t s ⦃ (Mod · (ρ.b1 * O + (ρ.bW * Z + ρ.bA * T + (ρ.bB - ρ.bA : ℕ) * S))) ⦄ := by
  unfold test.weigh
  refine spec_bind (times_mod x.b1 ho) fun i m1 => spec_bind (second_spec h hz ht hs) fun i1 m2 => (spec_ok _).2 ?_
  rw [← h.b1]; exact m1.add m2
end Exact
end Refine.RimeEarned
