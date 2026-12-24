import Refine.NunatakCores.Proof.Layout.Runs.Piece
import Refine.NunatakCores.Proof.Layout.Runs.Index
/-! # Steps 2 and 3, and the carried wires -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
open Refine.SeedEngine.Batch.Build (vec)
variable {p : Profile} {r : Roles} {c c' : circuit.Builder}

theorem signers_len (hr : IsRoles p r) : (listed r.signers.val).length = T p := (listed_length _).trans hr.1.1
theorem listed_lt32 {U j : ℕ} (h : j ∈ listed U) : j < 32 := by simpa using (List.mem_filter.1 h).1
theorem widths_of (hp : Row p) (e : p.form = .Exact) : width p 0 ∈ widths ∧ width p 2 ∈ widths := by
  obtain ⟨-, a, -, b, -⟩ := hp.exact e
  simp only [widths, List.mem_cons, List.not_mem_nil, or_false] at *
  omega

theorem four_runs {lanes : Array Usize 2#usize} {signers : alloc.vec.Vec Usize} {j n : Usize} {v : alloc.vec.Vec Wire} {owner out}
    (hj : signers.val[j.val]? = some owner) (hn : lanes.val[1]? = some n) (hv : v.val.length < 2 ^ 16)
    (e : times 4 (source (own owner.val) .Bit n.val) c = ok (out, c')) :
    layout.masks_loop0_loop0 ⟨0#usize, 4#usize⟩ c lanes signers v j ⦃ d w => d = c' ∧ w.val = v.val ++ out ⦄ := by
  unfold layout.masks_loop0_loop0
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ w, s = (c, w) ∧ w.val = v.val ++ pre) (by simp) ⟨_, rfl, by simp⟩ ?_ ?_
  · rintro i it it' _ pre hk c y d - n ⟨w, rfl, hw⟩ e
    obtain ⟨x, e1, rfl⟩ := call_ok e
    simp only [own, word_of_val] at e1
    simp only [List.length_range] at hk
    have : w.val.length = v.val.length + pre.length := by simp [hw]
    simp only [layout.masks_loop0_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair, vec_at hj, array_at (i := 1#usize) hn, e1]
    step as ⟨w', hw'⟩
    simp [hw', hw]
  · rintro it it' _ n ⟨w, rfl, hw⟩
    simp [layout.masks_loop0_loop0.body, n, hw]

theorem masks_runs (W : Words64) (hp : Row p) (hr : IsRoles p r) (he : p.form = .Exact) {a b : Usize} (ha : a.val < 2 ^ 24) (hb : b.val < 2 ^ 24)
    {x} {lanes : Array Usize 2#usize} (hab : lanes.val = [a, b]) (e : masks p r a.val b.val c = ok (x, c')) :
    layout.masks c p r lanes ⦃ y d => y.1 = x.1 ∧ y.2.val = x.2 ∧ d = c' ⦄ := by
  obtain ⟨w0, w2⟩ := widths_of hp he
  have hT := signers_len hr
  have hf := hp.f_le
  obtain ⟨all, c1, e1, e⟩ := run_bind_ok e
  dsimp only at e
  unfold layout.masks
  step as ⟨signers, hs⟩
  have hl : signers.val.length = T p := by rw [← hT, ← hs]; simp [nats]
  have l0 : layout.masks_loop0 ⟨0#usize, signers.len⟩ c p lanes signers (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      ⦃ y => ∃ u v, y = (c1, p, u, v) ∧ u.val = all.map (·.1) ∧ v.val = all.flatMap (·.2) ⦄ := by
    unfold layout.masks_loop0
    refine sim_mapM stepsSize _ _ _ _ _ e1 (fun pre c s => ∃ u v, s = (c, u, v) ∧ u.val = pre.map (·.1) ∧ v.val = pre.flatMap (·.2) ∧
      v.val.length = 4 * pre.length) (by simp [hl, hT]) ⟨_, _, rfl, rfl, rfl, rfl⟩ ?_ ?_
    · rintro i it it' _ pre hk c y d hi n ⟨u, v, rfl, hu, hv, hv'⟩ e
      obtain ⟨x1, d1, f1, e⟩ := run_bind_ok e
      obtain ⟨x2, d2, f2, e⟩ := run_bind_ok e
      obtain ⟨x3, d3, f3, e⟩ := run_bind_ok e
      obtain ⟨rfl, rfl⟩ := pure_ok e
      obtain ⟨j, hj, ho⟩ := nats_at hs hk
      have hi' : i.val = pre.length := by simpa using hi
      have hu' : u.val.length = pre.length := by simp [hu]
      rw [← ho] at f1 f2 f3
      rw [← hi'] at hj
      obtain ⟨m0, q0, hm0⟩ := spec_imp_exists (mask_at p 0#usize (by simp))
      obtain ⟨m2, q2, hm2⟩ := spec_imp_exists (mask_at p 2#usize (by simp))
      replace hm0 : m0.val = width p 0 := hm0
      replace hm2 : m2.val = width p 2 := hm2
      rw [← hm0] at w0 f1
      rw [← hm2] at w2 f2
      simp only [layout.masks_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair, vec_at hj, q0, q2, two_at hab]
      step with piece_runs W w0 f1 as ⟨y1, g1, hy1, hg1⟩
      subst hg1
      step with piece_runs W w2 f2 as ⟨y2, g2, hy2, hg2⟩
      step as ⟨u', hu''⟩
      subst hg2
      step with four_runs (lanes := lanes) (v := v) hj (by simp [hab]) (by unfold T at *; omega) f3 as ⟨g3, v', hg3, hv''⟩
      have := times_length f3
      rw [hv] at hv'
      simp [hg3, hu'', hu, hy1, hy2, hv'', hv, this] at hv' ⊢
      omega
    · rintro it it' _ n ⟨u, v, rfl, hu, hv, -⟩
      simp only [layout.masks_loop0.body, n, bind_tc_ok]
      exact ⟨_, rfl, _, _, rfl, hu, hv⟩
  refine spec_bind l0 ?_
  rintro _ ⟨u, v, rfl, hu, hv⟩
  simp only [two_at hab, bind_tc_ok]
  step with joint_bits_spec W as ⟨bits, hbits⟩
  have hsmall : bits.val < 2 ^ 28 := by
    obtain ⟨-, -, a1, -, a3⟩ := hp.exact he
    have t1 : Nat.log 2 (width p 1) ≤ 2 := by simp at a1; rcases a1 with e | e | e <;> rw [e] <;> decide +kernel
    have t3 : Nat.log 2 (width p 3) ≤ 2 := by simp at a3; rcases a3 with e | e <;> rw [e] <;> decide +kernel
    have := Nat.mul_le_mul_right a.val t1
    have := Nat.mul_le_mul_right b.val t3
    rw [hbits, jointBits, if_neg (by simp [he])]; omega
  rw [← hbits] at e
  have sp : (seed_engine.roots.SPARES).val = 8 := by simp [seed_engine.roots.SPARES]
  split
  · rw [if_neg (by scalar_tac)] at e
    split
    · rw [if_pos (by scalar_tac)] at e
      obtain ⟨⟨y, here⟩, d1, f1, e2⟩ := run_bind_ok e
      obtain ⟨c3, d2, f2, e3⟩ := run_bind_ok e2
      obtain ⟨rfl, rfl⟩ := get_ok f2
      obtain ⟨sq, d3, f3, e4⟩ := run_bind_ok e3
      rw [pure_bind] at e4
      obtain ⟨rfl, rfl⟩ := pure_ok e4
      obtain ⟨q, f4, rfl⟩ := call_ok f3
      rw [set_of_val] at f4
      obtain ⟨z, f0, h⟩ := map_ok f1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨q1, f5, rfl⟩ := call_ok f0
      step as ⟨k, hk⟩
      obtain rfl : k = word (bits.val + 8) := word_eq (by omega)
      dsimp only at f4
      simp only [f5, bind_tc_ok, product_eq, Std.uncurry_apply_pair, f4]
      exact .ret ⟨by rw [vec_eq' hu], hv, rfl⟩
    · rw [if_neg (by scalar_tac)] at e
      obtain ⟨⟨y, here⟩, d1, f1, e2⟩ := run_bind_ok e
      obtain ⟨c3, d2, f2, e3⟩ := run_bind_ok e2
      obtain ⟨rfl, rfl⟩ := get_ok f2
      obtain ⟨sq, d3, f3, e4⟩ := run_bind_ok e3
      rw [pure_bind] at e4
      obtain ⟨rfl, rfl⟩ := pure_ok e4
      obtain ⟨q, f4, rfl⟩ := call_ok f3
      rw [set_of_val] at f4
      obtain ⟨q1, f5, rfl⟩ := call_ok f1
      step as ⟨k, hk⟩
      obtain rfl : k = word (bits.val + 8) := word_eq (by omega)
      dsimp only at f4
      simp only [f5, bind_tc_ok, product_eq, Std.uncurry_apply_pair, f4]
      exact .ret ⟨by rw [vec_eq' hu], hv, rfl⟩
  · rw [if_pos (by scalar_tac)] at e
    rw [pure_bind] at e
    obtain ⟨rfl, rfl⟩ := pure_ok e
    exact .ret ⟨by rw [vec_eq' hu], hv, rfl⟩

end Refine.NunatakCores.Proof.Lay
