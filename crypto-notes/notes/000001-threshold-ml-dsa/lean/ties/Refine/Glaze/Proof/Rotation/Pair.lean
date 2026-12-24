import Refine.Glaze.Proof.Rotation.Quick
/-! # quick::pair -/
noncomputable section
namespace Refine.Glaze.Rotation
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze Classical Finset
open Common (Bytes)
open Mldsa (Gives read)

theorem pair_loop_runs {f i} (d : draw.Draw) (x y : U64) (g : Gives d f (i + 16)) (hx : x.val = number (read f i 8))
    (hy : y.val = number (read f (i + 8) 8)) : Runs (quick.pair_loop d x y) (pair f i) fun r q => Gives r.1 f q.2 ∧
      2 ^ 28 ≤ r.2.1.val ∧ q.1 = box r.2.1.val r.2.2.val := by
  unfold quick.pair_loop pair
  refine Runs.firstKept _ _ _ _ (fun (s : draw.Draw × U64 × U64) j => Gives s.1 f (j + 16) ∧ s.2.1.val = number (read f j 8) ∧
    s.2.2.val = number (read f (j + 8) 8)) _ _ _ ⟨g, hx, hy⟩ ?_
  rintro ⟨d, x, y⟩ j ⟨g, hx, hy⟩
  dsimp only at g hx hy
  rw [(read_take f j).1, (read_take f j).2, ← hx, ← hy]
  unfold quick.pair_loop.body
  step as ⟨k, hk⟩
  have hk' : k.val = 2 ^ 28 := by rw [hk]; simp [U64.size, U64.numBits]
  by_cases c : 2 ^ 28 ≤ x.val
  · rw [if_neg (show ¬ x < k by scalar_tac), spec_ok, if_pos c]
    exact ⟨_, rfl, g, c, rfl⟩
  · rw [if_pos (show x < k by scalar_tac), if_neg c]
    step with u64_spec d g as ⟨x1, d1, hx, g1⟩
    step with u64_spec d1 g1 as ⟨y1, d2, hy, g2⟩
    exact ⟨_, rfl, g2, hx, hy⟩
theorem isqrt_val (x : U128) : core.num.U128.isqrt x ⦃ r => r.val = Nat.sqrt x.val ⦄ := by
  rw [core.num.U128.isqrt, spec_ok]
  show (BitVec.ofNat 128 _).toNat = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ((Nat.sqrt_le_self _).trans_lt x.hBounds)
theorem pair_runs {f i} (d) (h : Gives d f i) :
    Runs (quick.pair d) (pair f i) fun r y => (r.1.1.val, r.1.2.val) = y.1 ∧ Gives r.2 f y.2 := by
  have bits := bits_val
  unfold quick.pair
  refine Runs.step (spec_mono (u64_spec d h) ?_)
  rintro ⟨x, d1⟩ ⟨hx, g1⟩
  refine Runs.step (spec_mono (u64_spec d1 g1) ?_)
  rintro ⟨y, d2⟩ ⟨hy, g2⟩
  rw [← Option.map_id' (x := pair f i)]
  refine Runs.map (pair_loop_runs d2 x y g2 hx hy) ?_
  rintro ⟨d3, x1, y1⟩ ⟨p, j⟩ - ⟨g, c, e⟩
  dsimp only at g c e ⊢
  have x64 : x1.val < 2 ^ 64 := x1.hBounds
  have y64 : y1.val < 2 ^ 64 := y1.hBounds
  obtain ⟨l1, l2⟩ := lnf_range (x := x1.val + 1) (by omega) (by omega)
  obtain ⟨r1, r2⟩ := radius_le c x64
  have er : radius x1.val = Nat.sqrt ((-2 * lnf (x1.val + 1)).toNat * 2 ^ 48) := rfl
  have eb : box x1.val y1.val = (mul (radius x1.val) (cossin (y1.val / 2 ^ 16)).1, mul (radius x1.val) (cossin (y1.val / 2 ^ 16)).2) := rfl
  rw [e, eb]
  clear e eb
  generalize radius x1.val = R at *
  step as ⟨i0, e0⟩
  have e0' : i0.val = x1.val := by
    rw [e0, UScalar.hcast_val_eq]; exact small128 (by rw [abs_lt]; omega)
  step as ⟨i1, e1⟩
  step with ln_spec i1 (x1.val + 1) (by push_cast; omega) (by omega) (by omega) as ⟨l, el⟩
  generalize lnf (x1.val + 1) = L at *
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have e3' : i3.val = y1.val / 2 ^ 16 := by rw [e3, e2, bits, Nat.shiftRight_eq_div_pow]
  step as ⟨v, ev⟩
  have ev' : v.val = (y1.val / 2 ^ 16 : ℕ) := by
    rw [ev, UScalar.hcast_val_eq, e3']; exact small128 (by rw [abs_lt]; omega)
  step as ⟨i4, e4⟩
  step as ⟨q2, eq2⟩
  have eq2' : q2.val = (-2 * L).toNat := by
    rw [eq2, IScalar.hcast_val_eq, e4, el]
    show (_ % 2 ^ 128 : ℤ).toNat = _
    omega
  step as ⟨i5, e5⟩
  have e5' : i5.val = (-2 * L).toNat * 2 ^ 48 := by
    rw [e5, eq2', bits, Nat.shiftLeft_eq, show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits]]
    omega
  step with isqrt_val i5 as ⟨i6, e6⟩
  rw [← e5', ← e6] at er
  step as ⟨r, er1⟩
  have er' : r.val = R := by
    rw [er1, UScalar.hcast_val_eq, ← er]; exact small128 (by rw [abs_lt]; omega)
  step with cos_sin_spec v _ ev' (by omega) as ⟨cs, sn, ecs⟩
  obtain ⟨c1, c2⟩ := cossin_le (y1.val / 2 ^ 16)
  rw [← ecs] at c1 c2 ⊢
  have rr : |r.val| ≤ 2 ^ 52 := by rw [er', abs_le]; omega
  step with qmul_spec r cs (prod_lt rr (c1.trans (by norm_num))) as ⟨i7, e7⟩
  step with qmul_spec r sn (prod_lt rr (c2.trans (by norm_num))) as ⟨i8, e8⟩
  exact ⟨by rw [e7, er'], by rw [e8, er'], g⟩

end Refine.Glaze.Rotation
