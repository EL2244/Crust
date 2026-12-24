import Refine.Glaze.Proof.KeyCheck.Model
import Refine.Glaze.Proof.Nonce.Centres
/-! # The exact tests -/
noncomputable section
namespace Refine.Glaze.KeyCheck
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Fips204 (R)
open Mldsa (intProduct par set_get read_spec)
open Nonce (adjoint wideOf get_fin ofFn_get sq_range fits128 wide_val wide_ext mass)

theorem fits64 {x : ℤ} (h : |x| < 2 ^ 63) : I64.min ≤ x ∧ x ≤ I64.max := by
  rw [abs_lt] at h; constructor <;> simp [I64.min, I64.max, I64.numBits] <;> omega
theorem sized_spec (row d rest) : key.sized row d rest ⦃ b => b = true ↔ Sized row d rest ⦄ := by
  unfold key.sized Sized
  have : (par (setOf row.format)).l ≤ 7 ∧ (par (setOf row.format)).k ≤ 8 := by cases row.format <;> decide
  step as ⟨l, hl⟩
  step as ⟨k, hk⟩
  step as ⟨n, hn⟩
  have e : params.Format.Insts.CoreCmpPartialEqFormat.eq row.format d.format = ok (decide (row.format = d.format)) := by
    cases row.format <;> cases d.format <;> simp [params.Format.Insts.CoreCmpPartialEqFormat.eq, read_discriminant, params.Format.read_discriminant]
  split
  · rename_i c
    have c : rest.x.length = _ := (congrArg UScalar.val c).trans hn
    rw [e, bind_tc_ok, ← hl, ← hk]
    split <;> simp_all
  · rename_i c
    refine (spec_ok _).2 ⟨nofun, fun h => (c (UScalar.eq_of_val_eq ?_)).elim⟩
    rw [hn, hl, hk, ← h.1]; simp

theorem self_adjoint_spec (h : Std.Array I64 128#usize) (hb : ∀ v ∈ ints h.val, |v| < 2 ^ 62) :
    key.self_adjoint h ⦃ r => ip r = selfAdjoint (ints h.val) ⦄ := by
  have hN := N_val
  have get (t : ℕ) (ht : t < 128) : (ints h.val)[t]! = (h.val[t]!).val := by
    rw [getElem!_pos _ t (by simpa using ht), getElem!_pos h.val t (by simpa using ht)]; simp [ints]
  unfold key.self_adjoint
  step with read_spec h 0#usize (by decide) as ⟨x, ex⟩
  step as ⟨a, ea⟩
  step as ⟨n, en⟩
  have en : n.val = 128 := by rw [en, hN]
  unfold key.self_adjoint_loop
  refine index_loop _ (fun t (y : Ints) => 1 ≤ t ∧ ∀ j < 256, (y.val[j]!).val =
    if j < t then (h.val[j]!).val else if 256 - t < j then -(h.val[256 - j]!).val else 0) _ _ _ _ (by simp [en]) ⟨le_rfl, ?_⟩ ?_ ?_
  · intro j hj
    rw [ea, set_get _ _ _ _ (by decide), ex]
    by_cases c : j = 0
    · subst c; simp
    · rw [if_neg (by simpa using c), repeat_get _ _ _ (by simpa using hj), if_neg (by simp; omega), if_neg (by simp; omega)]; rfl
  · rintro t it it' y ht e ⟨t1, hy⟩
    have ht : t.val < 128 := en ▸ ht
    simp only [key.self_adjoint_loop.body, e, bind_tc_ok]
    step with read_spec h t ht as ⟨u, eu⟩
    step as ⟨y1, e1⟩
    step with read_spec h t ht as ⟨w, ew⟩
    step as ⟨p, ep⟩
    have := hb (h.val[t.val]!).val (by rw [← get _ ht, getElem!_pos _ _ (by simpa using ht)]; exact List.getElem_mem _)
    rw [← ew, abs_lt] at this
    step as ⟨v, ev⟩
    step as ⟨z, ez⟩
    refine ⟨_, rfl, by omega, fun j hj => ?_⟩
    rw [ez, set_get _ _ _ _ (by simp; omega), e1, set_get _ _ _ _ (by simp; omega)]
    by_cases c : j = p.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), ev, ew, show 256 - j = t.val by omega]
    · rw [if_neg c]
      by_cases c' : j = t.val
      · rw [if_pos c', if_pos (by omega), eu, c']
      · rw [if_neg c', hy j hj]
        split_ifs <;> first | rfl | omega
  · rintro it it' y e ⟨-, hy⟩
    simp only [key.self_adjoint_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨y, rfl, ip_ext fun j hj => ?_⟩
    rw [hy j hj, en, selfAdjoint, Vector.getElem_ofFn]
    dsimp only
    split_ifs <;> first | omega | rfl | rw [get _ (by omega)]

theorem const {x : Result I64} {c : I64} (h : x ⦃ r => r.val = c.val ⦄) : x = ok c := by
  obtain ⟨r, e, h⟩ := spec_imp_exists h
  rw [e, IScalar.eq_of_val_eq h]
theorem tau_spec (f : params.Format) : params.Format.tau f ⦃ r => r.val = (par (setOf f)).tau ∧ r.val ≤ 60 ⦄ := by
  cases f <;> (unfold params.Format.tau params.Format.set; simp only [bind_tc_ok]; step as ⟨p, hp⟩; rw [hp.tau]; decide)
theorem spread_spec (f : params.Format) :
    params.Format.spread_hundredths f ⦃ r => r.val = Steering.spreadOf f ∧ 0 ≤ r.val ∧ r.val < 2 ^ 13 ⦄ := by
  cases f <;> exact (spec_ok _).2 (by decide)
theorem tau_cast (t : Usize) (h : t.val ≤ 60) : (UScalar.hcast IScalarTy.I64 t).val = t.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
theorem wide (x : I64) : (IScalar.cast IScalarTy.I128 x).val = x.val := by scalar_tac
theorem K1.le {κ : Ints} (h : K1 (ip κ)) (j : ℕ) (hj : j < 256) : |(κ.val[j]!).val| ≤ 2 ^ 15 := by
  by_cases c : j = 0
  · subst c; rw [← ip_get κ 0 hj]; exact h.1.trans (by norm_num)
  · rw [← ip_get κ j hj]; exact (h.2 ⟨j, hj⟩ fun e => c (congrArg Fin.val e)).trans (by norm_num)
theorem sq_bound {x B : ℤ} (h : |x| ≤ B) : 0 ≤ x * x ∧ x * x ≤ B * B :=
  ⟨mul_self_nonneg x, by rw [← abs_mul_abs_self]; exact mul_self_le_mul_self (abs_nonneg x) h⟩

theorem over_pad_spec (d : params.Derived) (hd : RowIn d) (κ : Ints) (h : K1 (ip κ)) :
    key.over_pad d κ ⦃ b => b = true ↔ ¬ K3 (rowOf d) (ip κ) ⦄ := by
  have hN := N_val
  unfold key.over_pad
  step with tau_spec d.format as ⟨t, et, tl⟩
  have t' := tau_cast t tl
  simp only [lift, bind_tc_ok]
  generalize UScalar.hcast IScalarTy.I64 t = T at t' ⊢
  step with spread_spec d.format as ⟨s, es, s0, s1⟩
  have first : key.over_pad_loop0 ⟨0#usize, ring.N⟩ κ 0#i64 ⦃ m => m.val = Glaze.sq (ip κ).toList ∧ 0 ≤ m.val ∧ m.val ≤ 2 ^ 38 ⦄ := by
    unfold key.over_pad_loop0
    refine index_loop _ (fun k (m : I64) => m.val = ∑ j ∈ range k, (κ.val[j]!).val ^ 2 ∧ 0 ≤ m.val ∧ m.val ≤ k * 2 ^ 30)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' m hi e ⟨h1, h2, h3⟩
      have hi : i.val < 256 := hN ▸ hi
      simp only [key.over_pad_loop0.body, e, bind_tc_ok]
      step with read_spec κ i hi as ⟨x, ex⟩
      step with read_spec κ i hi as ⟨y, ey⟩
      obtain rfl : x = y := ex.trans ey.symm
      have := sq_bound (ex ▸ h.le _ hi)
      step as ⟨z, ez⟩
      step as ⟨m', em⟩
      exact ⟨_, rfl, by rw [sum_range_succ, em, h1, ez, ← ex, _root_.sq], by omega, by push_cast; omega⟩
    · rintro it it' m e ⟨h1, h2, h3⟩
      simp only [key.over_pad_loop0.body, e, bind_tc_ok]
      rw [hN] at h1 h3
      refine (spec_ok _).2 ⟨_, rfl, h1.trans ?_, h2, by omega⟩
      rw [sq_range]
      exact sum_congr rfl fun j hj => by rw [ip_get! _ _ (mem_range.1 hj)]
  step with first as ⟨m, em, m0, m1⟩
  have ms (k : ℕ) (hk : k < 256) : mass (ip κ) (ip κ) k ≤ 2 ^ 38 := by
    have := Nonce.mass_le (a := ip κ) (b := ip κ) (s := 1) k hk m0 (by rw [← em]; ring_nf; rfl)
    omega
  step with Nonce.mul_ints_spec κ κ (fun k hk => (ms k hk).trans_lt (by norm_num)) as ⟨p, ep⟩
  have pb (k : ℕ) (hk : k < 256) : |(p.val[k]!).val| ≤ 2 ^ 38 := by
    rw [← wide_val p k hk, ep]; exact (Nonce.product_le _ _ k hk).trans (ms k hk)
  have m' := wide m
  generalize IScalar.cast IScalarTy.I128 m = M at m' ⊢
  have := sq_bound (x := M.val) (B := 2 ^ 38) (by rw [m', abs_le]; omega)
  step as ⟨mm, emm⟩
  step as ⟨v, ev⟩
  have second : key.over_pad_loop1 ⟨0#usize, ring.N⟩ p v ⦃ w =>
      w.val = Glaze.sq (wideOf p).toList + v.val ∧ v.val ≤ w.val ∧ w.val ≤ 2 ^ 84 ⦄ := by
    unfold key.over_pad_loop1
    refine index_loop _ (fun k (w : I128) => w.val = ∑ j ∈ range k, (p.val[j]!).val ^ 2 + v.val ∧ v.val ≤ w.val ∧ w.val ≤ k * 2 ^ 76)
      _ _ _ _ (by simp) ⟨by simp, le_rfl, by simp; omega⟩ ?_ ?_
    · rintro i it it' w hi e ⟨h1, h2, h3⟩
      have hi : i.val < 256 := hN ▸ hi
      simp only [key.over_pad_loop1.body, e, bind_tc_ok, lift]
      step with read_spec p i hi as ⟨x, ex⟩
      step with read_spec p i hi as ⟨y, ey⟩
      obtain rfl : x = y := ex.trans ey.symm
      have b := ex ▸ pb _ hi
      have c : (IScalar.cast IScalarTy.I128 (IScalar.cast IScalarTy.I64 x)).val = x.val := by
        rw [wide, IScalar.cast_val_eq]
        rw [abs_le] at b
        exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
      generalize IScalar.cast IScalarTy.I128 (IScalar.cast IScalarTy.I64 x) = u at c ⊢
      have := sq_bound (c ▸ b)
      step as ⟨z, ez⟩
      step as ⟨w', ew⟩
      exact ⟨_, rfl, by rw [sum_range_succ, ew, h1, ez, c, ← ex, _root_.sq]; ring, by omega, by push_cast; omega⟩
    · rintro it it' w e ⟨h1, h2, h3⟩
      simp only [key.over_pad_loop1.body, e, bind_tc_ok]
      rw [hN] at h1 h3
      refine (spec_ok _).2 ⟨_, rfl, h1.trans ?_, h2, by omega⟩
      rw [sq_range]
      exact congrArg (· + v.val) (sum_congr rfl fun j hj => by rw [wide_val _ _ (mem_range.1 hj)])
  step with second as ⟨w, ew, w0, w1⟩
  have := sq_bound (x := d.b.val) (B := 2 ^ 16) (by have := hd.1; have := hd.2.1; rw [abs_le]; omega)
  step as ⟨bb, ebb⟩
  have : 0 ≤ T.val * m.val ∧ T.val * m.val ≤ 60 * 2 ^ 38 := ⟨mul_nonneg (by omega) m0, mul_le_mul (by omega) m1 m0 (by norm_num)⟩
  step as ⟨tm, etm⟩
  step as ⟨r, er⟩
  step as ⟨room, eroom⟩
  have := sq_bound (x := s.val) (B := 2 ^ 13) (by rw [abs_le]; omega)
  step as ⟨ss, ess⟩
  have s' := wide ss
  generalize IScalar.cast IScalarTy.I128 ss = SS at s' ⊢
  step with times_spec SS w (by
    rw [abs_mul]
    exact (mul_le_mul (b := 2 ^ 26) (d := 2 ^ 84) (by rw [abs_le]; omega) (by rw [abs_le]; omega) (abs_nonneg _) (by norm_num)).trans_lt
      (by norm_num)) as ⟨x, ex⟩
  have r' := wide room
  generalize IScalar.cast IScalarTy.I128 room = RR at r' ⊢
  have := sq_bound (x := RR.val) (B := 2 ^ 52) (by rw [abs_le]; omega)
  step as ⟨y, ey⟩
  have a : (rowOf d).b ^ 2 - (rowOf d).tau * Glaze.sq (ip κ).toList = r.val := by
    rw [er, ebb, etm, t', et, em, _root_.sq]; rfl
  have b : (rowOf d).spread ^ 2 * (Glaze.sq (intProduct (ip κ) (ip κ)).toList - Glaze.sq (ip κ).toList ^ 2) = x.val := by
    rw [ex, s', ess, es, ew, ev, emm, m', em, ep, _root_.sq, _root_.sq, sub_eq_add_neg]; rfl
  simp only [K3]
  rw [a, b, _root_.sq, ← eroom, ← r', ← ey]
  simp
  scalar_tac

theorem sqrt_spec (x : I128) (h : 0 ≤ x.val) : fixed.sqrt x ⦃ r => r.val = Nat.sqrt (x.val * 2 ^ 64).toNat ∧ r.val ≤ 2 ^ 96 ⦄ := by
  unfold fixed.sqrt
  have c := Fx.hcastU x
  have b := Fx.bnd x
  rw [Int.emod_eq_of_lt h (by omega)] at c
  simp only [lift, bind_tc_ok]
  generalize IScalar.hcast UScalarTy.U128 x = m at c ⊢
  step as ⟨hi, ehi⟩
  step as ⟨lo, elo⟩
  step as ⟨r, er⟩
  have e : hi.val * 2 ^ 128 + lo.val = (x.val * 2 ^ 64).toNat := by
    rw [ehi, elo, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits]]
    omega
  have le : r.val ≤ 2 ^ 96 := by rw [er, e]; exact (Nat.sqrt_lt'.2 (by omega)).le
  rw [Fx.hcastI, Fx.bmod128 (by rw [abs_lt]; omega), ← e, ← er]
  exact ⟨rfl, by exact_mod_cast le⟩
theorem one_spec : fixed.ONE ⦃ r => r.val = 2 ^ 64 ⦄ := by
  unfold fixed.ONE
  have : fixed.FRAC.val = 64 := by simp [fixed.FRAC]
  exact spec_mono (Nonce.shl_spec _ _ (by omega) (by rw [this]; decide)) fun r e => by rw [e, this]; decide

end Refine.Glaze.KeyCheck
