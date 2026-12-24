import Refine.Pingo.Proof.Draws.Latent.Apply
import Refine.Pingo.Proof.Names.Commit
import Refine.Glaze.Proof.Draw.Stream
/-! # The shell, its bounds and the threshold -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace La
open Finset Glaze.Fx Rust.Scalar
open Refine.Pingo.Dr (wv)

theorem below_spec (a b : U64) (ha : a.val < 2 ^ 63) (hb : b.val < 2 ^ 63) :
    latent.below a b ⦃ r => r.val = if a.val < b.val then 2 ^ 64 - 1 else 0 ⦄ := by
  unfold latent.below
  simp only [lift, bind_tc_ok]
  step as ⟨s, hs⟩
  step as ⟨r, hr⟩
  have v : (core.num.U64.wrapping_sub a b).val = (a.val + (2 ^ 64 - b.val)) % 2 ^ 64 := by
    rw [core.num.U64.wrapping_sub_val_eq, Scalar.size_eq]; rfl
  have i : (UScalar.hcast .I64 (core.num.U64.wrapping_sub a b)).val = ((core.num.U64.wrapping_sub a b).val : ℤ).bmod (2 ^ 64) := by
    rw [UScalar.hcast_val_eq]; rfl
  have u : ((IScalar.hcast .U64 s).val : ℤ) = s.val % 2 ^ 64 := by
    rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp [UScalarTy.numBits]))]; rfl
  rw [i, v, Int.shiftRight_eq_div_pow, Int.bmod_def] at hs
  rw [hr]
  split <;> split at hs <;> omega

theorem shell_spec (rank : U64) (h : rank.val < 2 ^ 32) : latent.shell rank ⦃ l => l.val = Scores.shell rank.val ∧ l.val < 16 ⦄ := by
  have S := SHELLS_val
  have st : ∀ j < 16, Scores.start j ≤ 2 ^ 32 := by decide
  unfold latent.shell latent.shell_loop
  have key : loop (fun x : core.ops.range.Range Usize × U64 => latent.shell_loop.body rank x.1 x.2) (⟨1#usize, params.SHELLS⟩, 0#u64) ⦃ l =>
      l.val = #{j ∈ Ico 1 16 | (rank.val : ℤ) < Scores.start j} ⦄ := by
    refine index_loop _ (fun k (l : U64) => 1 ≤ k ∧ l.val = #{j ∈ Ico 1 k | (rank.val : ℤ) < Scores.start j}) _ _ _ _ (by simp [S]) ⟨by simp, by simp⟩ ?_ ?_
    · intro i it it' l hi e ⟨h1, hl⟩
      have le : l.val ≤ i.val := hl ▸ (card_filter_le _ _).trans (by simp)
      simp only [latent.shell_loop.body, e, bind_tc_ok, lift]
      step as ⟨a, ha⟩
      step as ⟨x, hx⟩
      have vx : x.val = Scores.start i.val := by rw [← ha i.val (by omega), hx, getElem!_pos _ _ (by simp; omega)]
      have := st i.val (by omega)
      step with below_spec rank x (by omega) (by omega) as ⟨m, hm⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [core.num.U64.wrapping_add_val_eq, Scalar.size_eq, UScalar.val_and, hm, vx, ← insert_Ico_right_eq_Ico_add_one h1, filter_insert]
      by_cases c : rank.val < Scores.start i.val
      · rw [if_pos c, if_pos (by exact_mod_cast c), card_insert_of_notMem (by simp), ← hl]
        exact Nat.mod_eq_of_lt (by show l.val + 1 < 2 ^ 64; omega)
      · rw [if_neg c, if_neg (by exact_mod_cast c), ← hl]
        exact Nat.mod_eq_of_lt (by show l.val + 0 < 2 ^ 64; omega)
    · intro it it' l e ⟨_, hl⟩
      simp only [latent.shell_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hl, S]⟩
  step with key as ⟨l, hl⟩
  have le : l.val ≤ 15 := hl ▸ (card_filter_le _ _).trans (by simp)
  have c : (UScalar.cast .Usize l).val = l.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt le (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]))
  exact ⟨by rw [c, hl]; rfl, by omega⟩

theorem bounds_spec (l : Usize) (hl : l.val < 16) : latent.bounds l ⦃ a w s =>
    (a.val : ℤ) = lo l.val ∧ (w.val : ℤ) = lo (l.val + 1) - 1 - lo l.val ∧ (s.val : ℤ) = sc l.val ⦄ := by
  have S := SHELLS_val
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := tables l.val hl
  have g1 (j : ℕ) (hj : j < 17) : (latent.STARTS.val[j]'(by simpa using hj)).val = lo j := by
    rw [lo, getElem!_pos _ _ (by simpa [ints] using hj)]; simp [ints]
  have g2 (j : ℕ) (hj : j < 16) : (latent.SCALES.val[j]'(by simpa using hj)).val = sc j := by
    rw [sc, getElem!_pos _ _ (by simpa [ints] using hj)]; simp [ints]
  unfold latent.bounds latent.bounds_loop
  have key : loop (fun x : core.ops.range.Range Usize × I128 × I128 × I128 => latent.bounds_loop.body l x.1 x.2.1 x.2.2.1 x.2.2.2)
      (⟨0#usize, params.SHELLS⟩, 0#i128, 0#i128, 0#i128) ⦃ a b s => a.val = lo l.val ∧ b.val = lo (l.val + 1) - 1 ∧ s.val = sc l.val ⦄ := by
    refine index_loop _ (fun k (x : I128 × I128 × I128) => l.val < k → x.1.val = lo l.val ∧ x.2.1.val = lo (l.val + 1) - 1 ∧ x.2.2.val = sc l.val)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' ⟨a, b, s⟩ hj e hx
      obtain ⟨u1, u2, u3, -⟩ := tables j.val (by omega)
      simp only [latent.bounds_loop.body, e, bind_tc_ok, lift]
      have vx : (UScalar.cast .U64 l ^^^ UScalar.cast .U64 j).val = l.val ^^^ j.val := by
        rw [UScalar.val_xor]; congr 1 <;> scalar_tac
      have lt : l.val ^^^ j.val < 2 ^ 4 := Nat.xor_lt_two_pow (by omega) (by omega)
      step with below_spec _ 1#u64 (by rw [vx]; omega) (by simp) as ⟨m, hm⟩
      have hm : m.val = if l.val = j.val then 2 ^ 64 - 1 else 0 := by
        rw [hm, vx]; exact if_congr (by simp) rfl rfl
      step as ⟨x1, e1⟩
      step with Dr.pick_spec m x1 a _ hm as ⟨a', ha⟩
      step as ⟨j1, ej⟩
      step as ⟨x2, e2⟩
      have v2 : x2.val = lo (j.val + 1) := by rw [e2, ← g1 (j.val + 1) (by omega)]; simp [ej]
      step as ⟨x3, e3⟩
      step with Dr.pick_spec m x3 b _ hm as ⟨b', hb⟩
      step as ⟨x4, e4⟩
      step with Dr.pick_spec m x4 s _ hm as ⟨s', hs⟩
      refine ⟨_, rfl, fun k => ?_⟩
      by_cases c : l.val = j.val
      · simp only [ha, hb, hs, if_pos c]
        exact ⟨by rw [e1, g1 _ (by omega), c], by rw [e3, v2, c], by rw [e4, g2 _ (by omega), c]⟩
      · simp only [ha, hb, hs, if_neg c]
        exact hx (by omega)
    · rintro it it' ⟨a, b, s⟩ e hx
      simp only [latent.bounds_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx (by omega)⟩
  step with key as ⟨a, b, s, ha, hb, hs⟩
  simp only [lift, bind_tc_ok, spec_ok, uncurry'_pair, hcastU, core.num.I128.wrapping_sub_val_eq, ha, hb, hs]
  rw [bmod128 (by rw [abs_lt]; omega)]
  omega

theorem mul_spec (a b : U128) (n : U32) (h1 : 1 ≤ n.val) (h2 : n.val < 128) (h : a.val * b.val / 2 ^ n.val < 2 ^ 128) :
    latent.mul a b n ⦃ r => r.val = a.val * b.val / 2 ^ n.val ⦄ := by
  unfold latent.mul
  step as ⟨hi, lo, e⟩
  step as ⟨k, hk⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have p : 2 ^ 128 = 2 ^ n.val * 2 ^ k.val := by rw [← pow_add]; congr 1; omega
  have q : a.val * b.val / 2 ^ n.val = hi.val * 2 ^ k.val + lo.val / 2 ^ n.val := by
    rw [← e, p, ← mul_assoc, mul_right_comm, add_comm, Nat.add_mul_div_right _ _ (by positivity), add_comm]
  have l : lo.val / 2 ^ n.val < 2 ^ k.val := Nat.div_lt_of_lt_mul (p ▸ lt128 lo)
  rw [UScalar.val_or, hx, hy, q, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits],
    Nat.mod_eq_of_lt (by omega), mul_comm, Nat.two_pow_add_eq_or_of_lt l]
theorem mul_int (a b : U128) (n : U32) (x y : ℤ) (ha : (a.val : ℤ) = x) (hb : (b.val : ℤ) = y) (h1 : 1 ≤ n.val) (h2 : n.val < 128)
    (h : x * y / 2 ^ n.val < 2 ^ 128) : latent.mul a b n ⦃ r => (r.val : ℤ) = x * y / 2 ^ n.val ⦄ := by
  subst ha hb
  exact spec_mono (mul_spec a b n h1 h2 (by exact_mod_cast h)) fun r hr => by rw [hr]; push_cast; rfl

theorem exp_spec : latent.EXP ⦃ a => ∀ k < 29, ((a.val[k]!).val : ℤ) = coefs[k]! ⦄ := by
  have c : ∀ k < 29, coefs[k]! = ((2 ^ 120 / k.factorial : ℕ) : ℤ) := by decide +kernel
  unfold latent.EXP latent.series latent.series_loop
  step as ⟨i, hi⟩
  have vi : i.val = 2 ^ 120 := by rw [hi]; simp [Nat.shiftLeft_eq, U128.size, U128.numBits]
  refine loop.spec_decr_nat (fun x => 29 - x.2.val) (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ 29 ∧ ∀ k < x.2.val, (x.1.val[k]!).val = 2 ^ 120 / k.factorial)
    _ _ _ ?_ ⟨by simp, by simp, fun k hk => by obtain rfl : k = 0 := by simpa using hk
                                               simp [vi]⟩
  rintro ⟨o, k⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold latent.series_loop.body
  split
  · have lt : k.val < 29 := by scalar_tac
    simp only [lift, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    have ck : (UScalar.cast .U128 k).val = k.val := by scalar_tac
    step as ⟨y, hy⟩
    step as ⟨o', ho⟩
    step as ⟨k', hk⟩
    refine ⟨by omega, by omega, fun n hn => ?_, by omega⟩
    rw [ho, set_get _ _ _ _ (by simpa using lt)]
    split
    · subst n
      have := h3 j.val (by omega)
      rw [getElem!_pos _ _ (by simp; omega), ← hx] at this
      rw [hy, this, ck, Nat.div_div_eq_div_mul, show k.val = j.val + 1 by omega, Nat.factorial_succ, mul_comm]
    · exact h3 n (by omega)
  · have : k.val = 29 := by scalar_tac
    exact (spec_ok _).2 fun n hn => by rw [c n hn, h3 n (by omega)]

theorem series_loop (n : Usize) (hn : n.val = 29) (x : U128) (hx : x.val ≤ 2 ^ 120) :
    latent.chance_loop0 ⟨⟨0#usize, n⟩⟩ x 0#u128 ⦃ e => (e.val : ℤ) = horner coefs x.val 120 ∧ e.val < 2 ^ 122 ⦄ := by
  have x1 : (x.val : ℤ) ≤ 2 ^ 120 := by exact_mod_cast hx
  have part (k) (hk : k ≤ 29) : 0 ≤ horner (coefs.drop k) x.val 120 ∧ horner (coefs.drop k) x.val 120 < 2 ^ 122 :=
    (horner_mono (Int.natCast_nonneg _) x1 120 (coefs.drop k) fun a ha => coefs_nonneg a (List.mem_of_mem_drop ha)).imp_right
      (·.trans_lt (part_le k hk))
  unfold latent.chance_loop0
  refine Glaze.Rotation.down_loop _ (fun k (e : U128) => (e.val : ℤ) = horner (coefs.drop k) x.val 120) _ _ _
    (by rw [List.drop_eq_nil_of_le (by rw [coefs_length, hn])]; rfl) ?_ ?_
  · intro k it it' e hk en he
    have hk : k.val < 29 := hn ▸ hk
    obtain ⟨p0, p1⟩ := part (k.val + 1) hk
    obtain ⟨p3, p4⟩ := part k.val hk.le
    have cons : coefs.drop k.val = coefs[k.val]! :: coefs.drop (k.val + 1) := by
      rw [List.drop_eq_getElem_cons (coefs_length ▸ hk), getElem!_pos]
    have s : horner (coefs.drop k.val) x.val 120 = coefs[k.val]! + e.val * x.val / 2 ^ 120 := by rw [cons, he]; rfl
    have b : (e.val : ℤ) * x.val / 2 ^ 120 < 2 ^ 128 := lt_of_le_of_lt (Int.ediv_le_of_le_mul (by positivity)
      (mul_le_mul_of_nonneg_left x1 (Int.natCast_nonneg _))) (he ▸ p1.trans (by norm_num))
    clear part
    simp only [latent.chance_loop0.body, en, bind_tc_ok, lift]
    step with exp_spec as ⟨a, ha⟩
    step as ⟨y, hy⟩
    step with mul_int e x 120#u32 _ _ rfl rfl (by decide) (by decide) b as ⟨m, hm⟩
    refine ⟨_, rfl, ?_⟩
    have vy : (y.val : ℤ) = coefs[k.val]! := by rw [← ha k.val hk, hy, getElem!_pos _ _ (by simpa using hk)]
    have hm : (m.val : ℤ) = e.val * x.val / 2 ^ 120 := hm
    rw [← vy, ← hm] at s
    rw [core.num.U128.wrapping_add_val_eq, size128]
    generalize horner _ _ _ = H at s p4 ⊢
    clear * - s p4
    omega
  · intro it it' e en he
    simp only [latent.chance_loop0.body, en, bind_tc_ok]
    have := (part 0 (by omega)).2
    exact (spec_ok _).2 ⟨_, rfl, he, by rw [← he] at this; exact_mod_cast this⟩

theorem squares_loop (h : U128) (f1 : (h.val : ℤ) ≤ top) :
    latent.chance_loop1 ⟨0#i32, 8#i32⟩ h ⦃ r => (r.val : ℤ) = sq^[8] h.val ∧ r.val < 2 ^ 127 ⦄ := by
  have f0 : (0 : ℤ) ≤ h.val := Int.natCast_nonneg _
  unfold latent.chance_loop1
  refine loop.spec_decr_nat (fun x => (8 - x.1.start.val).toNat)
    (fun x => x.1.end = 8#i32 ∧ ∃ k : ℕ, x.1.start.val = (k : ℤ) ∧ k ≤ 8 ∧ (x.2.val : ℤ) = sq^[k] h.val) _ _ _ ?_ ⟨rfl, 0, rfl, by omega, rfl⟩
  rintro ⟨it, z⟩ ⟨h1, k, h2, h3, h4⟩
  dsimp only at h1 h2 h4 ⊢
  have e8 : it.end.val = 8 := by rw [h1]; rfl
  by_cases c : it.start.val < it.end.val
  · obtain ⟨t, ht, en⟩ := Nm.next_i32 it c
    simp only [latent.chance_loop1.body, en, bind_tc_ok]
    have n : sq^[k + 1] h.val = (z.val : ℤ) * z.val / 2 ^ 120 := by rw [Function.iterate_succ_apply', ← h4, sq, pow_two]
    have b := (sq_iter f0 f1 (k + 1)).2.trans_lt (top_le (k + 1) (by omega))
    step with mul_int z z 120#u32 _ _ rfl rfl (by decide) (by decide) (n ▸ b.trans (by norm_num)) as ⟨z', hz⟩
    clear b
    exact ⟨h1, ⟨k + 1, by push_cast; omega, by omega, hz.trans n.symm⟩, by omega⟩
  · simp only [latent.chance_loop1.body, Nm.end_i32 it c, bind_tc_ok]
    obtain rfl : k = 8 := by omega
    have b := (sq_iter f0 f1 8).2.trans_lt (top_le 8 le_rfl)
    exact ⟨h4, by rw [← h4] at b; exact_mod_cast b⟩

theorem quot_lt {a b : ℤ} {m n k : ℕ} (a0 : 0 ≤ b) (ha : a ≤ 2 ^ m) (hb : b ≤ 2 ^ n) (h : m + n < 128 + k) : a * b / 2 ^ k < 2 ^ 128 :=
  Int.ediv_lt_of_lt_mul (by positivity) ((mul_le_mul ha hb a0 (by positivity)).trans_lt (by
    rw [← pow_add, ← pow_add]; exact pow_lt_pow_right₀ (by norm_num) h))

theorem chance_spec (rho scale : U128) {l : ℕ} (hl : l < 16) (r0 : lo l ≤ rho.val) (r1 : (rho.val : ℤ) ≤ lo (l + 1) - 1) (hs : (scale.val : ℤ) = sc l) :
    latent.chance rho scale ⦃ h => (h.val : ℤ) = thresholdBy (sc l) rho.val ∧ h.val < 2 ^ 127 ⦄ := by
  obtain ⟨-, -, t3, -, t5, -⟩ := tables l hl
  have r2 : (rho.val : ℤ) ≤ 193 * 2 ^ 109 := by omega
  have r3 : (rho.val : ℤ) ≤ 2 ^ 117 := r2.trans (by norm_num)
  obtain ⟨x0, x1, q0, q1⟩ := expo_mem (Int.natCast_nonneg rho.val) r2
  have dn := down_small q0 q1
  obtain ⟨-, f1⟩ := first_le hl r0 r1
  clear q0 q1 r0 r1 r2 t3
  have small : |(rho.val : ℤ)| < 2 ^ 127 := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact r3.trans_lt (by norm_num)
  unfold latent.chance
  simp only [lift, bind_tc_ok, core.num.I128.wrapping_neg, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default]
  step as ⟨c, hc⟩
  have vc : c.val = 5 * 2 ^ 117 := by rw [hc, size128i]; decide
  have vr : (UScalar.hcast .I128 rho).val = rho.val := by rw [hcastI, bmod128 small]
  have vn : (⟨-(UScalar.hcast .I128 rho).bv⟩ : I128).val = -rho.val := by
    show (-(UScalar.hcast .I128 rho).bv).toInt = _
    rw [BitVec.toInt_neg, show (UScalar.hcast .I128 rho).bv.toInt = rho.val from vr]
    exact bmod128 (by rwa [abs_neg])
  step as ⟨w, hw⟩
  have vw : wv w = -(rho.val : ℤ) ^ 2 := by rw [hw, vr, vn]; ring
  step with Dr.down_spec w 114#u32 (by decide) (by decide) (vw ▸ dn) as ⟨d, hd⟩
  step with exp_spec as ⟨a, ha⟩
  have vx : ((IScalar.hcast .U128 (core.num.I128.wrapping_add c d)).val : ℤ) = expo rho.val := by
    have : c.val + d.val = expo rho.val := by rw [vc, hd, vw]; rfl
    rw [hcastU, core.num.I128.wrapping_add_val_eq, this, bmod128 (by rw [abs_of_nonneg x0]; exact x1.trans_lt (by norm_num))]
    exact Int.emod_eq_of_lt x0 (x1.trans_lt (by norm_num))
  generalize IScalar.hcast .U128 (core.num.I128.wrapping_add c d) = x at vx
  step with series_loop a.to_slice.len (by simp) x (by rw [← vx] at x1; exact_mod_cast x1) as ⟨e, he, e2⟩
  rw [vx] at he
  have e3 : (e.val : ℤ) ≤ 2 ^ 122 := by exact_mod_cast e2.le
  step with mul_int scale rho 116#u32 _ _ hs rfl (by decide) (by decide) (quot_lt (Int.natCast_nonneg _) t5.le r3 (by decide)) as ⟨u, hu⟩
  step with mul_int e e 120#u32 _ _ rfl rfl (by decide) (by decide) (quot_lt (Int.natCast_nonneg _) e3 e3 (by decide)) as ⟨v, hv⟩
  have ef : (u.val : ℤ) * v.val / 2 ^ 120 = first (sc l) rho.val (horner coefs (expo rho.val) 120) := by
    rw [hu, hv, ← he, first, pow_two (e.val : ℤ)]
  step with mul_int u v 120#u32 _ _ rfl rfl (by decide) (by decide) (ef ▸ f1.trans_lt ((top_le 0 (by omega)).trans (by norm_num))) as ⟨h, hh⟩
  have hh : (h.val : ℤ) = first (sc l) rho.val (horner coefs (expo rho.val) 120) := hh.trans ef
  rw [threshold_eq, ← hh]
  exact squares_loop h (hh ▸ f1)

theorem number_of_spec {f i} (s) (h : Gives s f i) (n : Usize) (hn : n.val ≤ 16) : latent.number_of s n ⦃ x s' =>
    x.val = number (read f i n.val) ∧ Gives s' f (i + n.val) ⦄ := by
  unfold latent.number_of
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry_apply_pair]
  step as ⟨t, bk, t1, t2, t3⟩
  step with Glaze.fill_spec s t h as ⟨s', y, y1, y2, y3⟩
  have lt : t.length = n.val := by scalar_tac
  rw [lt] at y1 y2 y3
  refine ⟨?_, y3⟩
  rw [u128_from_le, t3, ← y2, ← number_zeros (bytes y.val) (16 - y.val.length)]
  congr 1
  have ly : y.val.length ≤ 16 := by have : y.val.length = n.val := y1; omega
  rw [Array.repeat_val, List.setSlice!, List.take_zero, List.nil_append, List.take_of_length_le (by simpa using ly), bytes_append,
    List.drop_replicate]
  simp [bytes, min_eq_left ly]; exact .inr rfl
end La

end Refine.Pingo
