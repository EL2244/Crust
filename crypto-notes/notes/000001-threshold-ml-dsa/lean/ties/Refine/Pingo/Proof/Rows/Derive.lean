import Refine.Pingo.Proof.Rows.Tables
import Refine.Glaze.Proof.Fixed
/-! # The rows and their numbers -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Rust.Scalar Coin
open Refine.Glaze (rounded mul_div_spec mul_shift_spec)

def ln2w : ℤ := 58966440806378323534486035691038621100
def stepsOf (h : ℤ) : ℤ := 256 * h * 2 ^ 100 / (100 * (ln2w / 2 ^ 26)) + 1
/-- The printed numbers x give the model's row r by the formulas of derive. -/
def Gives' (x : params.Row) (r : Row) : Prop :=
  (x.t.val = r.T ∧ x.n.val = r.N ∧ x.f.val = r.f ∧ x.active.val = r.active ∧ x.dev1.val = r.dev1 ∧ x.dev2.val = r.dev2 ∧ x.chain.val = r.nE) ∧
  (0 ≤ x.b.val ∧ x.b.val ≤ 2000 ∧ 0 ≤ x.level.val ∧ x.level.val ≤ 400 ∧ r.f < r.T ∧ r.T ≤ 17 ∧ r.Bt < 2 ^ 20 ∧ r.v0 < 2 ^ 12 ∧ r.v1 < 2 ^ 12) ∧
  (2 ^ 212 / ln2w * x.b.val / 10000 / 2 ^ 64 = r.Bt ∧ stepsOf x.level.val = r.v0 ∧ stepsOf (x.level.val + 600) = r.v1 ∧
    (r.v0 + r.v1 + 8192) / 512 * 256 = r.far ∧ rounded (r.Bt * r.Bt * ln2w) 100 = r.half ∧ r.half < 2 ^ 70 ∧
    (2 ^ 83 + 226 * r.Bt * 2 ^ 69 / 10000 + 2 ^ 200 / (100000 * (ln2w / 2 ^ 17))) / 2 ^ 20 = r.theta) ∧
  44 ≤ r.extra ∧ r.extra ≤ 60 ∧ (∀ e < r.extra - 44, 10000 * 4 ^ e ≤ 2574 * 2574 * (r.T - 1).choose r.f) ∧
    2574 * 2574 * (r.T - 1).choose r.f < 10000 * 4 ^ (r.extra - 44)
instance (x r) : Decidable (Gives' x r) := by unfold Gives'; infer_instance

theorem shl128 (k : ℕ) (h : k < 127) : ((1 : ℤ) <<< k).bmod I128.size = 2 ^ k := by
  rw [size128i, Int.shiftLeft_eq, one_mul]
  have : (2 : ℤ) ^ k < 2 ^ 127 := pow_lt_pow_right₀ (by norm_num) h
  exact Glaze.Fx.bmod128 (by rw [abs_of_pos (by positivity)]; exact this)
theorem up128 (x : I64) : (IScalar.cast .I128 x).val = x.val := by simp

theorem steps_spec (h : I64) (h0 : 0 ≤ h.val) (h1 : h.val ≤ 1000) : params.steps h ⦃ r => (r.val : ℤ) = stepsOf h.val ⦄ := by
  have hL := LN2_val
  unfold params.steps
  simp only [lift, bind_tc_ok]
  have c := up128 h
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨d, hd⟩
  rw [hL, shr_eq] at hd
  step as ⟨e, he⟩
  have vb : b.val = 2 ^ 100 := hb.trans (shl128 100 (by norm_num))
  have ve : e.val = 100 * (ln2w / 2 ^ 26) := by rw [he, hd]; rfl
  have w : 100 * (ln2w / 2 ^ 26) = 87866843948331957361826353804800 := by decide +kernel
  have t : (a.val * b.val).tdiv e.val = 256 * h.val * 2 ^ 100 / (100 * (ln2w / 2 ^ 26)) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by rw [ha, vb, c]; positivity), ha, vb, ve, c]
  have bd : 0 ≤ 256 * h.val * 2 ^ 100 / (100 * (ln2w / 2 ^ 26)) ∧ 256 * h.val * 2 ^ 100 / (100 * (ln2w / 2 ^ 26)) ≤ 4000 := by
    rw [w]; omega
  step with mul_div_spec a b e (by rw [ve, w]; norm_num) (by rw [t, abs_lt]; omega) as ⟨u, hu⟩
  rw [t] at hu
  rw [← hu] at bd
  step as ⟨v, hv⟩
  rw [IScalar.hcast_val_eq, stepsOf, ← hu, ← hv]
  simp only [UScalarTy.numBits]
  omega

theorem choose_spec (n k : Usize) (hk : k.val ≤ n.val) (hn : n.val ≤ 25) : params.choose n k ⦃ r => r.val = n.val.choose k.val ⦄ := by
  have big := @usize_big
  unfold params.choose params.choose_loop
  refine index_loop _ (fun j (o : Usize) => o.val = n.val.choose j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    simp only [params.choose_loop.body, e, bind_tc_ok]
    have b : n.val.choose i.val ≤ 2 ^ 25 := (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hn)
    step as ⟨a, ha⟩
    have : o.val * a.val ≤ 2 ^ 25 * 25 := Nat.mul_le_mul (ho ▸ b) (by omega)
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨q, hq⟩
    refine ⟨q, rfl, ?_⟩
    rw [hq, hc, ho, ha, hd, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
  · intro it it' o e ho
    simpa [params.choose_loop.body, e] using ho

theorem extra_spec (s : U64) (E : ℕ) (hE : E ≤ 16) (h1 : ∀ e < E, 10000 * 4 ^ e ≤ 2574 * 2574 * s.val) (h2 : 2574 * 2574 * s.val < 10000 * 4 ^ E) :
    params.derive_loop s 0#u32 ⦃ e => e.val = E ⦄ := by
  have p : 4 ^ E ≤ 4 ^ 16 := Nat.pow_le_pow_right (by norm_num) hE
  unfold params.derive_loop
  refine loop.spec_decr_nat (fun e => E - e.val) (fun e => e.val ≤ E) _ _ _ ?_ (by simp)
  intro e he
  unfold params.derive_loop.body
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have p' : 4 ^ e.val ≤ 4 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have vb : b.val = 10000 * 4 ^ e.val := by
    rw [hb, ha, Nat.shiftLeft_eq, pow_mul]
    exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; norm_num at p' ⊢; omega)
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  split
  · step as ⟨k, hk⟩
    have : e.val ≠ E := fun h => by subst h; scalar_tac
    constructor <;> omega
  · simp only [spec_ok]
    by_contra h
    have := h1 e.val (by omega)
    scalar_tac

set_option maxHeartbeats 1000000 in
theorem derive_at (x : params.Row) (r : Row) (h : Gives' x r) : params.derive x ⦃ d => d.row = x ∧ IsRow d r ⦄ := by
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7⟩, ⟨b0, b1, l0, l1, f1, t1, s1, s2, s3⟩, ⟨g1, g2, g3, g4, g5, g5', g6⟩, x1, x2, x3, x4⟩ := h
  have hL : params.LN2_WIDE.val = ln2w := LN2_val
  have w : 2 ^ 212 / ln2w = 111623122224681666408825855 := by decide +kernel
  have w2 : 100000 * (ln2w / 2 ^ 17) = 44987824101545962169255093148070200000 := by decide +kernel
  have := STEP_BITS_val
  unfold params.derive
  simp only [lift, bind_tc_ok]
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  have t0 : (i.val * i1.val).tdiv params.LN2_WIDE.val = 2 ^ 212 / ln2w := by
    rw [ei, e1, hL, shl128 _ (by norm_num), shl128 _ (by norm_num)]; decide +kernel
  step with mul_div_spec i i1 params.LN2_WIDE (by rw [hL]; decide) (by rw [t0, w]; norm_num) as ⟨sc, es⟩
  rw [t0, w] at es
  have c2 := up128 x.b
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have v5 : i5.val = r.Bt := by rw [e5, shr_eq, e4, Int.tdiv_eq_ediv_of_nonneg (by rw [e3, c2, es]; positivity), e3, c2, es, ← g1, w]
  have vb : (IScalar.cast .I64 i5).val = r.Bt := by
    rw [IScalar.cast_val_eq, v5]; simp only [IScalarTy.numBits]; exact Int.bmod_eq_of_le (by norm_num) (by norm_num; omega)
  generalize IScalar.cast .I64 i5 = b at vb ⊢
  have cb := up128 b
  have bb : (r.Bt : ℤ) * r.Bt < 2 ^ 40 := by
    have : r.Bt * r.Bt < 2 ^ 20 * 2 ^ 20 := Nat.mul_lt_mul'' s1 s1
    exact_mod_cast this
  have bb' : (0 : ℤ) ≤ r.Bt * r.Bt := by positivity
  step as ⟨b2, eb2⟩
  rw [cb, vb] at eb2
  step with steps_spec x.level l0 (by omega) as ⟨lo, elo⟩
  step as ⟨i8, e8⟩
  step with steps_spec i8 (by omega) (by omega) as ⟨hi, ehi⟩
  rw [g2] at elo
  rw [e8, g3] at ehi
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  step as ⟨i12, e12⟩
  step as ⟨i13, e13⟩
  step as ⟨i14, e14⟩
  step as ⟨far, efar⟩
  step with mul_shift_spec b2 params.LN2_WIDE 100#u32 (by simp) (by simp) (by rw [eb2, hL]; show |rounded _ 100| < _; rw [g5, abs_lt]; omega) as ⟨half, eh⟩
  step as ⟨i15, e15⟩
  step as ⟨i17, e17⟩
  step as ⟨i18, e18⟩
  rw [shl128 _ (by norm_num)] at e15 e18
  have t1' : (i17.val * i18.val).tdiv 10000 = 226 * r.Bt * 2 ^ 69 / 10000 := by
    rw [e17, e18, cb, vb, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  step with mul_div_spec i17 i18 10000#i128 (by simp) (by show |Int.tdiv _ 10000| < _; rw [t1', abs_lt]; omega) as ⟨i19, e19⟩
  rw [t1'] at e19
  step as ⟨i20, e20⟩
  step as ⟨i21, e21⟩
  step as ⟨i22, e22⟩
  step as ⟨i23, e23⟩
  rw [hL, shr_eq] at e23
  have w3 : ln2w / 2 ^ 17 = 449878241015459621692550931480702 := by omega
  step as ⟨i24, e24⟩
  have t2 : (i21.val * i22.val).tdiv i24.val = 2 ^ 200 / (100000 * (ln2w / 2 ^ 17)) := by
    rw [e21, e22, e24, e23, shl128 _ (by norm_num), shl128 _ (by norm_num)]; decide +kernel
  have w4 : 2 ^ 200 / (100000 * (ln2w / 2 ^ 17)) = 35719399111898133250824 := by decide +kernel
  step with mul_div_spec i21 i22 i24 (by rw [e24, e23]; decide) (by rw [t2, w4]; norm_num) as ⟨i25, e25⟩
  rw [t2] at e25
  step as ⟨i26, e26⟩
  step as ⟨tol, et⟩
  step as ⟨i27, e27⟩
  step with choose_spec i27 x.f (by omega) (by omega) as ⟨i28, e28⟩
  rw [e27, r1, r3] at e28
  step with extra_spec (UScalar.cast .U64 i28) (r.extra - 44) (by omega) (by rwa [usize_cast_u64, e28]) (by rwa [usize_cast_u64, e28]) as ⟨e, ee⟩
  step as ⟨i29, e29⟩
  step as ⟨i30, e30⟩
  refine ⟨r1, r2, r3, r4, r5, r6, r7, vb, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, ?_, by dsimp only; omega⟩
  · rw [eh, eb2, hL]; exact g5
  · rw [et, shr_eq, e26, e20, e15, e19, e25, ← g6]

theorem rows_give : List.Forall₂ (fun x r => Gives' x r ∧ r ∈ rows.take 10) params.ROWS.val (rows.take 10) := by
  unfold params.ROWS; decide +kernel

theorem row_spec (t n a : Usize) : params.row t n a ⦃ r => r = params.ROWS.val.find? fun x => x.t = t ∧ x.n = n ∧ x.active = a ⦄ := by
  unfold params.row params.row_loop
  simp only [lift, bind_tc_ok]
  generalize hR : params.ROWS = R
  have hl : R.val.length = 10 := R.property
  refine span_scan stepsSize _ (fun k => ∀ x ∈ R.val.take k, ¬ (x.t = t ∧ x.n = n ∧ x.active = a)) _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e hk
    have hi : i.val < R.val.length := by simpa using hi
    have ix : Array.index_usize R i = ok R.val[i.val] := by
      obtain ⟨y, e1, e2⟩ := spec_imp_exists (Array.index_usize_spec R i (by simpa using hi)); rw [e1, e2]
    have bd : params.row_loop.body t n a it = if R.val[i.val].t = t then if R.val[i.val].n = n then if R.val[i.val].active = a then
        ok (done (some R.val[i.val])) else ok (cont it') else ok (cont it') else ok (cont it') := by
      simp [params.row_loop.body, e, hR, ix]
    rw [bd]
    have nx : ¬ (R.val[i.val].t = t ∧ R.val[i.val].n = n ∧ R.val[i.val].active = a) →
        ∀ x ∈ R.val.take (i.val + 1), ¬ (x.t = t ∧ x.n = n ∧ x.active = a) := fun h x hx => by
      rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (hk x) fun e => e ▸ h
    split_ifs with c1 c2 c3 <;> simp only [spec_ok]
    · refine .inr ⟨_, rfl, ?_⟩
      conv_rhs => rw [← List.take_append_drop i.val R.val, List.drop_eq_getElem_cons hi]
      rw [List.find?_append, List.find?_eq_none.2 (by simpa using hk)]
      simp [c1, c2, c3]
    all_goals exact .inl ⟨trivial, nx (by tauto)⟩
  · intro it it' e hk
    simp only [params.row_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, (List.find?_eq_none.2 fun x hx => ?_).symm⟩
    simpa using hk x (by rw [List.take_of_length_le (by simp [hl])]; exact hx)

theorem derives : Derives :=
  ⟨rows_give.imp fun x r h => spec_mono (derive_at x r h.1) fun _ e => ⟨e.1, e.2, h.2⟩, row_spec,
    by unfold params.ROWS; decide +kernel⟩

end Refine.Pingo
