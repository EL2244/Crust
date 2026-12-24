import Refine.GlazeJoined.Proof.Keys.Starts
import Refine.GlazeJoined.Proof.Keys.Check
/-! # design and tested -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Glaze (ip_get ip_get! small_iff rounded pairs)
open Glaze.Nonce (wideOf restOf KeyIn)
open Glaze.Play.Steps (shape_spec)
open _root_.Glaze.Game (Starts)
variable {r : rows.Row} {f : rows.Follows}

theorem narrow {κ : Ints} (h : Small 15 (ip κ)) {n : Usize} (hn : n.val = 128) {y : Std.Array I32 128#usize}
    (e : ∀ j, 0 ≤ j → j < n.val → (y.val[j]!).val = (κ.val[j]!).val) : ints y.val = (ip κ).toList.take 128 :=
  List.ext_getElem (by simp) fun t h1 h2 => by
    have ht : t < 128 := by simpa using h1
    rw [List.getElem_take, Vector.getElem_toList, ip_get, ← e t (Nat.zero_le _) (hn ▸ ht), getElem!_pos _ t (by simpa using ht)]; simp [ints]
theorem down32 {κ : Ints} (h : Small 15 (ip κ)) (j : ℕ) (hj : j < 256) : (IScalar.cast .I32 κ.val[j]!).val = (κ.val[j]!).val := by
  have := small_iff.1 h j hj
  rw [ip_get, abs_lt] at this
  generalize κ.val[j]! = x at *
  rw [IScalar.cast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
theorem design_spec [Ext] (hr : IsRow r) (hp : Plain r.form) (hf : Follows r f) (rest) :
    keys.design r rest ⦃ y => Told (fun a κ => ints a.val = κ.toList.take 128) y (passed r f.check rest) ⦄ := by
  have hN := N_val
  obtain ⟨x, ex, -, ec, -⟩ := follows_eq hr hf
  unfold keys.design passed
  rw [ex, bind_tc_ok, ec]
  step with verdict_spec hr hp hf rest as ⟨y, ey⟩
  obtain κ | e := y <;> rcases hv : verdict f.check rest with e' | z <;> rw [hv] at ey <;>
    simp only [Told, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, zeroize.Zeroizing.new] at ey ⊢
  · obtain ⟨p1, p2, p3, p4⟩ := passes hr hf hv
    rw [← ey] at p4
    step with thin_spec hr rest p1 p2 p3 as ⟨b, hb⟩
    split <;> rename_i c
    · simp [Bind.bind, Except.bind, hb.1 c]
    step as ⟨n, en⟩
    have en : n.val = 128 := by rw [en, hN]
    unfold keys.design_loop
    refine spec_bind (fill_loop _ (fun j (v : I32) => v.val = (κ.val[j]!).val) _ _ _ (by simp) (by simp [en]) ?_ ?_) fun a ha => ?_
    · intro t it it' y _ ht e _ _
      simp only [keys.design_loop.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step with read_spec κ t (show _ < 256 by omega) as ⟨v, ev⟩
      step as ⟨y', ey⟩
      exact ⟨IScalar.cast .I32 v, by rw [ev]; exact down32 p4 t (by omega), by rw [ey]⟩
    · intro it it' y e; simp [keys.design_loop.body, e]
    · simp only [spec_ok, Bind.bind, Except.bind, if_neg (mt hb.2 c), pure, Except.pure, ← ey]
      exact narrow p4 en ha.1
  · simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, Bind.bind, Except.bind, ey]
theorem widen {l k} {t : Glaze.Nonce.Rest} (h : KeyIn l k t) (u : R) (hu : t.scale ^ 2 * Glaze.sq u.toList ≤ (2 ^ 107) ^ 2) : KeyIn l k { t with inverse := u } :=
  ⟨h.length, h.scale, h.fits, h.variances, h.rest, h.load, hu, h.phi, h.wide⟩
theorem tested_spec [Ext] {reciprocal root} (ans : Answers reciprocal root) (st : Starts reciprocal root) (hr : IsRow r) (hp : Plain r.form) (hf : Follows r f) (rest) :
    keys.tested r rest ⦃ y => Told (fun T κ => ip T.kappa = κ ∧ Widened r reciprocal root f rest T ∧ Small 15 κ ∧
      KeyIn (par (setOf r.core.format)).l (par (setOf r.core.format)).k (restOf T)) y (passed r f.check rest) ⦄ := by
  have hN := N_val
  obtain ⟨x, ex, -, ec, er⟩ := follows_eq hr hf
  obtain ⟨F, r0, r1⟩ := fine hr hf
  unfold keys.tested passed glaze.key.test
  rw [ex, bind_tc_ok, ec, er]
  step with grid_bits_spec hp as ⟨z, z0⟩
  rw [if_neg (by scalar_tac)]
  step with fit_spec hr hf rest as ⟨y, ey⟩
  obtain ⟨κ, g⟩ | e := y <;> simp only [Glaze.Listed.told] at ey <;> simp only [← ey, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_assoc,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  swap
  · simp [Told, Bind.bind, Except.bind]
  obtain ⟨p1, p2, p3, p4⟩ := passes hr hf ey.symm
  step with shape_spec r.core ans st F ey.symm as ⟨T, sh, ki, inv⟩
  obtain ⟨e1, e2, -⟩ := sh.copied
  subst e1
  step with thin_spec hr T.rest p1 p2 p3 as ⟨b, hb⟩
  split <;> rename_i c
  · simp [Told, Bind.bind, Except.bind, hb.1 c]
  have one (j : ℕ) (hj : j < 256) : (T.inverse.val[j]!).val ^ 2 ≤ Glaze.sq (wideOf T.inverse).toList := by
    rw [Glaze.Nonce.sq_range, ← Glaze.Nonce.wide_val _ j hj]
    exact single_le_sum (f := fun e => (wideOf T.inverse)[e]! ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hj)
  have near (v : ℤ) : 2 ^ 6 * |rounded (v * f.root.val) 96| ≤ 65 * |v| + 2 ^ 5 := by
    have a := abs_le.1 (Glaze.rounded_near (v * f.root.val) 96 (by norm_num))
    have b : |v * f.root.val| ≤ |v| * (2 ^ 96 + 2 ^ 90) := by rw [abs_mul, abs_of_nonneg r0]; exact mul_le_mul_of_nonneg_left r1 (abs_nonneg _)
    have b := abs_le.1 b
    rcases abs_cases (rounded (v * f.root.val) 96) with c | c <;> omega
  unfold keys.tested_loop1
  refine spec_bind (fill_loop _ (fun j (v : I128) => v.val = rounded ((T.inverse.val[j]!).val * f.root.val) 96) _ _ _ (by simp) (by simp [hN]) ?_ ?_) fun a ha => ?_
  · intro t it it' y _ ht e _ same
    have ht : t.val < 256 := hN ▸ ht
    simp only [keys.tested_loop1.body, e, bind_tc_ok]
    step with read_spec y t ht as ⟨v, ev⟩
    rw [same _ (.inr le_rfl)] at ev
    have : |v.val| ≤ 1025 * 2 ^ 96 := abs_le_of_sq_le_sq (by
      have := one t ht; have := Glaze.Nonce.sq_nonneg' (wideOf T.inverse); rw [ev]; nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ p2.1 (n := 2)) this]) (by positivity)
    step with Glaze.mul_shift_spec v f.root 96#u32 (by decide) (by decide) (by have := near v.val; change |rounded _ 96| < _; omega) as ⟨w, ew⟩
    step as ⟨y', ey⟩
    exact ⟨w, by rw [ew, ev], by rw [ey]⟩
  · intro it it' y e; simp [keys.tested_loop1.body, e]
  have wide : wideOf a = (wideOf T.inverse).map fun v => rounded (v * f.root.val) 96 := Vector.ext fun j hj => by
    simp only [wideOf, Vector.getElem_map, Vector.getElem_ofFn]; exact ha.1 j (Nat.zero_le _) (hN ▸ hj)
  simp only [spec_ok, Told, Bind.bind, Except.bind, if_neg (mt hb.2 c), pure, Except.pure]
  rw [hf.check.1.1] at ki
  refine ⟨by rw [e2], ⟨T, e2 ▸ sh, rfl, wide⟩, p4, widen ki (wideOf a) ?_⟩
  show T.rest.scale.val ^ 2 * Glaze.sq (wideOf a).toList ≤ _
  have : 2 ^ 12 * Glaze.sq (wideOf a).toList ≤ 2 * 65 ^ 2 * Glaze.sq (wideOf T.inverse).toList + 256 * 2 ^ 11 := by
    rw [Glaze.Nonce.sq_range, Glaze.Nonce.sq_range, mul_sum, mul_sum, show (256 * 2 ^ 11 : ℤ) = ∑ _ ∈ range 256, 2 ^ 11 by simp, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have hj := mem_range.1 hj
    rw [wide, getElem!_pos _ j hj, getElem!_pos _ j hj, Vector.getElem_map, ← sq_abs (rounded _ _), ← sq_abs (wideOf T.inverse)[j]]
    have a := near (wideOf T.inverse)[j]
    nlinarith [abs_nonneg (rounded ((wideOf T.inverse)[j] * f.root.val) 96), abs_nonneg (wideOf T.inverse)[j], sq_nonneg (65 * |(wideOf T.inverse)[j]| - 2 ^ 5)]
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg T.rest.scale.val), pow_le_pow_left₀ (by omega) p2.2 2]
theorem checks : Checks := @fun _ _ _ rest _ hr hp hf => ⟨design_spec hr hp hf rest, spec_mono (tested_spec answers starts hr hp hf rest) fun y h => by
  revert h; cases y <;> cases passed _ _ _ <;> simp only [Told] <;> tauto⟩

end Refine.GlazeJoined.Held
