import Refine.GlazeLasting.Statement.Group
import Refine.GlazeJoined.Proof.Keys.Load
/-! # The tests on a key in the plain and the tossed form

The proofs are those of Refine.GlazeJoined, where the plain kind serves only to show that the grid has no bits. -/
noncomputable section
namespace Refine.GlazeLasting.Keyed
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset GlazeJoined
open GlazeJoined.Held hiding sized_spec centre_fits_spec tested_spec open_spec
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Glaze (ip_get ip_get! small_iff rounded pairs)
open Glaze.Play.Steps (shape_spec)
open Glaze.Nonce (wideOf restOf KeyIn)
open _root_.Glaze.Game (Starts)
variable {r : rows.Row} {f : rows.Follows}

theorem grid_bits_spec (h : Bare r.form) : grid.bits r ⦃ b => b.val = 0 ⦄ := by
  have := h.1
  unfold grid.bits form.LATE
  rw [if_neg (by scalar_tac)]; simp
theorem scale_spec (h : IsRow r) (p : Bare r.form) : rows.scale r ⦃ d => d.val = scaleOf r ⦄ := by
  have s := (row_sizes h).signers
  unfold rows.scale
  step with Glaze.Wide.scale_spec r.core (by omega) (by omega) as ⟨d, h1, h2⟩
  step with Keyed.grid_bits_spec p as ⟨b, hb⟩
  step as ⟨x, hx⟩
  rw [hx, hb, Int.shiftLeft_zero, scaleOf, ← h1]
  exact Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega)

theorem sized_spec (hr : IsRow r) (hp : Bare r.form) (set : Slice Usize) (id a b c : Usize) (d : I64) (h) {share rest : List Ints} {n : ℕ}
    (ha : a.val = share.length) (hb : b.val = rest.length) (hc : c.val = n) :
    keys.sized r set id (Array.make 3#usize [a, b, c] h) d ⦃ y => y = true ↔ Sized r (nats set.val) id.val share rest n d.val ⦄ := by
  have := polys_le r.core
  have cs : core.slice.Slice.contains core.cmp.PartialEqUsize set id = ok (decide (id ∈ set.val)) := by
    convert contains_eq core.cmp.PartialEqUsize (fun x y => by simp [core.cmp.impls.PartialEqUsize.eq]) set id
  unfold keys.sized
  step as ⟨l, el⟩
  step as ⟨k, ek⟩
  have ep : polys r.core = l.val + k.val := by rw [el, ek]; rfl
  step as ⟨p, e⟩
  rw [cs, bind_tc_ok]
  refine spec_bind (Pₘ := fun y : Bool => y = true ↔ id.val ∈ nats set.val ∧ share.length = polys r.core ∧ rest.length = polys r.core ∧
    n = r.core.n.val ∧ d.val = scaleOf r) ?_ fun f hf => ?_
  · rw [← mem_nats]
    by_cases c1 : id ∈ set.val
    · rw [if_pos (decide_eq_true c1), Glaze.Dealer.usizes_eq, bind_tc_ok]
      simp only [Glaze.Dealer.make_inj, List.cons.injEq, and_true, UScalar.eq_equiv, decide_eq_true_eq, ha, hb, hc, e, ← ep]
      split <;> rename_i c2
      · step with Keyed.scale_spec hr hp as ⟨s, es⟩
        rw [decide_eq_true_iff, IScalar.eq_equiv, es]; tauto
      · exact (spec_ok _).2 ⟨nofun, fun z => absurd ⟨z.2.1, z.2.2.1, z.2.2.2.1⟩ c2⟩
    · rw [if_neg (by simpa using c1)]; exact (spec_ok _).2 ⟨nofun, fun z => absurd z.1 c1⟩
  unfold keys.sized_loop
  refine spec_mono (all_loop _ (fun i => (nats set.val)[i]! < r.core.n.val ∧ (i ≠ 0 → (nats set.val)[i - 1]! < (nats set.val)[i]!)) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' o _ hi e
    have hi : i.val < set.val.length := by simpa using hi
    simp only [keys.sized_loop.body, e, bind_tc_ok]
    step with slice_read set i hi as ⟨x, ex⟩
    have ex : (nats set.val)[i.val]! = x.val := by rw [nats_get _ _ hi, ex]
    refine spec_bind (Pₘ := fun k : Span × Bool => k.1 = it' ∧ (k.2 = true ↔ x.val < r.core.n.val ∧
      (i.val ≠ 0 → (nats set.val)[i.val - 1]! < (nats set.val)[i.val]!))) ?_ ?_
    · split <;> rename_i c
      · exact spec_bind (step_up set i hi) fun k ek => (spec_ok _).2 ⟨rfl, ek.trans (and_iff_right c).symm⟩
      · exact (spec_ok _).2 ⟨rfl, nofun, fun x => absurd x.1 c⟩
    · rintro ⟨_, k⟩ ⟨rfl, ek⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [Bool.and_eq_true, ek, ex]⟩
  · intro it it' o e; simp [keys.sized_loop.body, e]
  · intro y hy
    rw [hy, hf, Sized, rises, each (P := (· < r.core.n.val)), nats_length]
    simp only [Slice.len_val, show (0#usize).val = 0 from rfl, zero_le, true_imp_iff]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, fun i hi => (c i hi).2, fun i hi => (c i hi).1, b⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, d⟩, fun i hi => ⟨c i hi, b i hi⟩⟩⟩
theorem centre_fits_spec (hr : IsRow r) (hp : Bare r.form) (u : Option (Slice Ints)) : keys.centre_fits r u ⦃ b => b = true ↔ CentreFits r (u.map (·.val)) ⦄ := by
  have := polys_le r.core
  have g0 := group_nonneg hr
  obtain ⟨z, ez, z0⟩ := spec_imp_exists (Keyed.grid_bits_spec hp)
  obtain ⟨g, eg, hg⟩ := spec_imp_exists (group_read r)
  unfold keys.centre_fits CentreFits
  step as ⟨l, el⟩
  step as ⟨k, ek⟩
  have ep : polys r.core = l.val + k.val := by rw [el, ek]; rfl
  step as ⟨p, e⟩
  step as ⟨a, ea⟩
  have ea : a.val = 2 ^ 36 := by rw [ea]; simp only [I64.size, I64.numBits]; decide
  step as ⟨m, em⟩
  have nz : ¬ z > 0#u32 := by scalar_tac
  cases u <;> simp only [ez, eg, bind_tc_ok, if_neg nz, Glaze.Dealer.recentred_eq]
  · by_cases c : r.core.t.val < r.core.n.val ∧ 13 ≤ r.core.t.val
    · rw [if_pos (decide_eq_true c), spec_ok, decide_eq_true_iff]
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_iff, Option.not_mem_none, false_imp_iff, implies_true, and_true, c, true_and]
      scalar_tac
    · rw [if_neg (by simpa using c), spec_ok]; simp; omega
  · rename_i u
    simp only [Option.map_some, Option.isSome_some, true_iff, Option.mem_def, Option.some.injEq, forall_eq']
    by_cases c : r.core.t.val < r.core.n.val ∧ 13 ≤ r.core.t.val
    · rw [if_pos (decide_eq_true c)]
      split <;> rename_i c2
      · step as ⟨w, ew⟩
        refine spec_mono (Steers.within_spec u p w m) fun b hb => hb.trans ?_
        rw [and_iff_right c.1, and_iff_right c.2, and_iff_right (show groupSize r = 0 by scalar_tac), e, ← ep]
        exact and_congr_right fun _ => forall₂_congr fun y _ => forall₂_congr fun v _ => by rw [abs_lt]; omega
      · exact (spec_ok _).2 ⟨nofun, fun x => absurd (by have := x.1.2.2; scalar_tac) c2⟩
    · rw [if_neg (by simpa using c)]; exact (spec_ok _).2 ⟨nofun, fun x => absurd ⟨x.1.1, x.1.2.1⟩ c⟩
theorem tested_spec [Ext] {reciprocal root} (ans : Answers reciprocal root) (st : Starts reciprocal root) (hr : IsRow r) (hp : Bare r.form) (hf : Follows r f) (rest) :
    keys.tested r rest ⦃ y => Told (fun T κ => ip T.kappa = κ ∧ Widened r reciprocal root f rest T ∧ Small 15 κ ∧
      KeyIn (par (setOf r.core.format)).l (par (setOf r.core.format)).k (restOf T)) y (passed r f.check rest) ⦄ := by
  have hN := N_val
  obtain ⟨x, ex, -, ec, er⟩ := follows_eq hr hf
  obtain ⟨F, r0, r1⟩ := fine hr hf
  unfold keys.tested passed glaze.key.test
  rw [ex, bind_tc_ok, ec, er]
  step with Keyed.grid_bits_spec hp as ⟨z, z0⟩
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

end Refine.GlazeLasting.Keyed
