import Refine.RimeWider.Core.Statement
import Refine.RimeWider.Core.Proof.Near
import Refine.RimeWider.Proof.Test.Short
import CorrelatedParts.Proof.Tables.Whole
import CorrelatedParts.Proof.Costs
/-! # The table of 64 bits as a rule, beside the table of its halves, and the test on integers -/
noncomputable section
namespace Refine.RampCore.Proof
open Classical Common Real MeasureTheory MomentMatching
open Finset hiding image
open Refine.RimeWider (Row nine KeyCheck Accepts)
open scoped ENNReal
open AllLive (Filter shift wt V₀ εs)
open AllLive.Proof (signed_sq_le unif_decide)
open AllLive.Witness (idx idx_mono rule W_idx edge)
open RoomLocal (ς)
open RoomLocal.Proof (ς_pos ς_sq)
open RoomLocal.Tables.Proof (Base Shape env)
open CorrelatedParts.Tables (Fit D0_mem)

/-- The check of tables runs on `β`, which has the numbers of the row `ρ` and the halves of its entries. -/
structure Link (ρ : Row) (β : Base) (b d : ℕ) (tab : List ℕ) : Prop where
  test : ρ.test = .matched b d β.m tab
  V : β.V = ρ.V
  half : β.tab = tab.map (· / 2)
  B : b * 10 ^ 4 = β.bnd * d
  pos : 0 < d ∧ 0 < ρ.D
  big : ∀ x ∈ tab, x = 0 ∨ 2 ^ 62 ≤ x
def full (β : Base) (tab : List ℕ) : Rule :=
  ⟨fun θ => min 1 ((tab.getD (idx β.row θ) 0 : ℕ) / 2 ^ 64),
    (measurable_of_countable fun n => min 1 (((tab.getD n 0 : ℕ) : ℝ) / 2 ^ 64)).comp idx_mono.measurable,
    fun _ => ⟨le_min zero_le_one (by positivity), min_le_left ..⟩⟩
variable {ρ : Row} {β : Base} {b d R : ℕ} {tab : List ℕ} (l : Link ρ β b d tab) (h : Fit β R)
include l h
theorem halves (θ : ℝ) : β.row.W θ ≤ (full β tab).ψ θ ∧ (full β tab).ψ θ ≤ (1 + 1 / 2 ^ 62) * β.row.W θ ∧
    (full β tab).ψ θ ≤ β.row.W θ + 1 / 2 ^ 64 := by
  have w := (AllLive.Witness.W_mem (r := β.row) θ).2
  rw [W_idx, h.toShape.entry_eq] at w ⊢
  simp only [full]
  generalize idx β.row θ = n at *
  have e : β.tab.getD n 0 = tab.getD n 0 / 2 := by
    rw [l.half, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases tab[n]? <;> rfl
  have k : tab.getD n 0 = 0 ∨ 2 ^ 62 ≤ tab.getD n 0 := by
    rw [List.getD_eq_getElem?_getD]
    cases c : tab[n]? with
    | none => exact .inl rfl
    | some x => exact l.big x (List.mem_of_getElem? c)
  rw [e] at w ⊢
  generalize tab.getD n 0 = x at *
  have a : ((2 * (x / 2) : ℕ) : ℝ) ≤ x := by exact_mod_cast Nat.mul_div_le x 2
  have c : (x : ℝ) ≤ (2 * (x / 2) + 1 : ℕ) := by exact_mod_cast (by omega : x ≤ 2 * (x / 2) + 1)
  have g : x = 0 ∨ ((2 ^ 61 : ℕ) : ℝ) ≤ (x / 2 : ℕ) := k.imp_right fun k => by exact_mod_cast (by omega : 2 ^ 61 ≤ x / 2)
  generalize x / 2 = y at *
  push_cast at a c g
  refine ⟨le_min w (by linarith), (min_le_right ..).trans ?_, (min_le_right ..).trans (by linarith)⟩
  rcases g with rfl | g
  · have : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    push_cast; linarith
  · linarith
/-- The envelopes of the halves, with room for the last bit. -/
def wide : Env (full β tab).ψ (1 / 2 ^ 57) where
  ψp x := min 1 ((env h.toShape).ψp x + 1 / 2 ^ 64)
  ψm := (env h.toShape).ψm
  mp := measurable_const.min ((env h.toShape).mp.add_const _)
  mm := (env h.toShape).mm
  le x y e := ⟨((env h.toShape).le x y e).1.trans (halves l h y).1,
    le_min ((full β tab).mem y).2 ((halves l h y).2.2.trans (add_le_add_left ((env h.toShape).le x y e).2 _))⟩
  bd x := ⟨((env h.toShape).bd x).1, min_le_left ..⟩
omit l h in
theorem bounded {f : ℝ → ℝ} (m : Measurable f) (k : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Integrable f γ1 := Rule.integrable ⟨f, m, k⟩ measurable_id
omit l h in
theorem D0_eq {B η : ℝ} (η0 : 0 ≤ η) (ψ : Rule) (E : Env ψ.ψ η) (p : 0 < pr ψ.ψ) : (∀ x, 0 ≤ E.ψp x ∧ E.ψp x ≤ 1) ∧ (∀ x, 0 ≤ E.ψm x ∧ E.ψm x ≤ 1) ∧
    D0 B ψ E = (pr E.ψp - pr E.ψm) / pr ψ.ψ := by
  have a (x) := E.le x x (by simpa using η0)
  have u (x) : 0 ≤ E.ψp x ∧ E.ψp x ≤ 1 := ⟨(ψ.mem x).1.trans (a x).2, (E.bd x).2⟩
  have v (x) : 0 ≤ E.ψm x ∧ E.ψm x ≤ 1 := ⟨(E.bd x).1, (a x).1.trans (ψ.mem x).2⟩
  refine ⟨u, v, ?_⟩
  rw [D0, integral_sub (Proof.asm_Rf_int p E.mp u) (Proof.asm_Rf_int p E.mm v), Proof.integral_Rf, Proof.integral_Rf, sub_div]; rfl
theorem rate_mem : β.row.p ≤ pr (full β tab).ψ ∧ pr (full β tab).ψ ≤ β.row.p + 1 / 2 ^ 64 := by
  have i := bounded (rule β.row).meas (rule β.row).mem
  have i' := bounded (full β tab).meas (full β tab).mem
  refine ⟨integral_mono i i' fun x => (halves l h x).1, (integral_mono i' (i.add (integrable_const _)) fun x => (halves l h x).2.2).trans_eq ?_⟩
  rw [integral_add' i (integrable_const _), integral_const, probReal_univ, one_smul]; rfl
theorem D0_wide : 0 ≤ D0 β.row.B (full β tab) (wide l h) ∧ D0 β.row.B (full β tab) (wide l h) ≤ 1.75e-17 := by
  obtain ⟨p1, p2⟩ := rate_mem l h
  have p0 := h.p_mem.1
  obtain ⟨u, v, e⟩ := D0_eq (B := β.row.B) (by positivity) (full β tab) (wide l h) (by linarith)
  obtain ⟨u', -, e'⟩ := D0_eq (B := β.row.B) (by positivity) (rule β.row) (env h.toShape) h.p_pos
  have d1 := (D0_mem h).2
  have i := bounded (wide l h).mp u; have i' := bounded (env h.toShape).mp u'
  have a : pr (wide l h).ψp ≤ pr (env h.toShape).ψp + 1 / 2 ^ 64 :=
    (integral_mono i (i'.add (integrable_const _)) fun x => min_le_right ..).trans_eq (by
      rw [integral_add' i' (integrable_const _), integral_const, probReal_univ, one_smul]; rfl)
  have c : pr (wide l h).ψm ≤ pr (wide l h).ψp := integral_mono (bounded (wide l h).mm v) i fun x =>
    ((wide l h).le x x (by simp)).1.trans ((wide l h).le x x (by simp)).2
  rw [e', div_le_iff₀ (show 0 < pr (rule β.row).ψ from h.p_pos)] at d1
  change _ ≤ _ * β.row.p at d1
  rw [e]
  refine ⟨div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).2 ?_⟩
  have : pr (wide l h).ψm = pr (env h.toShape).ψm := rfl
  linarith
theorem bit_le {α : ℝ} (h1 : 2 ≤ α) (h2 : α ≤ 256) : fF α (1 / pr (full β tab).ψ) (D0 β.row.B (full β tab) (wide l h)) εs ≤ 1 / 2 ^ 89 := by
  obtain ⟨d0, d1⟩ := D0_wide l h; obtain ⟨p0, p1⟩ := h.p_mem; obtain ⟨p2, p3⟩ := rate_mem l h
  generalize pr (full β tab).ψ = p at *
  have e : 0 ≤ εs ∧ εs ≤ 1e-30 := by unfold εs; norm_num
  have M : 0.0515 ≤ 1 / p - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]; linarith
  have m : max 1 (1 / (1 / p - 1)) ≤ 20 := max_le (by norm_num) (by rw [div_le_iff₀ (by linarith)]; linarith)
  unfold fF
  set y := D0 β.row.B (full β tab) (wide l h) + 3 * εs
  have ⟨y0, y1⟩ : 0 ≤ y ∧ y ≤ 1.76e-17 := ⟨by simp only [y]; linarith, by simp only [y]; linarith⟩
  have x0 : y * max 1 (1 / (1 / p - 1)) ≤ 1.76e-17 * 20 := mul_le_mul y1 m (zero_le_one.trans (le_max_left ..)) (by norm_num)
  have x1 : α * (y * max 1 (1 / (1 / p - 1))) ≤ 0.001 :=
    (mul_le_mul h2 x0 (mul_nonneg y0 (zero_le_one.trans (le_max_left ..))) (by norm_num)).trans (by norm_num)
  have x2 : exp (α * (y * max 1 (1 / (1 / p - 1)))) ≤ 1.002 := (exp_le_exp.2 x1).trans (by
    have := (abs_le.1 (abs_exp_sub_one_le (x := 0.001) (by norm_num [abs_of_pos]))).2
    norm_num [abs_of_pos] at this ⊢; linarith)
  calc _ ≤ (256 : ℝ) ^ 2 * 1.002 * 1.76e-17 ^ 2 / (2 * 0.0515) := by gcongr
    _ ≤ _ := by norm_num

/-! ## The test on integers -/
omit h in
theorem B_eq : β.row.B = b / d := by
  have := congrArg (Nat.cast (R := ℝ)) l.B
  have d0 : (0 : ℝ) < d := by exact_mod_cast l.pos.1
  push_cast at this
  rw [β.B_eq, div_eq_div_iff (by norm_num) d0.ne']; linarith
omit l in
theorem V_lt : V₀ < β.row.V := h.V.1
theorem V_pos : (0 : ℝ) < ρ.V := by rw [← l.V]; exact_mod_cast (Nat.zero_le _).trans_lt h.V.1
omit l h in
theorem coin_below (t : ℕ) : (unif (Rime.B 8)).map (fun u => decide (Rime.le u < t)) true = .ofReal (min 1 (t / 2 ^ 64)) := by
  have e : #{u : Rime.B 8 | Rime.le u < t} = min (2 ^ 64) t := by
    have : #{u : Rime.B 8 | Rime.le u < t} = #{x : Fin (256 ^ 8) | x.val < t} := by
      refine card_equiv finFunctionFinEquiv fun u => ?_
      simp only [mem_filter, mem_univ, true_and, finFunctionFinEquiv_apply_val]
      rfl
    rw [this, Fin.card_filter_val_lt]; norm_num
  have c : Fintype.card (Rime.B 8) = 2 ^ 64 := by simp [Rime.B]
  refine (unif_decide fun u : Rime.B 8 => Rime.le u < t).trans ?_
  rw [c, e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (2 ^ 64), ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine congrArg _ ?_
  rw [Nat.cast_min, ← min_div_div_right (by positivity), div_self (by positivity)]
  norm_num
omit l h in
theorem num_ofFn (u : Rime.B 8) : RimeWider.num (List.ofFn u) 0 8 = Rime.le u := by
  simp only [RimeWider.num, Rust.number, Fips204.part, List.ofFn_succ, List.ofFn_zero, List.drop, List.take, List.map, Nat.ofDigits, Rime.le, Fin.sum_univ_succ]
  simp; ring
/-- The score of the nonce `y` on the shift `v / D`, with the value `ξ` of a pad of deviation 1. -/
def score (ρ : Row) (B : ℝ) (y v : Pair) (ξ : ℝ) : ℝ :=
  (wt y v / (32 * ρ.V) / ρ.D + √(B ^ 2 - wt v v / (32 * ρ.V) / ρ.D ^ 2) * ξ) / B
theorem short {r : Pair} {o : Out} (hr : KeyCheck ρ r) (hc : Filter (sampleInBall o)) :
    (wt (shift (sampleInBall o) r) (shift (sampleInBall o) r) : ℝ) / (32 * ρ.V) / ρ.D ^ 2 ≤ (1 - V₀ / ρ.V) * β.row.B ^ 2 := by
  have V0 := V_pos l h
  have d0 : (0 : ℝ) < d := by exact_mod_cast l.pos.1
  have D0 : (0 : ℝ) < ρ.D := by exact_mod_cast l.pos.2
  have := (Int.cast_le (R := ℝ)).2 (RimeWider.Proof.short ρ b d β.m tab r o l.test hr hc)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at this
  have e : (1 - V₀ / ρ.V) * ((b : ℝ) / d) ^ 2 * ρ.D ^ 2 * (32 * ρ.V) = 32 * b ^ 2 * (ρ.V - V₀) * ρ.D ^ 2 / d ^ 2 := by field_simp
  rw [B_eq l, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), e, le_div_iff₀ (by positivity)]
  linarith
theorem accepts (y r : Pair) (c : Rime.Challenge) (pad : ℤ) (hv : (wt (shift c r) (shift c r) : ℝ) / (32 * ρ.V) / ρ.D ^ 2 ≤ β.row.B ^ 2) :
    (unif (Rime.B 8)).map (fun u => decide (Accepts ρ y c r pad (List.ofFn u))) true =
      .ofReal ((full β tab).ψ (score ρ β.row.B y (shift c r) (pad / ς))) := by
  set Z : ℝ := 32 * ρ.V with hZ
  have V0 := V_pos l h
  have Z0 : 0 < Z := by positivity
  have d0 : (0 : ℝ) < d := by exact_mod_cast l.pos.1
  have D0 : (0 : ℝ) < ρ.D := by exact_mod_cast l.pos.2
  have B0 := B_eq l
  have b0 : (0 : ℝ) < b := (div_pos_iff_of_pos_right d0).1 (B0 ▸ h.B_mem.1)
  have m0 : (0 : ℝ) < β.m := by exact_mod_cast (by rcases h.m with e | e <;> omega : 0 < β.m)
  refine Eq.trans (congrArg (fun f => (unif (Rime.B 8)).map f true) (funext fun u => decide_eq_decide.2 ?_)) (coin_below _)
  simp only [Accepts, l.test, num_ofFn, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  refine iff_of_eq (congrArg (fun n => Rime.le u < tab[n]?.getD 0) (congrArg card (Finset.ext fun j => ?_)))
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  change _ ↔ (j : ℝ) / β.m - 10 ≤ _
  rw [score, ← hZ]
  generalize shift c r = v at *
  set s := √(β.row.B ^ 2 - wt v v / Z / ρ.D ^ 2) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = β.row.B ^ 2 - wt v v / Z / ρ.D ^ 2 := Real.sq_sqrt (by linarith)
  set gap : ℝ := ((j : ℝ) - 10 * β.m) * b * ρ.D * Z - β.m * d * wt y v
  set k : ℝ := d * β.m * ρ.D * Z * s
  have k0 : 0 ≤ k := by positivity
  have k2 : k ^ 2 = β.m ^ 2 * Z * (b ^ 2 * ρ.D ^ 2 * Z - d ^ 2 * wt v v) := by
    simp only [k, mul_pow, s2, B0]; field_simp
  have e : ς * gap * |ς * gap| ≤ k * pad * |k * pad| ↔ (j : ℝ) / β.m - 10 ≤ (wt y v / Z / ρ.D + s * (pad / ς)) / β.row.B := by
    rw [signed_sq_le, B0, ← sub_nonneg, ← sub_nonneg (a := _ / _)]
    have : ((wt y v : ℝ) / Z / ρ.D + s * (pad / ς)) / (b / d) - ((j : ℝ) / β.m - 10) = (k * pad - ς * gap) / (ς * β.m * b * ρ.D * Z) := by
      have := ς_pos; simp only [k, gap]; field_simp; ring
    rw [this, le_div_iff₀ (by have := ς_pos; positivity), zero_mul]
  rw [← e, abs_mul ς, abs_mul k, abs_of_pos ς_pos, abs_of_nonneg k0, ← @Int.cast_le ℝ]
  have l : ς * gap * (ς * |gap|) = (2 ^ 31 + 2 ^ 59 + 2 ^ 87 + 2 ^ 115) * (gap * |gap|) := by rw [← ς_sq]; ring
  have l' : k * pad * (k * |(pad : ℝ)|) = pad * |(pad : ℝ)| * β.m ^ 2 * Z * (b ^ 2 * ρ.D ^ 2 * Z - d ^ 2 * wt v v) := by
    linear_combination (pad * |(pad : ℝ)|) * k2
  rw [l, l']
  simp only [gap, Z]
  push_cast
  norm_num
omit l in
theorem score_near (y v : Pair) (ξ : ℝ) : |score ρ β.row.B y v (round (ς * ξ) / ς) - score ρ β.row.B y v ξ| ≤ 1 / 2 ^ 57 := by
  have B0 := h.B_mem.1
  have s0 := ς_pos
  unfold score
  set u := √(β.row.B ^ 2 - wt v v / (32 * ρ.V) / ρ.D ^ 2)
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  have w0 : (0 : ℝ) ≤ wt v v := by
    exact_mod_cast add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_self_nonneg _))
  have uB : u ≤ β.row.B := Real.sqrt_le_iff.2 ⟨B0.le, sub_le_self _ (div_nonneg (div_nonneg w0 (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (sq_nonneg _))⟩
  generalize (wt y v : ℝ) / (32 * ρ.V) / ρ.D = a
  have e : (a + u * ((round (ς * ξ) : ℤ) / ς)) / β.row.B - (a + u * ξ) / β.row.B = -(u / β.row.B / ς) * (ς * ξ - round (ς * ξ)) := by
    field_simp; ring
  have big : 2 ^ 56 ≤ ς := abs_le_of_sq_le_sq' (by rw [ς_sq]; norm_num) s0.le |>.2
  rw [e, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc u / β.row.B / ς * |ς * ξ - round (ς * ξ)| ≤ 1 / 2 ^ 56 * (1 / 2) := by
        gcongr
        · exact (div_le_one B0).2 uB
        · exact abs_sub_round _
    _ = _ := by norm_num
end Refine.RampCore.Proof
