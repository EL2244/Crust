import AllLive.Statement
/-! # The test on integers is the rule at the score that the pad completes -/
namespace AllLive.Proof
open Classical Common Real
open Finset hiding image
open Rime (B le)

theorem signed_sq_le {a b : ℝ} : a * |a| ≤ b * |b| ↔ a ≤ b := by
  have mono : StrictMono fun x : ℝ => x * |x| := fun x y h => by
    rcases lt_or_ge x 0 with hx | hx <;> rcases le_total 0 y with hy | hy
    · simp only [abs_of_neg hx, abs_of_nonneg hy]; nlinarith [mul_pos_of_neg_of_neg hx hx, mul_self_nonneg y]
    · simp only [abs_of_neg hx, abs_of_nonpos hy]; nlinarith
    · simp only [abs_of_nonneg hx, abs_of_nonneg hy]; nlinarith
    · linarith
  exact mono.le_iff_le

theorem unif_decide {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) [DecidablePred P] :
    (unif α).map (fun u => decide (P u)) true = (#{u | P u} : ℕ) / (Fintype.card α : ℕ) := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, unif, PMF.toOuterMeasure_uniformOfFintype_apply,
    Fintype.card_of_subtype {u | P u} fun u => by simp]

/-- A uniform coin of 64 bits, with its low bit dropped, is below `t` with chance `min 1 (t/2^63)`. -/
theorem coin_below (t : ℕ) : (unif (B 8)).map (fun u => decide (le u / 2 < t)) true = .ofReal (min 1 (t / 2 ^ 63)) := by
  have e : #{u : B 8 | le u / 2 < t} = min (2 ^ 64) (2 * t) := by
    have : #{u : B 8 | le u / 2 < t} = #{x : Fin (256 ^ 8) | x.val < 2 * t} := by
      refine card_equiv finFunctionFinEquiv fun u => ?_
      simp only [mem_filter, mem_univ, true_and, finFunctionFinEquiv_apply_val]
      change le u / 2 < t ↔ le u < 2 * t
      omega
    rw [this, Fin.card_filter_val_lt]; norm_num
  have c : Fintype.card (B 8) = 2 ^ 64 := by simp [B]
  refine (unif_decide fun u : B 8 => le u / 2 < t).trans ?_
  rw [c, e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (2 ^ 64), ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine congrArg _ ?_
  rw [Nat.cast_min, ← min_div_div_right (by positivity), div_self (by positivity)]
  refine congrArg (min 1) ?_
  push_cast; ring

theorem W_eq (r : Row) (θ : ℝ) : r.W θ =
    min 1 ((r.tab.getD (card ((range (20 * r.m + 1)).filter fun j : ℕ => (j : ℝ) / r.m - 10 ≤ θ)) 0 : ℕ) / 2 ^ 63 : ℝ) := by
  first
  | rfl
  | unfold Row.W
    refine congrArg (fun n => min 1 (((r.tab.getD n 0 : ℕ) : ℝ) / 2 ^ 63)) ?_
    rw [← card_image_of_injective _ (Nat.cast_injective (R := ℝ))]
    congr 1; ext z
    simp only [mem_filter, mem_image, Lean.Internal.coeM, Finset.bind_def, Finset.pure_def, mem_sup, mem_singleton]
    exact ⟨fun ⟨⟨a, h, e⟩, h'⟩ => ⟨a, ⟨h, e ▸ h'⟩, e.symm⟩, fun ⟨a, ⟨h, h'⟩, e⟩ => ⟨⟨a, h, e.symm⟩, e ▸ h'⟩⟩

theorem ς_pos : 0 < ς := Real.sqrt_pos.2 (by norm_num)
theorem ς_sq : ς ^ 2 = 2 ^ 31 + 2 ^ 59 + 2 ^ 87 := Real.sq_sqrt (by norm_num)

theorem ruleOnIntegers : RuleOnIntegers := by
  intro r x y c g hm hb hV v Z pad hv
  have Z0 : 0 < Z := by simp only [Z]; positivity
  have b0 : (0 : ℝ) < r.bnd := by exact_mod_cast hb
  have m0 : (0 : ℝ) < r.m := by exact_mod_cast hm
  refine (coin_below _).trans ?_
  rw [W_eq]
  refine congrArg (fun n => ENNReal.ofReal (min 1 (((r.tab.getD n 0 : ℕ) : ℝ) / 2 ^ 63))) ?_
  refine congrArg card (Finset.ext fun j => ?_)
  simp only [mem_filter]
  refine and_congr_right fun _ => ?_
  set s := √(r.B ^ 2 - wt v v / Z) with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = r.B ^ 2 - wt v v / Z := Real.sq_sqrt (by linarith)
  have B0 : r.B = r.bnd / 10 ^ 4 := rfl
  set gap : ℝ := ((j : ℝ) - 10 * r.m) * r.bnd * Z - 10 ^ 4 * r.m * wt y v
  set k : ℝ := 10 ^ 4 * r.m * Z * s
  have k0 : 0 ≤ k := by positivity
  have k2 : k ^ 2 = r.m ^ 2 * Z * (r.bnd ^ 2 * Z - 10 ^ 8 * wt v v) := by
    simp only [k, mul_pow, s2, B0]; field_simp
  have e : ς * gap * |ς * gap| ≤ k * pad * |k * pad| ↔ (j : ℝ) / r.m - 10 ≤ (wt y v / Z + s * pad / ς) / r.B := by
    rw [signed_sq_le, B0, ← sub_nonneg, ← sub_nonneg (a := _ / _)]
    have : ((wt y v : ℝ) / Z + s * pad / ς) / (r.bnd / 10 ^ 4) - ((j : ℝ) / r.m - 10) =
        (k * pad - ς * gap) / (ς * r.m * r.bnd * Z) := by
      have := ς_pos; simp only [k, gap]; field_simp; ring
    rw [this, le_div_iff₀ (by have := ς_pos; positivity), zero_mul]
  rw [← e, abs_mul, abs_mul, abs_of_pos ς_pos, abs_of_nonneg k0, ← @Int.cast_le ℝ]
  have l : ς * gap * (ς * |gap|) = (2 ^ 31 + 2 ^ 59 + 2 ^ 87) * (gap * |gap|) := by rw [← ς_sq]; ring
  have l' : k * pad * (k * |(pad : ℝ)|) = pad * |(pad : ℝ)| * r.m ^ 2 * Z * (r.bnd ^ 2 * Z - 10 ^ 8 * wt v v) := by
    linear_combination (pad * |(pad : ℝ)|) * k2
  rw [l, l']
  simp only [gap, Z, pad, v]
  push_cast
  norm_num
end AllLive.Proof
