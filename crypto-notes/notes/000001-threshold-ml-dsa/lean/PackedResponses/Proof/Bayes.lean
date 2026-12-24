import Common.Tools.GaussVec
import PackedResponses.Proof.Tools
import PackedResponses.Proof.Second
/-! # Classes first or nonces first, and draws that are paid when they open -/
set_option linter.unusedSectionVars false
noncomputable section
namespace PackedResponses.Proof
open Classical Finset Function Common
open scoped ENNReal
variable {β γ κ Ω : Type} {m : ℕ}

theorem mul_given (p : PMF β) (test : β → Prop) (φ : β → ℝ≥0∞) :
    p.toOuterMeasure {x | test x} * mean (given p test) φ = mean p fun x => ind (test x) * φ x := by
  rw [mul_mean_given]; congr 1; funext x; unfold ind; split_ifs <;> simp
/-- A draw splits into a value of f and a draw given this value. -/
theorem bind_given_key (p : PMF β) (f : β → κ) : (p.map f).bind (fun k => given p fun x => f x = k) = p := ext_mean fun φ => by
  have e (k : κ) : p.map f k * mean (given p fun y => f y = k) φ = mean p fun y => if f y = k then φ y else 0 := by
    rw [← mul_mean_given, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  rw [mean_bind, mean, tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f y) fun v hv => if_neg hv.symm, if_pos rfl]
theorem each_bind (p : Fin m → PMF β) (f : Fin m → β → PMF γ) :
    ((each m p).bind fun v => each m fun i => f i (v i)) = each m fun i => (p i).bind (f i) := by
  ext y
  rw [PMF.bind_apply, each_apply _ y]
  simp only [each_apply _ y]
  exact Gauss.mean_each_prod p fun i a => f i a (y i)
theorem kept_bind (μ : PMF β) (f : β → PMF γ) {g : β → ℝ≥0∞} (hg : ∀ b, g b ≤ 1) (h : mean μ g ≠ 0) :
    kept (μ.bind fun y => (·, y) <$> f y) (fun z => g z.2) = (kept μ g).bind fun y => (·, y) <$> f y := ext_mean fun φ => by
  refine (ENNReal.mul_right_inj h (mean_ne_top _ hg)).1 ?_
  have := mul_mean_kept (μ.bind fun y => (·, y) <$> f y) (g := fun z => g z.2) (fun z => hg _) φ
  simp only [mean_bind, mean_map', mean_const, mean_mul] at this
  rw [this, mean_bind, mul_mean_kept μ hg]
  simp only [mean_map']
theorem kept_each (p : Fin m → PMF β) {g : Fin m → β → ℝ≥0∞} (hg : ∀ i b, g i b ≤ 1) (h : ∀ i, mean (p i) (g i) ≠ 0) :
    kept (each m p) (fun y => ∏ i, g i (y i)) = each m fun i => kept (p i) (g i) := by
  have hG (y : Fin m → β) : ∏ i, g i (y i) ≤ 1 := prod_le_one' fun i _ => hg i _
  ext y
  refine (ENNReal.mul_right_inj (a := mean (each m p) fun y => ∏ i, g i (y i))
    (by rw [Gauss.mean_each_prod]; exact prod_ne_zero_iff.2 fun i _ => h i) (mean_ne_top _ hG)).1 ?_
  rw [mul_kept _ hG, Gauss.mean_each_prod, each_apply, each_apply, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (mul_kept _ (hg i) _).symm
theorem bayes [Fintype Ω] [Nonempty Ω] [Fintype κ] [Nonempty κ] (cl : Ω → Fin m → κ) (hcl : (unif Ω).map cl = unif _)
    (Q : Fin m → PMF β) (c : β → κ) (ne : ∀ t k, (Q t).toOuterMeasure {b | c b = k} ≠ 0) :
    ((unif Ω).bind fun w => (w, ·) <$> each m fun t => given (Q t) fun b => c b = cl w t) =
      (each m fun t => (unif κ).bind fun k => given (Q t) fun b => c b = k).bind fun y =>
        (·, y) <$> given (unif Ω) fun w => cl w = fun t => c (y t) := by
  have pos k : (unif Ω).toOuterMeasure {w | cl w = k} ≠ 0 := by
    rw [show {w | cl w = k} = cl ⁻¹' {k} from rfl, ← PMF.toOuterMeasure_map_apply, hcl, PMF.toOuterMeasure_apply_singleton]
    exact PMF.mem_support_uniformOfFintype k
  rw [← each_bind, ← unif_pi, PMF.bind_bind]
  conv_lhs => rw [← bind_given_key (unif Ω) cl, hcl, PMF.bind_bind]
  refine congrArg _ (funext fun k => ext_mean fun φ => ?_)
  simp only [mean_bind, mean_map']
  rw [mean_congr _ (g' := fun w => mean (each m fun t => given (Q t) fun b => c b = k t) fun y => φ (w, y)) fun w hw => by
    rw [given_passes (pos k) hw], mean_comm]
  refine mean_congr _ fun y hy => ?_
  have : (fun t => c (y t)) = k := funext fun t => given_passes (ne t (k t)) fun z => hy (by
    rw [each_apply]; exact prod_eq_zero (mem_univ t) z)
  rw [this]

variable {Q α σ V : Type} {R : Q → Type}
/-- A host reads independent values only where they have opened, and a marked call opens one. Then a change of their laws is
paid once for each marked call. -/
theorem opened_renyi {a : ℝ} (ha : 1 < a) (H : (Fin m → V) → (x : Q) → σ → PMF (R x × σ)) (op : σ → Fin m → Prop)
    (Inv : σ → Prop) (c : Q → Bool) (p p' : Fin m → PMF V) {r : ℝ≥0∞} (hr : ∀ t, renyi a (p t) (p' t) ≤ r) (r1 : 1 ≤ r)
    (step : ∀ x s, Inv s → ∃ K : Fin m → Prop, (K = op s ∨ c x = true ∧ ∃ t₀, K = fun t => op s t ∨ t = t₀) ∧
      (∀ y y', (∀ t, K t → y t = y' t) → H y x s = H y' x s) ∧ ∀ y, ∀ z ∈ (H y x s).support, Inv z.2 ∧ op z.2 = K)
    (A : Prog Q R α) (n : ℕ) (hA : A.Calls c n) (s : σ) (hs : Inv s) (τ : Fin m → V) :
    renyi a ((each m p).bind fun v => lawWith (H fun t => if op s t then τ t else v t) A s)
      ((each m p').bind fun v => lawWith (H fun t => if op s t then τ t else v t) A s) ≤ r ^ n := by
  induction A generalizing s τ n with
  | ret b => simp only [lawWith, PMF.bind_const, renyi_self ha]; exact one_le_pow₀ r1
  | draw l k ih =>
    simp only [lawWith]
    rw [PMF.bind_comm, PMF.bind_comm (each m p')]
    exact renyi_bind_right ha _ fun b _ => ih b n (hA b) s hs τ
  | ask x k ih =>
    obtain ⟨K, hK, same, keep⟩ := step x s hs
    have core (τ : Fin m → V) : renyi a ((each m p).bind fun v => lawWith (H fun t => if K t then τ t else v t) (.ask x k) s)
        ((each m p').bind fun v => lawWith (H fun t => if K t then τ t else v t) (.ask x k) s) ≤ r ^ (n - (c x).toNat) := by
      have e (v : Fin m → V) : H (fun t => if K t then τ t else v t) x s = H τ x s := same _ _ fun t ht => if_pos ht
      simp only [lawWith, e]
      rw [PMF.bind_comm, PMF.bind_comm (each m p')]
      refine renyi_bind_right ha _ fun z hz => ?_
      rw [← (keep τ z hz).2]
      exact ih z.1 _ (hA.2 _) z.2 (keep τ z hz).1 τ
    rcases hK with rfl | ⟨cx, t₀, rfl⟩
    · exact (core τ).trans (pow_le_pow_right₀ r1 (Nat.sub_le _ _))
    · have again (q : Fin m → PMF V) : ((each m q).bind fun v => lawWith (H fun t => if op s t then τ t else v t) (.ask x k) s) =
          (q t₀).bind fun b => (each m q).bind fun v => lawWith (H fun t => if op s t ∨ t = t₀ then
            (if op s t then τ t else b) else v t) (.ask x k) s := ext_mean fun φ => by
        simp only [mean_bind (each m q), mean_bind (q t₀)]
        rw [mean_each_update q t₀]
        congr 1; funext b; congr 1; funext v; congr 3; funext t
        by_cases h : op s t <;> by_cases h' : t = t₀ <;> simp [h, h', update_apply]
      rw [again, again]
      refine (renyi_bind_le_mul ha _ _ fun b _ => by convert core fun t => if op s t then τ t else b).trans ?_
      have := hA.1
      rw [cx, Bool.toNat_true] at this ⊢
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' this
      rw [Nat.add_sub_cancel, pow_succ']
      exact mul_le_mul_left (hr t₀) _
end PackedResponses.Proof
