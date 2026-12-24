import HashSignerSecurity.QuantumRuns
/-! The hidden-set lemma, hidden cells, and changes of the law that depend on the history. -/
open Finset BigOperators Classical
namespace HashSigs.QuantumForgery
variable {Q A O : Type} {R : Reg Q A}

theorem mink {ι : Type} (s : Finset ι) (a b c : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, √(a i) ≤ √(b i) + √(c i)) : √(∑ i ∈ s, a i) ≤ √(∑ i ∈ s, b i) + √(∑ i ∈ s, c i) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have cs := Real.sum_sqrt_mul_sqrt_le s hb hc
  have : ∑ i ∈ s, a i ≤ ∑ i ∈ s, (b i + c i + 2 * (√(b i) * √(c i))) := sum_le_sum fun i _ => by
    have := (Real.sqrt_le_iff.1 (h i)).2
    nlinarith [Real.sq_sqrt (hb i), Real.sq_sqrt (hc i)]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at this
  nlinarith [Real.sq_sqrt (sum_nonneg fun i (_ : i ∈ s) => hb i), Real.sq_sqrt (sum_nonneg fun i (_ : i ∈ s) => hc i)]

theorem mink_ex {ι : Type} [Fintype ι] (a b c : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, √(a i) ≤ √(b i) + √(c i)) : √(𝔼 i, a i) ≤ √(𝔼 i, b i) + √(𝔼 i, c i) := by
  simp only [Fintype.expect_eq_sum_div_card, Real.sqrt_div' _ (Nat.cast_nonneg _), ← add_div]
  gcongr; exact mink _ a b c hb hc h

theorem prob_near (ans : Hs Q A → Q → A) (E : O → Hs Q A → Prop) (p : Prog R O) (θ ψ δ) :
    √(prob ans E p θ (ψ + δ)) ≤ √(prob ans E p θ ψ) + √(‖δ‖ ^ 2) := by
  induction p generalizing θ ψ δ with
  | done o =>
    by_cases h : E o θ
    · simpa [prob, tot, ind_pos h] using norm_add_le ψ δ
    · simp [prob, tot, ind_neg h]
  | meas n K hK nx ih =>
    refine (mink univ _ (fun i => prob ans E (nx i) θ (K i ψ)) (fun i => ‖K i δ‖ ^ 2)
      (fun i => prob_nonneg _ _ _ _) (fun i => by positivity) fun i => ?_).trans ?_
    · rw [map_add]; exact ih i _ _ _
    · exact add_le_add le_rfl (Real.sqrt_le_sqrt (hK δ))
  | qry p ih =>
    have := ih θ (orc (ans θ) ψ) (orc (ans θ) δ)
    rw [← orc_add, norm_orc] at this
    simpa only [prob, tot, mass, Pi.zero_apply, zero_mul, sum_const_zero, zero_add] using this
  | ask q nx ih => simpa only [prob, tot, Pi.zero_apply, zero_mul, zero_add] using ih _ _ ψ δ

/-- No classical query of the history lay in S when it was made. -/
def clean (S : Hs Q A → Q → Prop) : Hs Q A → Prop
  | [] => True
  | e :: θ => ¬ S θ e.1 ∧ clean S θ
/-- Mean number of quantum queries that would lie in S if measured. -/
noncomputable def massQ (ans : Hs Q A → Q → A) (f : Hs Q A → Q → ℝ) (p : Prog R O) (θ : Hs Q A) (ψ : R.St) : ℝ :=
  tot ans 0 f 0 p θ ψ
/-- Mean number of classical queries in S. -/
noncomputable def massC (ans : Hs Q A → Q → A) (f : Hs Q A → Q → ℝ) (p : Prog R O) (θ : Hs Q A) (ψ : R.St) : ℝ :=
  tot ans 0 0 f p θ ψ

theorem clean_asked {S : Hs Q A → Q → Prop} {θ : Hs Q A} (h : clean S θ) {q : Q} (hq : asked θ q) :
    ∃ θ', θ' <:+ θ ∧ ¬ S θ' q := by
  induction θ with
  | nil => exact absurd hq (asked_nil _)
  | cons e θ ih =>
    rcases (asked_cons _ _ _).1 hq with rfl | hq
    · exact ⟨θ, List.suffix_cons _ _, h.1⟩
    · obtain ⟨θ', a, b⟩ := ih h.2 hq
      exact ⟨θ', a.trans (List.suffix_cons _ _), b⟩

theorem hop (a0 a1 : Hs Q A → Q → A) (S : Hs Q A → Q → Prop) (hS : ∀ θ q, ¬ S θ q → a0 θ q = a1 θ q)
    (E : O → Hs Q A → Prop) (p : Prog R O) (q : ℕ) (hq : nq p q) (θ ψ) (hθ : clean S θ) :
    √(prob a0 E p θ ψ) ≤ √(tot a1 (fun o θ => ind (E o θ ∧ clean S θ)) 0 (fun θ q => ind (S θ q)) p θ ψ)
      + √(4 * q * massQ a1 (fun θ q => ind (S θ q)) p θ ψ) := by
  have n1 : ∀ (p : Prog R O) θ ψ, 0 ≤ tot a1 (fun o θ => ind (E o θ ∧ clean S θ)) 0 (fun θ q => ind (S θ q)) p θ ψ :=
    tot_nonneg (fun _ _ => ind_nonneg _) (by simp) (fun _ _ => ind_nonneg _)
  have n2 : ∀ (p : Prog R O) θ ψ, 0 ≤ massQ a1 (fun θ q => ind (S θ q)) p θ ψ :=
    tot_nonneg (by simp) (fun _ _ => ind_nonneg _) (by simp)
  induction p generalizing θ ψ q with
  | done o => simp [prob, tot, hθ]; positivity
  | meas n K hK nx ih =>
    have := mink univ _ _ _ (fun i => n1 _ _ _)
      (fun i => mul_nonneg (by positivity) (n2 _ _ _)) fun i => ih i q (hq i) θ (K i ψ) hθ
    rw [← mul_sum] at this; exact this
  | qry p ih =>
    obtain ⟨q, rfl, hq⟩ := hq
    have h1 := ih q hq θ (orc (a1 θ) ψ) hθ
    have h2 := prob_near a0 E p θ (orc (a1 θ) ψ) (orc (a0 θ) ψ - orc (a1 θ) ψ)
    have h3 := Real.sqrt_le_sqrt (orc_diff (S θ) (hS θ) ψ)
    rw [add_sub_cancel] at h2
    have m0 : 0 ≤ mass (fun q => ind (S θ q)) ψ := sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (by positivity)
    have m1 := n2 p θ (orc (a1 θ) ψ)
    have e0 : prob a0 E p.qry θ ψ = prob a0 E p θ (orc (a0 θ) ψ) := by simp [prob, tot, mass]
    have e1 : massQ a1 (fun θ q => ind (S θ q)) p.qry θ ψ =
      mass (fun q => ind (S θ q)) ψ + massQ a1 (fun θ q => ind (S θ q)) p θ (orc (a1 θ) ψ) := rfl
    rw [e0, e1, tot]
    generalize mass (fun q => ind (S θ q)) ψ = x at *
    generalize massQ a1 (fun θ q => ind (S θ q)) p θ (orc (a1 θ) ψ) = y at *
    have h4 : √(4 * q * y) + √(4 * x) ≤ √(4 * (q + 1 : ℕ) * (x + y)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hq0 : (0 : ℝ) ≤ q := by positivity
      have : √(4 * q * y) * √(4 * x) = √(4 * q * x) * √(4 * y) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
      push_cast
      nlinarith [Real.sq_sqrt (show 0 ≤ 4 * q * y by positivity), Real.sq_sqrt (show 0 ≤ 4 * x by positivity),
        Real.sq_sqrt (show 0 ≤ 4 * q * x by positivity), Real.sq_sqrt (show 0 ≤ 4 * y by positivity),
        sq_nonneg (√(4 * q * x) - √(4 * y))]
    simp only [mass, Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
    linarith
  | ask y nx ih =>
    by_cases s : S θ y
    · refine le_trans (Real.sqrt_le_sqrt ((prob_le _ _ _ _).trans ?_)) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      rw [tot, ind_pos s, one_mul]; exact le_add_of_nonneg_right (n1 _ _ _)
    · have := ih (a1 θ y) q (hq _) ((y, a1 θ y) :: θ) ψ ⟨s, hθ⟩
      simpa only [prob, massQ, tot, Pi.zero_apply, zero_mul, zero_add, ind_neg s, hS θ y s] using this

variable {Ω : Type} [Fintype Ω]
/-- The hidden-set lemma, with the chances for the single queries summed, and agreement asked only on a set G
that contains the event (G = everything gives the plain form). -/
theorem hiddenSet (a0 a1 : Ω → Hs Q A → Q → A) (S : Ω → Hs Q A → Q → Prop) (G : Ω → Prop)
    (hS : ∀ ω, G ω → ∀ θ q, ¬ S ω θ q → a0 ω θ q = a1 ω θ q) (E : Ω → O → Hs Q A → Prop)
    (hG : ∀ ω o θ, E ω o θ → G ω) (p : Prog R O) (ψ : R.St) (q c : ℕ) (hq : nq p q) (lam : ℝ)
    (h1 : 𝔼 ω, massQ (a1 ω) (fun θ y => ind (S ω θ y)) p [] ψ ≤ q * lam)
    (h2 : 𝔼 ω, massC (a1 ω) (fun θ y => ind (S ω θ y)) p [] ψ ≤ c * lam) :
    √(𝔼 ω, prob (a0 ω) (E ω) p [] ψ) ≤ 2 * q * √lam +
      √((𝔼 ω, prob (a1 ω) (fun o θ => E ω o θ ∧ clean (S ω) θ) p [] ψ) + c * lam) := by
  refine (mink_ex _ (fun ω => tot (a1 ω) (fun o θ => ind (E ω o θ ∧ clean (S ω) θ)) 0
      (fun θ q => ind (S ω θ q)) p [] ψ) (fun ω => 4 * q * massQ (a1 ω) (fun θ q => ind (S ω θ q)) p [] ψ)
    (fun ω => tot_nonneg (fun _ _ => ind_nonneg _) (by simp) (fun _ _ => ind_nonneg _) _ _ _)
    (fun ω => mul_nonneg (by positivity) (tot_nonneg (by simp) (fun _ _ => ind_nonneg _) (by simp) _ _ _))
    fun ω => ?_).trans ?_
  · by_cases g : G ω
    · exact hop _ _ _ (hS ω g) _ p q hq [] ψ trivial
    · rw [prob_false fun o θ h => g (hG _ _ _ h), Real.sqrt_zero]; positivity
  · rw [add_comm]
    refine add_le_add ?_ (Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) (add_le_add le_rfl h2)))
    · rw [← mul_expect]
      calc _ ≤ √((2 * q) ^ 2 * lam) := Real.sqrt_le_sqrt (by
            have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * q by positivity)
            linarith)
        _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    · rw [← expect_add_distrib]
      refine expect_congr rfl fun ω _ => ?_
      rw [prob, massC, ← tot_add]; simp only [Pi.zero_apply, add_zero, zero_add]; rfl

/-- Charge at quantum queries with weight a and at classical ones with weight b. -/
noncomputable def chg (a b : ℝ) (ans : Hs Q A → Q → A) (f : Hs Q A → Q → ℝ) (p : Prog R O) (ψ : R.St) : ℝ :=
  tot ans 0 (fun θ q => a * f θ q) (fun θ q => b * f θ q) p [] ψ
section
variable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {ans : Hs Q A → Q → A} (p : Prog R O) (ψ : R.St)
include ha hb
theorem chg_mono {f g : Hs Q A → Q → ℝ} (h : ∀ θ q, f θ q ≤ g θ q) : chg a b ans f p ψ ≤ chg a b ans g p ψ :=
  tot_mono (by simp) (fun _ _ => mul_le_mul_of_nonneg_left (h _ _) ha)
    (fun _ _ => mul_le_mul_of_nonneg_left (h _ _) hb) _ _ _
omit ha hb
theorem chg_sum {ι : Type} (s : Finset ι) (w : ℝ) (f : ι → Hs Q A → Q → ℝ) :
    chg a b ans (fun θ q => (∑ i ∈ s, f i θ q) * w) p ψ = (∑ i ∈ s, chg a b ans (f i) p ψ) * w := by
  unfold chg
  rw [← tot_sum]
  simp only [← mul_sum, mul_assoc, Pi.zero_apply, sum_const_zero, zero_mul]; rfl
theorem chg_add (f g : Hs Q A → Q → ℝ) :
    chg a b ans (fun θ q => f θ q + g θ q) p ψ = chg a b ans f p ψ + chg a b ans g p ψ := by
  unfold chg
  rw [← tot_add]
  simp only [mul_add, Pi.zero_apply, add_zero]; rfl
include ha hb
omit ans
/-- Hidden cells, for quantum runs. -/
theorem hidden {W ι : Type} [Fintype W] [Nonempty W] [Fintype ι]
    (ans : Ω → Hs Q A → Q → A) (l : ι → Lens Ω W) (hid : Ω → Hs Q A → ι → Prop)
    (tgt : Ω → Q → ι → W → Prop) (wt : Ω → Q → ℝ)
    (h1 : ∀ ω e θ i, hid ω (e :: θ) i → hid ω θ i)
    (h2 : ∀ ω q a θ i v, hid ω ((q, a) :: θ) i → ans ((l i).set ω v) θ q = ans ω θ q)
    (h2' : ∀ ω x a θ i, hid ω θ i → hid ω ((R.pt x, a) :: θ) i)
    (hc : ∀ ω θ i v, hid ω θ i → hid ((l i).set ω v) θ i)
    (hd : ∀ ω q i v x, tgt ω q i x → tgt ((l i).set ω v) q i x)
    (hw : ∀ ω θ q, ∑ i, pr (fun v => hid ω θ i ∧ tgt ω q i v) ≤ wt ω q) :
    𝔼 ω, chg a b (ans ω) (fun θ q => ind (∃ i, hid ω θ i ∧ tgt ω q i ((l i).get ω))) p ψ ≤
      𝔼 ω, chg a b (ans ω) (fun _ q => wt ω q) p ψ := by
  calc _ ≤ 𝔼 ω, ∑ i, chg a b (ans ω) (fun θ q => ind (hid ω θ i ∧ tgt ω q i ((l i).get ω))) p ψ := by
        refine expect_le_expect fun ω _ => ?_
        rw [← mul_one (∑ i, _), ← chg_sum]
        refine chg_mono ha hb _ _ fun θ q => ?_
        rw [mul_one]
        by_cases h : ∃ i, hid ω θ i ∧ tgt ω q i ((l i).get ω)
        · obtain ⟨i, hi⟩ := h
          exact (ind_mono fun _ => hi).trans (single_le_sum
            (f := fun i => ind (hid ω θ i ∧ tgt ω q i ((l i).get ω))) (fun _ _ => ind_nonneg _) (mem_univ i))
        · rw [ind_neg h]; exact sum_nonneg fun _ _ => ind_nonneg _
    _ ≤ 𝔼 ω, ∑ i, chg a b (ans ω) (fun θ q => pr fun v => hid ω θ i ∧ tgt ω q i v) p ψ := by
        rw [expect_sum_comm, expect_sum_comm]
        refine sum_le_sum fun i _ => ?_
        rw [(l i).expect]
        refine expect_le_expect fun ω _ => ?_
        have e : (fun θ q => pr fun v => hid ω θ i ∧ tgt ω q i v) =
            fun θ q => (∑ v, ind (hid ω θ i ∧ tgt ω q i v)) * (crd W)⁻¹ := by
          funext θ q; rw [pr, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]; rfl
        rw [e, chg_sum, ← div_eq_mul_inv, ← Fintype.expect_eq_sum_div_card]
        refine expect_le_expect fun v _ => ?_
        refine (chg_mono ha hb _ _ (g := fun θ q => ind (hid ω θ i ∧ tgt ω q i v))
          fun θ q => ind_mono fun h => ?_).trans (le_of_eq ?_)
        · have c := hc _ _ i ((l i).get ω) h.1
          have d := hd _ _ i ((l i).get ω) _ h.2
          rw [(l i).sg] at c d
          rw [(l i).gs] at d
          exact ⟨c, d⟩
        · exact tot_congr (fun θ => hid ω θ i) (fun e θ => h1 ω e θ i) (by simp)
            (fun θ q h => by simp [ind, h])
            (fun θ q h => by simp [ind, h])
            (fun θ x h => h2 ω _ (ans ω θ (R.pt x)) θ i v (h2' _ _ _ _ _ h))
            (fun θ q a h => h2 ω q a θ i v h) _ _ _
    _ ≤ _ := by
        refine expect_le_expect fun ω _ => ?_
        rw [← mul_one (∑ i, _), ← chg_sum]
        exact chg_mono ha hb _ _ fun θ q => by rw [mul_one]; exact hw _ _ _
end

/-- The histories at which a run can end. -/
noncomputable def ends (ans : Hs Q A → Q → A) : Prog R O → Hs Q A → Finset (Hs Q A)
  | .done _, θ => {θ}
  | .meas _ _ _ nx, θ => univ.biUnion fun i => ends ans (nx i) θ
  | .qry p, θ => ends ans p θ
  | .ask q nx, θ => ends ans (nx (ans θ q)) ((q, ans θ q) :: θ)

theorem prob_split (ans : Hs Q A → Q → A) (E : O → Hs Q A → Prop) (T : Finset (Hs Q A)) (p : Prog R O) (θ ψ)
    (h : ends ans p θ ⊆ T) : prob ans E p θ ψ = ∑ f ∈ T, prob ans (fun o θ => E o θ ∧ θ = f) p θ ψ := by
  induction p generalizing θ ψ with
  | done o =>
    simp only [prob, tot]
    rw [sum_eq_single_of_mem θ (h (mem_singleton_self _))]
    · simp
    · intro b _ hb; rw [ind_neg fun g => hb g.2.symm, zero_mul]
  | meas n K hK nx ih =>
    simp only [prob, tot] at ih ⊢
    rw [sum_comm]
    exact sum_congr rfl fun i _ => ih i _ _ ((subset_biUnion_of_mem (fun i => ends ans (nx i) θ) (mem_univ i)).trans h)
  | qry p ih => simpa only [prob, tot, mass, Pi.zero_apply, zero_mul, sum_const_zero, zero_add] using ih _ _ h
  | ask q nx ih => simpa only [prob, tot, Pi.zero_apply, zero_mul, zero_add] using ih _ _ ψ h

/-- A renaming of the draws that may depend on the final history does not raise the chance: the mean for a0, E0 is at most that for a1, E1. -/
theorem relabel (a0 a1 : Ω → Hs Q A → Q → A) (E0 E1 : Ω → O → Hs Q A → Prop) (Φ : Hs Q A → Ω → Ω)
    (hΦ : ∀ f, Function.Injective (Φ f)) (hE : ∀ f ω o, E0 (Φ f ω) o f → E1 ω o f)
    (e1 : ∀ f ω θ x, θ <:+ f → a0 (Φ f ω) θ (R.pt x) = a1 ω θ (R.pt x))
    (e2 : ∀ f ω θ q a, (q, a) :: θ <:+ f → a0 (Φ f ω) θ q = a1 ω θ q) (p : Prog R O) (ψ : R.St) :
    𝔼 ω, prob (a0 ω) (E0 ω) p [] ψ ≤ 𝔼 ω, prob (a1 ω) (E1 ω) p [] ψ := by
  let T := univ.biUnion fun ω => ends (a0 ω) p [] ∪ ends (a1 ω) p []
  have hT : ∀ ω, ends (a0 ω) p [] ∪ ends (a1 ω) p [] ⊆ T := fun ω =>
    subset_biUnion_of_mem (fun ω => ends (a0 ω) p [] ∪ ends (a1 ω) p []) (mem_univ ω)
  rw [expect_congr rfl fun ω _ => prob_split (a0 ω) (E0 ω) T p [] ψ (subset_union_left.trans (hT ω)),
    expect_congr rfl fun ω _ => prob_split (a1 ω) (E1 ω) T p [] ψ (subset_union_right.trans (hT ω)),
    expect_sum_comm, expect_sum_comm]
  refine sum_le_sum fun f _ => ?_
  rw [← Fintype.expect_bijective (Φ f) (Finite.injective_iff_bijective.1 (hΦ f)) _ _ (fun _ => rfl)]
  refine expect_le_expect fun ω _ => ?_
  refine (prob_mono (E' := fun o θ => E1 ω o θ ∧ θ = f) ?_ _ _ _).trans (le_of_eq ?_)
  · rintro o θ ⟨h, rfl⟩; exact ⟨hE _ _ _ h, rfl⟩
  · exact tot_congr (· <:+ f) (fun e θ h => (List.suffix_cons _ _).trans h)
      (fun o θ h => ind_neg fun (g : E1 ω o θ ∧ θ = f) => h (g.2 ▸ List.suffix_refl _)) (by simp) (by simp)
      (fun θ x h => e1 f ω θ x h) (fun θ q a h => e2 f ω θ q a h) _ _ _

/-- A map that is injective on a good set moves means by at most the chance of the rest. -/
theorem ex_inj (f : Ω → ℝ) (h1 : ∀ ω, f ω ≤ 1) (G : Ω → Prop) (Ψ : Ω → Ω)
    (hΨ : ∀ ω ω', G ω → G ω' → Ψ ω = Ψ ω' → ω = ω') :
    𝔼 ω, f ω ≤ (𝔼 ω, if G ω then f (Ψ ω) else 0) + pr fun ω => ¬ G ω := by
  have h : ∑ ω ∈ univ.filter G, (1 - f (Ψ ω)) ≤ ∑ ω, (1 - f ω) := by
    rw [← sum_image (f := fun ω => 1 - f ω) (g := Ψ) (fun a ha b hb => hΨ a b (by simpa using ha) (by simpa using hb))]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sub_nonneg.2 (h1 i)
  rw [pr, ← expect_add_distrib, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [sum_filter] at h
  have e : ∀ ω, ((if G ω then f (Ψ ω) else 0) + if ¬ G ω then (1 : ℝ) else 0) =
      1 - if G ω then 1 - f (Ψ ω) else 0 := fun ω => by by_cases g : G ω <;> simp [g]
  rw [sum_sub_distrib] at h
  have := sum_congr (rfl : (univ : Finset Ω) = univ) fun ω _ => e ω
  rw [sum_sub_distrib] at this
  refine le_trans (by linarith) (this.symm.le.trans (le_of_eq ?_))
  exact sum_congr rfl fun ω _ => by congr
end HashSigs.QuantumForgery
