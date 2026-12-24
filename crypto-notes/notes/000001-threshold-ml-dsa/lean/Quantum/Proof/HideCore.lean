import Quantum.Proof.HideCoreMass
import Common.Prog
/-! # One-way to hiding at a classical host: the claim with two vectors

For c > 0 and lam > 0, with A the squared distance of the two vectors, a tree's chance in world b is at most
(1 + lam) times the chance in the other world and the lost weight, plus (1 + 1/lam)((c + d)/c A + 4 (c + d) W). The
claim is linear, so draws, answers and outcomes add up. A layer moves the rest to c + 1, since
(sqrt A + 2 sqrt w)^2/(c + 1) <= A/c + 4 w. At a bad call the chance is at most the squared norm. -/
noncomputable section
namespace Quantum.Hiding
open Classical Common Matrix Filter Topology
open scoped ENNReal

variable {Q α σ : Type} {R : Q → Type} {S : Regs}

/-- Sums of bounds weighted by a law. -/
theorem tsum_bound {β : Type} (p : PMF β) (F G Lo W : β → ℝ≥0∞) (K L a m : ℝ≥0∞)
    (h : ∀ x ∈ p.support, F x ≤ K * (G x + Lo x) + L * (a + m * W x)) :
    ∑' x, p x * F x ≤ K * (∑' x, p x * G x + ∑' x, p x * Lo x) + L * (a + m * ∑' x, p x * W x) := by
  calc ∑' x, p x * F x ≤ ∑' x, p x * (K * (G x + Lo x) + L * (a + m * W x)) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ p.support
        · exact mul_le_mul_of_nonneg_left (h x hx) zero_le
        · simp [pmf_zero_of_not_mem hx]
    _ = K * (∑' x, p x * G x + ∑' x, p x * Lo x) + L * (a + m * ∑' x, p x * W x) := by
        have e : ∀ x, p x * (K * (G x + Lo x) + L * (a + m * W x)) =
            K * (p x * G x) + K * (p x * Lo x) + (L * a * p x + L * m * (p x * W x)) := fun x => by ring
        simp_rw [e]
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, PMF.tsum_coe]
        ring

/-- The squared norm of u, against that of w and the squared distance. -/
theorem mass_le_two {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) (d : ℕ) (u w : S.Basis → ℂ) :
    ENNReal.ofReal (mass u) ≤ .ofReal (1 + lam) * .ofReal (mass w) +
      .ofReal (1 + 1 / lam) * .ofReal ((c + d) / c * mass (u - w)) := by
  have hm : mass u ≤ (1 + lam) * mass w + (1 + 1 / lam) * mass (u - w) := by
    have := mass_add_le w (u - w) hlam; rwa [add_sub_cancel] at this
  have h1 : (1 : ℝ) ≤ (c + d) / c := by
    rw [le_div_iff₀ hc]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have a0 := mass_nonneg w; have b0 := mass_nonneg (u - w)
  have l0 : 0 ≤ 1 + 1 / lam := by positivity
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul l0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hm.trans ?_)
  have : mass (u - w) ≤ (c + d) / c * mass (u - w) := le_mul_of_one_le_left b0 h1
  nlinarith

/-- With no layer left, no slot is hit. -/
theorem hits_zero (h : (x : Q) → σ → PMF (R x × σ)) (val : σ → Prog Q R S.V → S.V) (hit : σ → Prog Q R S.V → Prop)
    {o : Q → Bool} {ok : Prog Q R S.V → Prop} (t : Tree S Q R α) :
    ∀ {q n : ℕ} (ψ : S.Basis → ℂ) (s : σ), t.Caps o ok q 0 n → hits h val hit t ψ s = 0 := by
  induction t with
  | ret a => intro q n ψ s _; rfl
  | draw p k ih =>
    intro q n ψ s hc
    simp only [Tree.Caps] at hc
    simp only [hits]
    refine ENNReal.tsum_eq_zero.2 fun b => ?_
    by_cases hb : b ∈ p.support
    · rw [ih b ψ s (hc b hb), mul_zero]
    · rw [pmf_zero_of_not_mem hb, zero_mul]
  | ask x k ih =>
    intro q n ψ s hc
    simp only [Tree.Caps] at hc
    simp only [hits]
    exact ENNReal.tsum_eq_zero.2 fun r => by rw [ih r.1 ψ r.2 (hc.2 r.1), mul_zero]
  | act m op k ih =>
    intro q n ψ s hc
    simp only [Tree.Caps] at hc
    simp only [hits]
    exact Finset.sum_eq_zero fun o _ => ih o _ s (hc.2 o)
  | layer l f k ih =>
    intro q n ψ s hc
    simp only [Tree.Caps] at hc
    exact absurd hc.2.2.1 (by norm_num)

section
variable (H : Bool → (x : Q) → σ → PMF (R x × σ)) (val : Bool → σ → Prog Q R S.V → S.V) (bad : σ → Q → Prop)
  (hit : σ → Prog Q R S.V → Prop) (φ : α × σ → ℝ≥0∞) {o : Q → Bool} {ok : Prog Q R S.V → Prop} {lam : ℝ}

/-- The claim with two vectors: u runs in world b and w in the other world, and world false's vector is cond b w u. -/
theorem core_two (hlam : 0 < lam) (hφ : ∀ y, φ y ≤ 1) (hH : ∀ s x, ¬ bad s x → H true x s = H false x s)
    (hval : ∀ s f, ok f → ¬ hit s f → val true s f = val false s f) (b : Bool) (t : Tree S Q R α) :
    ∀ {q d n : ℕ} (u w : S.Basis → ℂ) (s : σ) (c : ℝ), 0 < c → t.Caps o ok q d n →
    t.form (H b) (val b) φ u s ≤ .ofReal (1 + lam) * (t.form (H !b) (val !b) φ w s +
      lost (H false) (val false) bad t (cond b w u) s) + .ofReal (1 + 1 / lam) *
      (.ofReal ((c + d) / c * mass (u - w)) + .ofReal (4 * (c + d)) * hits (H false) (val false) hit t (cond b w u) s) := by
  induction t with
  | ret a =>
    intro q d n u w s c hc _
    simp only [Tree.form, lost, hits, add_zero, mul_zero]
    calc φ (a, s) * ENNReal.ofReal (mass u)
        ≤ φ (a, s) * (.ofReal (1 + lam) * .ofReal (mass w) + .ofReal (1 + 1 / lam) * .ofReal ((c + d) / c * mass (u - w))) :=
          mul_le_mul_of_nonneg_left (mass_le_two hlam hc d u w) zero_le
      _ ≤ .ofReal (1 + lam) * (φ (a, s) * .ofReal (mass w)) + .ofReal (1 + 1 / lam) * .ofReal ((c + d) / c * mass (u - w)) := by
          rw [mul_add]
          refine add_le_add (le_of_eq (by ring)) ?_
          calc φ (a, s) * (ENNReal.ofReal (1 + 1 / lam) * .ofReal ((c + d) / c * mass (u - w)))
              ≤ 1 * (ENNReal.ofReal (1 + 1 / lam) * .ofReal ((c + d) / c * mass (u - w))) :=
                mul_le_mul_of_nonneg_right (hφ _) zero_le
            _ = _ := one_mul _
  | draw p k ih =>
    intro q d n u w s c hc hcap
    simp only [Tree.Caps] at hcap
    simp only [Tree.form, lost, hits]
    exact tsum_bound p _ _ _ _ _ _ _ _ fun x hx => ih x u w s c hc (hcap x hx)
  | ask x k ih =>
    intro q d n u w s c hc hcap
    have hcap' := hcap
    simp only [Tree.Caps] at hcap
    by_cases hb : bad s x
    · have hl : ENNReal.ofReal (mass (cond b w u)) ≤ lost (H false) (val false) bad (.ask x k) (cond b w u) s := by
        simp only [lost, if_pos hb]; exact le_self_add
      have hf := form_le_mass (H b) (val b) φ hφ (.ask x k) u s hcap'
      have hK : (1 : ℝ≥0∞) ≤ .ofReal (1 + lam) := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
      cases b with
      | false =>
        simp only [cond] at hl ⊢
        calc Tree.form (H false) (val false) φ (.ask x k) u s ≤ lost (H false) (val false) bad (.ask x k) u s := hf.trans hl
          _ ≤ .ofReal (1 + lam) * (Tree.form (H !false) (val !false) φ (.ask x k) w s + lost (H false) (val false) bad (.ask x k) u s) :=
              (le_add_self).trans (le_mul_of_one_le_left zero_le hK)
          _ ≤ _ := le_self_add
      | true =>
        simp only [cond] at hl ⊢
        calc Tree.form (H true) (val true) φ (.ask x k) u s ≤ ENNReal.ofReal (mass u) := hf
          _ ≤ .ofReal (1 + lam) * .ofReal (mass w) + .ofReal (1 + 1 / lam) * .ofReal ((c + d) / c * mass (u - w)) :=
              mass_le_two hlam hc d u w
          _ ≤ _ := by
              refine add_le_add (mul_le_mul_of_nonneg_left (hl.trans le_add_self) zero_le)
                (mul_le_mul_of_nonneg_left le_self_add zero_le)
    · have e1 : H b x s = H false x s := by cases b <;> simp [hH s x hb]
      have e2 : H (!b) x s = H false x s := by cases b <;> simp [hH s x hb]
      simp only [Tree.form, lost, if_neg hb, zero_add, hits, e1, e2]
      exact tsum_bound (H false x s) _ _ _ _ _ _ _ _ fun r _ => ih r.1 u w r.2 c hc (hcap.2 r.1)
  | act m op k ih =>
    intro q d n u w s c hc hcap
    simp only [Tree.Caps] at hcap
    simp only [Tree.form, lost, hits]
    have hcond : ∀ i, cond b (op i *ᵥ w) (op i *ᵥ u) = op i *ᵥ cond b w u := by intro i; cases b <;> rfl
    have key : ∀ i, (k i).form (H b) (val b) φ (op i *ᵥ u) s ≤ .ofReal (1 + lam) *
        ((k i).form (H !b) (val !b) φ (op i *ᵥ w) s + lost (H false) (val false) bad (k i) (op i *ᵥ cond b w u) s) +
        .ofReal (1 + 1 / lam) * (.ofReal ((c + d) / c * mass (op i *ᵥ (u - w))) +
          .ofReal (4 * (c + d)) * hits (H false) (val false) hit (k i) (op i *ᵥ cond b w u) s) := by
      intro i
      have := ih i (op i *ᵥ u) (op i *ᵥ w) s c hc (hcap.2 i)
      rwa [hcond, ← Matrix.mulVec_sub] at this
    have hA : ENNReal.ofReal ((c + d) / c * mass (u - w)) = ∑ i, ENNReal.ofReal ((c + d) / c * mass (op i *ᵥ (u - w))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by positivity) (mass_nonneg _), ← Finset.mul_sum,
        sum_mass_op hcap.1]
    refine (Finset.sum_le_sum fun i _ => key i).trans (le_of_eq ?_)
    rw [hA]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  | layer l f k ih =>
    intro q d n u w s c hc hcap
    simp only [Tree.Caps] at hcap
    obtain ⟨hok, _, hd, hk⟩ := hcap
    simp only [Tree.form, lost, hits]
    have ih' := ih (shift l (fun x => val b s (f x)) u) (shift l (fun x => val (!b) s (f x)) w) s (c + 1) (by linarith) hk
    have hcond : cond b (shift l (fun x => val (!b) s (f x)) w) (shift l (fun x => val b s (f x)) u) =
        shift l (fun x => val false s (f x)) (cond b w u) := by cases b <;> rfl
    have hcd : c + 1 + ((d - 1 : ℕ) : ℝ) = c + d := by rw [Nat.cast_sub hd]; push_cast; ring
    rw [hcond, hcd] at ih'
    refine ih'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le))
    rw [mul_add (ENNReal.ofReal (4 * (c + d))), ← add_assoc]
    refine add_le_add ?_ le_rfl
    -- the layer's own step, in reals
    set ψ0 := cond b w u with hψ0
    set PR : ℝ := ∑ i ∈ l, ∑ z : S.Basis, if hit s (f (z.1 i)) then ‖ψ0 z‖ ^ 2 else 0 with hPR
    have hPR0 : 0 ≤ PR := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ => by split_ifs <;> positivity
    have hpart : (∑ i ∈ l, part (fun z => hit s (f (z.1 i))) ψ0) = ENNReal.ofReal PR := by
      rw [hPR, ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun z _ => by split_ifs <;> positivity]
      rfl
    rw [hpart]
    have hsplit : shift l (fun x => val b s (f x)) u - shift l (fun x => val (!b) s (f x)) w =
        shift l (fun x => val true s (f x)) (u - w) +
          (shift l (fun x => val b s (f x)) ψ0 - shift l (fun x => val (!b) s (f x)) ψ0) := by
      rw [hψ0]; cases b <;> simp only [cond, Bool.not_true, Bool.not_false, shift_sub] <;> abel
    have hD : mass (shift l (fun x => val b s (f x)) ψ0 - shift l (fun x => val (!b) s (f x)) ψ0) ≤ 4 * PR := by
      refine (mass_shift_diff l _ _ ψ0 (fun a => ∃ i ∈ l, hit s (f (a i))) ?_).trans ?_
      · intro z hz i hi
        have hnot : ¬ hit s (f (z.1 i)) := fun h => hz ⟨i, hi, h⟩
        have := hval s (f (z.1 i)) (hok _) hnot
        cases b <;> simp [this]
      · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine le_of_eq_of_le ?_ (part_exists_le l (fun x => hit s (f x)) ψ0)
        exact Finset.sum_congr rfl fun z _ => by congr
    have hM := mass_add_le (shift l (fun x => val true s (f x)) (u - w))
      (shift l (fun x => val b s (f x)) ψ0 - shift l (fun x => val (!b) s (f x)) ψ0) (t := 1 / c) (by positivity)
    rw [← hsplit, mass_shift] at hM
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hreal : (c + d) / (c + 1) * mass (shift l (fun x => val b s (f x)) u - shift l (fun x => val (!b) s (f x)) w) ≤
        (c + d) / c * mass (u - w) + 4 * (c + d) * PR := by
      have hcd0 : 0 ≤ (c + d) / (c + 1) := by positivity
      have e : (c + d) / (c + 1) * ((1 + 1 / c) * mass (u - w) + (1 + 1 / (1 / c)) * (4 * PR)) =
          (c + d) / c * mass (u - w) + 4 * (c + d) * PR := by field_simp; ring
      calc _ ≤ (c + d) / (c + 1) * ((1 + 1 / c) * mass (u - w) + (1 + 1 / (1 / c)) * (4 * PR)) := by
            refine mul_le_mul_of_nonneg_left (hM.trans ?_) hcd0
            have : 0 ≤ 1 + 1 / (1 / c) := by positivity
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hD this)
        _ = _ := e
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (mass_nonneg _)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal
end

theorem core : Core := by
  intro Q α σ R S t o ok q d n H val bad hit φ ψ s lam b hcap hlam hφ hH hval
  have key : ∀ c : ℝ, 0 < c → t.form (H b) (val b) φ ψ s ≤ .ofReal (1 + lam) * (t.form (H !b) (val !b) φ ψ s +
      lost (H false) (val false) bad t ψ s) + .ofReal (1 + 1 / lam) *
      (.ofReal (4 * (c + d)) * hits (H false) (val false) hit t ψ s) := by
    intro c hc
    have := core_two H val bad hit φ hlam hφ hH hval b t ψ ψ s c hc hcap
    have hz : mass (ψ - ψ) = 0 := mass_eq_zero.2 (sub_self ψ)
    simpa only [Bool.cond_self, hz, mul_zero, ENNReal.ofReal_zero, zero_add] using this
  set W := hits (H false) (val false) hit t ψ s with hW
  set Y := t.form (H !b) (val !b) φ ψ s + lost (H false) (val false) bad t ψ s
  have hL : ENNReal.ofReal (1 + 1 / lam) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  by_cases hd : d = 0
  · subst hd
    have hz : W = 0 := hits_zero (H false) (val false) hit t ψ s hcap
    have := key 1 one_pos
    rw [hz, mul_zero, mul_zero, add_zero] at this
    rw [hz, mul_zero, mul_zero, add_zero]; exact this
  by_cases hWt : W = ⊤
  · rw [hWt, ENNReal.mul_top (by simp [hd]), ENNReal.mul_top hL]; simp
  have ht : Tendsto (fun c : ℝ => ENNReal.ofReal (4 * (c + d))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (4 * (0 + d)))) :=
    ((ENNReal.continuous_ofReal.comp (by continuity)).tendsto 0).mono_left nhdsWithin_le_nhds
  have ht2 := (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + 1 / lam)) (ENNReal.Tendsto.mul_const ht (Or.inr hWt))
    (Or.inr ENNReal.ofReal_ne_top)).const_add
    (ENNReal.ofReal (1 + lam) * Y)
  have hlim : ENNReal.ofReal (4 * (0 + d)) * W = 4 * d * W := by
    rw [zero_add, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; norm_num
  rw [hlim] at ht2
  exact ge_of_tendsto ht2 (eventually_nhdsWithin_of_forall fun c hc => key c hc)

theorem linearNear : LinearNear := fun _ _ _ _ h0 hx h => sqrt_le_of_linear h0 hx fun t ht => h t ht
end Quantum.Hiding
