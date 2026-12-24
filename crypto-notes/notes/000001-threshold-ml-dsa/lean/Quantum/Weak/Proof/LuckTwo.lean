import Quantum.Weak.Proof.Ends
/-! # The search under weak tests, against a run that is tested on the other sets

Lemma 2 of proofs/adaptive-quantum-kem.md holds when the comparison run is itself tested, on the part H₂ of the test set that the host
does not change: off the set W both runs scale H₂ by w, and on W the tested run scales by w and the other run only
contracts. -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M pr ind pr_nonneg wsum_sum part_eq measure measure_keeps)
open scoped ENNReal
variable {Q G α β γ σ ε κ : Type} {R : Q → Type} {RG : G → Type} {S : Regs}

theorem scale_sub (w : ℝ) (P : S.Basis → Prop) (u v : S.Basis → ℂ) : scale w P v - scale w P u = scale w P (v - u) := by
  funext z; simp only [scale, Pi.sub_apply]; split_ifs <;> ring
theorem mass_scale_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (P : S.Basis → Prop) (ψ : S.Basis → ℂ) : mass (scale w P ψ) ≤ mass ψ := by
  unfold mass
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [scale]; split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h0 h1)
  · exact le_rfl
theorem cut_scale (w : ℝ) (P Q : S.Basis → Prop) (ψ : S.Basis → ℂ) : cut P (scale w Q ψ) = scale w Q (cut P ψ) := by
  funext z; simp only [cut, scale]; split_ifs <;> simp

/-- A layer of the run tested on P ∪ Q under the first host and of the run tested on Q under the second, which agree off P. -/
theorem layer_gap2 {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) (P Q : (Fin S.K → S.X) → Prop) (l : Finset (Fin S.K)) (vh vu : S.X → S.V)
    (same : ∀ y, ¬ P y → ∀ i ∈ l, vh (y i) = vu (y i)) (u v : S.Basis → ℂ) :
    mass (shift l vh (scale w (fun z => P z.1 ∨ Q z.1) v) - shift l vu (scale w (fun z => Q z.1) u)) +
        (1 - w ^ 2) / 2 * mass (cut (fun z => P z.1) v) ≤
      mass (v - u) + 2 * (1 + w) / (1 - w) * mass (cut (fun z => P z.1) u) := by
  set Pz : S.Basis → Prop := fun z => P z.1
  set Qz : S.Basis → Prop := fun z => Q z.1
  set a := √(mass (cut Pz u)); set b := √(mass (cut Pz v))
  set a' := √(mass (cut Pz (scale w Qz u)))
  have sp (x : S.Basis → ℂ) : x = cut (¬ Pz ·) x + cut Pz x := by funext z; simp only [cut, Pi.add_apply]; split_ifs <;> simp
  have eqv : scale w (fun z => P z.1 ∨ Q z.1) v = cut (¬ Pz ·) (scale w Qz v) + (w : ℂ) • cut Pz v := by
    funext z; by_cases hp : P z.1 <;> by_cases hq : Q z.1 <;> simp [scale, cut, Pz, Qz, hp, hq]
  have sh : shift l vu (cut (¬ Pz ·) (scale w Qz u)) = shift l vh (cut (¬ Pz ·) (scale w Qz u)) :=
    (shift_cut (P := fun y => ¬ P y) (fun y hy i hi => (same y hy i hi).symm) _)
  set X := (w : ℂ) • shift l vh (cut Pz v) - shift l vu (cut Pz (scale w Qz u))
  have eq : shift l vh (scale w (fun z => P z.1 ∨ Q z.1) v) - shift l vu (scale w Qz u) =
      shift l vh (cut (¬ Pz ·) (scale w Qz (v - u))) + X := by
    rw [eqv, shift_add, shift_smul]
    conv_lhs => rw [sp (scale w Qz u), shift_add, sh]
    rw [← scale_sub, cut_sub, shift_sub]; simp only [X]; abel
  have hX : cut (¬ Pz ·) X = 0 := by
    funext z
    by_cases hz : P z.1
    · simp only [cut, Pz, hz, not_true, if_false, Pi.zero_apply]
    · simp only [X, cut, Pz, hz, not_false_iff, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shift, if_false, mul_zero,
        sub_zero, Pi.zero_apply]
  have hY : cut Pz (shift l vh (cut (¬ Pz ·) (scale w Qz (v - u)))) = 0 := by
    funext z
    by_cases hz : P z.1
    · simp only [cut, Pz, hz, if_true, shift, not_true, if_false, Pi.zero_apply]
    · simp only [cut, Pz, hz, if_false, Pi.zero_apply]
  have hsplit : mass (shift l vh (cut (¬ Pz ·) (scale w Qz (v - u))) + X) =
      mass (cut (¬ Pz ·) (scale w Qz (v - u))) + mass X := by
    rw [mass_split Pz hY hX, mass_shift]
  have m0 : mass (cut (¬ Pz ·) (scale w Qz (v - u))) ≤ mass (cut (¬ Pz ·) (v - u)) := by
    rw [cut_scale]; exact mass_scale_le h0 h1.le _ _
  have aa : a' ≤ a := Real.sqrt_le_sqrt (by rw [cut_scale]; exact mass_scale_le h0 h1.le _ _)
  have mX : √(mass X) ≤ w * b + a' := by
    have := sqrt_mass_add ((w : ℂ) • shift l vh (cut Pz v)) (-shift l vu (cut Pz (scale w Qz u)))
    rw [← sub_eq_add_neg] at this
    refine this.trans (le_of_eq ?_)
    rw [mass_smul, mass_neg, mass_shift, mass_shift, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0]
  have mD : |b - a| ≤ √(mass (cut Pz (v - u))) := by
    rw [cut_sub]
    have t1 := sqrt_mass_add (cut Pz v - cut Pz u) (cut Pz u); simp only [sub_add_cancel] at t1
    have t2 := sqrt_mass_add (cut Pz u - cut Pz v) (cut Pz v); simp only [sub_add_cancel] at t2
    rw [← mass_neg (cut Pz u - cut Pz v), neg_sub] at t2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have a0 : 0 ≤ a' := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have sq1 : mass X ≤ (w * b + a) ^ 2 := by
    rw [← Real.sq_sqrt (mass_nonneg X)]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (mX.trans (by linarith)) 2
  have sq2 : (b - a) ^ 2 ≤ mass (cut Pz (v - u)) := by
    rw [← sq_abs, ← Real.sq_sqrt (mass_nonneg (cut Pz (v - u)))]; exact pow_le_pow_left₀ (abs_nonneg _) mD 2
  have ea : mass (cut Pz u) = a ^ 2 := (Real.sq_sqrt (mass_nonneg _)).symm
  have eb : mass (cut Pz v) = b ^ 2 := (Real.sq_sqrt (mass_nonneg _)).symm
  have key : (w * b + a) ^ 2 - (b - a) ^ 2 + (1 - w ^ 2) / 2 * b ^ 2 ≤ 2 * (1 + w) / (1 - w) * a ^ 2 := by
    have p : 0 < 1 - w := by linarith
    have e : 2 * (1 + w) / (1 - w) * a ^ 2 - ((w * b + a) ^ 2 - (b - a) ^ 2 + (1 - w ^ 2) / 2 * b ^ 2) =
        (1 + w) / (2 * (1 - w)) * ((1 - w) * b - 2 * a) ^ 2 := by field_simp; ring
    have : 0 ≤ (1 + w) / (2 * (1 - w)) * ((1 - w) * b - 2 * a) ^ 2 := by positivity
    linarith
  rw [eq, hsplit, ea, eb]
  have := mass_cut_add Pz (v - u)
  linarith

/-- The same for the distance itself, in the form of a potential with x + 1 in place of x. -/
theorem step_dist2 {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (P Q : (Fin S.K → S.X) → Prop) (l : Finset (Fin S.K)) (vh vu : S.X → S.V)
    (same : ∀ y, ¬ P y → ∀ i ∈ l, vh (y i) = vu (y i)) (u v : S.Basis → ℂ) {x D : ℝ} (hx : 0 < x) (hD : 0 ≤ D) :
    D / (x + 1) * mass (shift l vh (scale w (fun z => P z.1 ∨ Q z.1) v) - shift l vu (scale w (fun z => Q z.1) u)) ≤
      D / x * mass (v - u) + 4 * D * mass (cut (fun z => P z.1) u) := by
  set Pz : S.Basis → Prop := fun z => P z.1
  set Qz : S.Basis → Prop := fun z => Q z.1
  set a := √(mass (cut Pz u)); set b := √(mass (cut Pz v))
  set a' := √(mass (cut Pz (scale w Qz u)))
  have sp (x : S.Basis → ℂ) : x = cut (¬ Pz ·) x + cut Pz x := by funext z; simp only [cut, Pi.add_apply]; split_ifs <;> simp
  have eqv : scale w (fun z => P z.1 ∨ Q z.1) v = cut (¬ Pz ·) (scale w Qz v) + (w : ℂ) • cut Pz v := by
    funext z; by_cases hp : P z.1 <;> by_cases hq : Q z.1 <;> simp [scale, cut, Pz, Qz, hp, hq]
  have sh : shift l vu (cut (¬ Pz ·) (scale w Qz u)) = shift l vh (cut (¬ Pz ·) (scale w Qz u)) :=
    (shift_cut (P := fun y => ¬ P y) (fun y hy i hi => (same y hy i hi).symm) _)
  set X := (w : ℂ) • shift l vh (cut Pz v) - shift l vu (cut Pz (scale w Qz u))
  have eq : shift l vh (scale w (fun z => P z.1 ∨ Q z.1) v) - shift l vu (scale w Qz u) =
      shift l vh (cut (¬ Pz ·) (scale w Qz (v - u))) + X := by
    rw [eqv, shift_add, shift_smul]
    conv_lhs => rw [sp (scale w Qz u), shift_add, sh]
    rw [← scale_sub, cut_sub, shift_sub]; simp only [X]; abel
  have hX : cut (¬ Pz ·) X = 0 := by
    funext z
    by_cases hz : P z.1
    · simp only [cut, Pz, hz, not_true, if_false, Pi.zero_apply]
    · simp only [X, cut, Pz, hz, not_false_iff, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shift, if_false, mul_zero,
        sub_zero, Pi.zero_apply]
  have hY : cut Pz (shift l vh (cut (¬ Pz ·) (scale w Qz (v - u)))) = 0 := by
    funext z
    by_cases hz : P z.1
    · simp only [cut, Pz, hz, if_true, shift, not_true, if_false, Pi.zero_apply]
    · simp only [cut, Pz, hz, if_false, Pi.zero_apply]
  have hsplit : mass (shift l vh (cut (¬ Pz ·) (scale w Qz (v - u))) + X) =
      mass (cut (¬ Pz ·) (scale w Qz (v - u))) + mass X := by
    rw [mass_split Pz hY hX, mass_shift]
  have m0' : mass (cut (¬ Pz ·) (scale w Qz (v - u))) ≤ mass (cut (¬ Pz ·) (v - u)) := by
    rw [cut_scale]; exact mass_scale_le h0 h1 _ _
  have aa : a' ≤ a := Real.sqrt_le_sqrt (by rw [cut_scale]; exact mass_scale_le h0 h1 _ _)
  have mX : √(mass X) ≤ w * b + a' := by
    have := sqrt_mass_add ((w : ℂ) • shift l vh (cut Pz v)) (-shift l vu (cut Pz (scale w Qz u)))
    rw [← sub_eq_add_neg] at this
    refine this.trans (le_of_eq ?_)
    rw [mass_smul, mass_neg, mass_shift, mass_shift, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0]
  have mB : b ≤ √(mass (cut Pz (v - u))) + a := by
    rw [cut_sub]
    have t1 := sqrt_mass_add (cut Pz v - cut Pz u) (cut Pz u); simp only [sub_add_cancel] at t1
    exact t1
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have a'0 : 0 ≤ a' := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  set m0 := mass (cut (¬ Pz ·) (v - u)); set m1 := mass (cut Pz (v - u))
  have m00 : 0 ≤ m0 := mass_nonneg _; have m10 : 0 ≤ m1 := mass_nonneg _
  have tot : m1 + m0 = mass (v - u) := mass_cut_add Pz (v - u)
  have sX : √(mass X) ≤ √m1 + 2 * a := by nlinarith [mul_le_mul_of_nonneg_right h1 b0]
  have ld : √(mass (shift l vh (scale w (fun z => P z.1 ∨ Q z.1) v) - shift l vu (scale w Qz u))) ≤ √(mass (v - u)) + 2 * a := by
    rw [eq, hsplit, ← tot]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 := Real.sq_sqrt (mass_nonneg X); have e2 := Real.sq_sqrt m10; have e3 := Real.sq_sqrt (add_nonneg m10 m00)
    have s1 : √m1 ≤ √(m1 + m0) := Real.sqrt_le_sqrt (by linarith)
    have sq : mass X ≤ (√m1 + 2 * a) ^ 2 := by rw [← e1]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) sX 2
    nlinarith [Real.sqrt_nonneg m1, Real.sqrt_nonneg (m1 + m0), mul_le_mul_of_nonneg_right s1 a0]
  set m' := mass (shift l vh (scale w (fun z => P z.1 ∨ Q z.1) v) - shift l vu (scale w Qz u))
  set m := mass (v - u); set A := mass (cut Pz u)
  have m0 : 0 ≤ m := mass_nonneg _; have A0 : 0 ≤ A := mass_nonneg _; have m'0 : 0 ≤ m' := mass_nonneg _
  have sq : m' ≤ (√m + 2 * √A) ^ 2 := by rw [← Real.sq_sqrt m'0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ld 2
  have amgm : (√m + 2 * √A) ^ 2 ≤ (1 + 1 / x) * m + (1 + x) * (4 * A) := by
    have e1 := Real.sq_sqrt m0; have e2 := Real.sq_sqrt A0
    have key : x * (√m + 2 * √A) ^ 2 ≤ x * ((1 + 1 / x) * m + (1 + x) * (4 * A)) := by
      have : x * ((1 + 1 / x) * m + (1 + x) * (4 * A)) = (x + 1) * m + x * (1 + x) * (4 * A) := by field_simp
      have gen : ∀ a b : ℝ, x * (a + 2 * b) ^ 2 ≤ (x + 1) * a ^ 2 + x * (1 + x) * (4 * b ^ 2) := fun a b => by
        nlinarith [sq_nonneg (a - 2 * x * b)]
      have := gen (√m) (√A)
      rw [e1, e2] at this
      linarith
    exact le_of_mul_le_mul_left key hx
  have p : 0 < x + 1 := by linarith
  calc D / (x + 1) * m' ≤ D / (x + 1) * ((1 + 1 / x) * m + (1 + x) * (4 * A)) :=
        mul_le_mul_of_nonneg_left (sq.trans amgm) (div_nonneg hD p.le)
    _ = D / x * m + 4 * D * A := by field_simp; ring

section
variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V) (h : (x : Q) → σ → Prog G RG (R x × σ))
/-- The weight on W at the layers of the run tested on L with pass w, whose classical calls in C end it. -/
def wt2 (W L C : σ → Q → Prop) (w : ℝ) : Tree S Q R α → (S.Basis → ℂ) → σ → ε → ℝ≥0∞
  | .ret _, _, _, _ => 0
  | .draw p k, ψ, s, e => ∑' y, p y * wt2 W L C w (k y) ψ s e
  | .ask x k, ψ, s, e => if C s x then 0 else ∑' r, lawWith E (h x s) e r * wt2 W L C w (k r.1.1) ψ r.1.2 r.2
  | .act _ op k, ψ, s, e => ∑ o, wt2 W L C w (k o) (op o *ᵥ ψ) s e
  | .layer l f k, ψ, s, e => M (cut (Meets (W s) l f) ψ) +
      wt2 W L C w k (shift l (adds val h f s e) (scale w (Meets (L s) l f) ψ)) s e
/-- The weight of the classical calls in W that end the same run. -/
def cl2 (W L C : σ → Q → Prop) (w : ℝ) : Tree S Q R α → (S.Basis → ℂ) → σ → ε → ℝ≥0∞
  | .ret _, _, _, _ => 0
  | .draw p k, ψ, s, e => ∑' y, p y * cl2 W L C w (k y) ψ s e
  | .ask x k, ψ, s, e => if C s x then (if W s x then M ψ else 0) else
      ∑' r, lawWith E (h x s) e r * cl2 W L C w (k r.1.1) ψ r.1.2 r.2
  | .act _ op k, ψ, s, e => ∑ o, cl2 W L C w (k o) (op o *ᵥ ψ) s e
  | .layer l f k, ψ, s, e => cl2 W L C w k (shift l (adds val h f s e) (scale w (Meets (L s) l f) ψ)) s e
end

variable (E : (y : G) → ε → PMF (RG y × ε)) (val : ε → Prog G RG S.V → S.V)
theorem scale_or {W T T₂ : σ → Q → Prop} (s : σ) (hT : ∀ x, T s x ↔ W s x ∨ T₂ s x) (w : ℝ) (l) (f : S.X → Prog Q R S.V) :
    scale w (Meets (T s) l f) = scale w (fun z => Meets (W s) l f z ∨ Meets (T₂ s) l f z) := by
  funext ψ z
  have : Meets (T s) l f z ↔ Meets (W s) l f z ∨ Meets (T₂ s) l f z :=
    (meets_iff (fun x => hT x) l f z).trans (meets_or _ _ l f z)
  unfold scale
  by_cases hz : Meets (T s) l f z
  · rw [if_pos hz, if_pos (this.1 hz)]
  · rw [if_neg hz, if_neg (mt this.2 hz)]

theorem of_leaves' {γ : Type} {P : γ → Prop} {p : Prog G RG γ} (hp : Leaves P p) (E : (y : G) → ε → PMF (RG y × ε)) (e r)
    (hr : lawWith E p e r ≠ 0) : P r.1 := by
  induction p generalizing e with
  | ret a => rw [lawWith, PMF.pure_apply] at hr; split_ifs at hr with u; exacts [u ▸ hp, (hr rfl).elim]
  | draw p k ih =>
    obtain ⟨b, -, u⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hr)
    exact ih b (hp b) e u
  | ask x k ih =>
    obtain ⟨b, -, u⟩ := (PMF.mem_support_bind_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hr)
    exact ih b.1 (hp b.1) b.2 u
/-- Lemma 2 against a run that is tested on the other sets, on the states that an invariant I holds. -/
theorem luck_two_core {h h₀ : (x : Q) → σ → Prog G RG (R x × σ)} {W T T₂ C : σ → Q → Prop} {I : σ → Prop}
    (hI : ∀ s x, I s → ¬ C s x → Leaves (fun r => I r.2) (h x s))
    (ag : ∀ s x, I s → ¬ W s x → h₀ x s = h x s) (hT : ∀ s x, I s → (T s x ↔ W s x ∨ T₂ s x)) (hW : ∀ s x, I s → W s x → C s x)
    {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) {t : Tree S Q R α} {o c q d n} (ht : t.Caps c (Law.Plain o · 1) q d n) (u v : S.Basis → ℂ) (s e)
    (hs : I s) :
    .ofReal ((1 - w ^ 2) / 2) * wt2 E val h W T C w t v s e ≤
      .ofReal (mass (v - u)) + .ofReal (2 * (1 + w) / (1 - w)) * wt2 E val h₀ W T₂ C w t u s e := by
  have c1 : 0 ≤ (1 - w ^ 2) / 2 := by nlinarith
  have c2 : 0 ≤ 2 * (1 + w) / (1 - w) := div_nonneg (by linarith) (by linarith)
  induction t generalizing q d n u v s e with
  | ret a => simp [wt2]
  | draw p k ih =>
    simp only [wt2, ← wsum_mul]
    rw [← psum_const p (.ofReal (mass (v - u))), ← wsum_add]
    exact wsum_le fun y hy => ih y (ht y hy) u v s e hs
  | ask x k ih =>
    by_cases a : C s x
    · simp [wt2, a]
    · simp only [wt2, a, if_false]
      have b : ¬ W s x := fun b => a (hW s x hs b)
      rw [ag s x hs b, ← wsum_mul, ← wsum_mul, ← psum_const (lawWith E (h x s) e) (.ofReal (mass (v - u))), ← wsum_add]
      exact wsum_le fun r hr => ih r.1.1 (ht.2 r.1.1) u v r.1.2 r.2 (of_leaves' (hI s x hs a) E e r hr)
  | act m op k ih =>
    simp only [wt2, Finset.mul_sum]
    have := ofReal_op ht.1 zero_le_one v u
    simp only [one_mul] at this
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      have := ih i (ht.2 i) (op i *ᵥ u) (op i *ᵥ v) s e hs
      rwa [show op i *ᵥ v - op i *ᵥ u = op i *ᵥ (v - u) from (mulVec_sub _ _ _).symm] at this ⊢
  | layer l f k ih =>
    simp only [wt2]
    rw [mul_add, mul_add]
    set P : (Fin S.K → S.X) → Prop := fun y => ∃ i ∈ l, Asks (W s) (f (y i))
    set Qp : (Fin S.K → S.X) → Prop := fun y => ∃ i ∈ l, Asks (T₂ s) (f (y i))
    have same : ∀ y, ¬ P y → ∀ i ∈ l, adds val h f s e (y i) = adds val h₀ f s e (y i) := fun y hy i hi => by
      simp only [adds, serve_congr (fun x hx => ag s x hs hx) (ht.1 (y i)) fun a => hy ⟨i, hi, a⟩]
    have gap := layer_gap2 h0 h1 P Qp l (adds val h f s e) (adds val h₀ f s e) same u v
    have so : scale w (Meets (T s) l f) = scale w (fun z => P z.1 ∨ Qp z.1) := scale_or s (fun x => hT s x hs) w l f
    rw [← so] at gap
    have ihk := ih ht.2.2.2 (shift l (adds val h₀ f s e) (scale w (Meets (T₂ s) l f) u))
      (shift l (adds val h f s e) (scale w (Meets (T s) l f) v)) s e hs
    have gE : ENNReal.ofReal (mass (shift l (adds val h f s e) (scale w (Meets (T s) l f) v) -
          shift l (adds val h₀ f s e) (scale w (Meets (T₂ s) l f) u))) + .ofReal ((1 - w ^ 2) / 2) * M (cut (Meets (W s) l f) v) ≤
        .ofReal (mass (v - u)) + .ofReal (2 * (1 + w) / (1 - w)) * M (cut (Meets (W s) l f) u) := by
      simp only [M]
      rw [← ENNReal.ofReal_mul c1, ← ENNReal.ofReal_mul c2, ← ENNReal.ofReal_add (mass_nonneg _) (mul_nonneg c1 (mass_nonneg _)),
        ← ENNReal.ofReal_add (mass_nonneg _) (mul_nonneg c2 (mass_nonneg _))]
      exact ENNReal.ofReal_le_ofReal gap
    calc .ofReal ((1 - w ^ 2) / 2) * M (cut (Meets (W s) l f) v) +
          .ofReal ((1 - w ^ 2) / 2) * wt2 E val h W T C w k (shift l (adds val h f s e) (scale w (Meets (T s) l f) v)) s e
        ≤ .ofReal ((1 - w ^ 2) / 2) * M (cut (Meets (W s) l f) v) +
          (.ofReal (mass (shift l (adds val h f s e) (scale w (Meets (T s) l f) v) -
              shift l (adds val h₀ f s e) (scale w (Meets (T₂ s) l f) u))) +
            .ofReal (2 * (1 + w) / (1 - w)) * wt2 E val h₀ W T₂ C w k (shift l (adds val h₀ f s e) (scale w (Meets (T₂ s) l f) u)) s e) :=
          add_le_add le_rfl ihk
      _ ≤ _ := by
        rw [← add_assoc, add_comm (ENNReal.ofReal ((1 - w ^ 2) / 2) * _), ← add_assoc]
        exact add_le_add gE le_rfl

/-- Classical finds in W of the run tested on T, against those of the run tested on T₂, on the states of an invariant. -/
theorem calls_two_core {h h₀ : (x : Q) → σ → Prog G RG (R x × σ)} {W T T₂ C : σ → Q → Prop} {I : σ → Prop}
    (hI : ∀ s x, I s → ¬ C s x → Leaves (fun r => I r.2) (h x s))
    (ag : ∀ s x, I s → ¬ W s x → h₀ x s = h x s) (hT : ∀ s x, I s → (T s x ↔ W s x ∨ T₂ s x)) (hW : ∀ s x, I s → W s x → C s x)
    {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) {τ : ℝ} (hτ : 0 < τ) (t : Tree S Q R α) :
    ∀ {c o q d n} (u v : S.Basis → ℂ) (s e) (x : ℝ), 0 < x → t.Caps c (Law.Plain o · 1) q d n → I s →
    cl2 E val h W T C w t v s e ≤
      .ofReal (1 + τ) * cl2 E val h₀ W T₂ C w t u s e +
      .ofReal (1 + 1 / τ) * (.ofReal ((x + d) / x * mass (v - u)) + .ofReal (4 * (x + d)) * wt2 E val h₀ W T₂ C w t u s e) := by
  induction t with
  | ret a =>
    intro c o q d n u v s e x hx _ _
    simp [cl2]
  | draw p k ih =>
    intro c o q d n u v s e x hx hc hs
    simp only [cl2, wt2]
    rw [← psum_const p (ENNReal.ofReal ((x + d) / x * mass (v - u)))]
    simp only [← wsum_mul, ← wsum_add]
    exact wsum_le fun y hy => ih y u v s e x hx (hc y hy) hs
  | ask y k ih =>
    intro c o q d n u v s e x hx hc hs
    by_cases a : C s y
    · by_cases b : W s y
      · simp only [cl2, wt2, a, b, if_true, mul_zero, add_zero]
        refine (linear_M u v hτ).trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
        have f := far v u hx d 0
        rw [add_zero] at f
        unfold M at f ⊢
        rwa [mass_sub_comm u v]
      · simp [cl2, a, b]
    · have b : ¬ W s y := fun b => a (hW s y hs b)
      simp only [cl2, wt2, a, if_false, ag s y hs b]
      set p := lawWith E (h y s) e
      rw [← psum_const p (ENNReal.ofReal ((x + d) / x * mass (v - u)))]
      simp only [← wsum_mul, ← wsum_add]
      exact wsum_le fun r hr => ih _ u v _ _ x hx (hc.2 _) (of_leaves' (hI s y hs a) E e r hr)
  | act m op k ih =>
    intro c o q d n u v s e x hx hc hs
    have p : 0 ≤ (x + d) / x := by positivity
    simp only [cl2, wt2]
    calc _ ≤ ∑ i, (.ofReal (1 + τ) * cl2 E val h₀ W T₂ C w (k i) (op i *ᵥ u) s e +
          .ofReal (1 + 1 / τ) * (.ofReal ((x + d) / x * mass (op i *ᵥ v - op i *ᵥ u)) +
            .ofReal (4 * (x + d)) * wt2 E val h₀ W T₂ C w (k i) (op i *ᵥ u) s e)) :=
          Finset.sum_le_sum fun i _ => ih i (op i *ᵥ u) (op i *ᵥ v) s e x hx (hc.2 i) hs
      _ = _ := by rw [ofReal_op hc.1 p v u]; simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  | layer l f k ih =>
    intro c o q d n u v s e x hx hc hs
    set P : (Fin S.K → S.X) → Prop := fun y => ∃ i ∈ l, Asks (W s) (f (y i))
    set Qp : (Fin S.K → S.X) → Prop := fun y => ∃ i ∈ l, Asks (T₂ s) (f (y i))
    have same : ∀ y, ¬ P y → ∀ i ∈ l, adds val h f s e (y i) = adds val h₀ f s e (y i) := fun y hy i hi => by
      simp only [adds, serve_congr (fun x hx => ag s x hs hx) (hc.1 (y i)) fun a => hy ⟨i, hi, a⟩]
    have so : scale w (Meets (T s) l f) = scale w (fun z => P z.1 ∨ Qp z.1) := scale_or s (fun x => hT s x hs) w l f
    have key := ih (shift l (adds val h₀ f s e) (scale w (Meets (T₂ s) l f) u)) (shift l (adds val h f s e) (scale w (Meets (T s) l f) v))
      s e (x + 1) (by linarith) hc.2.2.2 hs
    have hd : x + 1 + ((d - 1 : ℕ) : ℝ) = x + d := by rw [Nat.cast_sub hc.2.2.1]; push_cast; ring
    rw [hd] at key
    have st := step_dist2 h0 h1 P Qp l (adds val h f s e) (adds val h₀ f s e) same u v hx (D := x + d) (by positivity)
    rw [← so] at st
    simp only [cl2, wt2]
    refine key.trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
    have hA : 0 ≤ mass (cut (Meets (W s) l f) u) := mass_nonneg _
    calc ENNReal.ofReal ((x + d) / (x + 1) * mass (shift l (adds val h f s e) (scale w (Meets (T s) l f) v) -
            shift l (adds val h₀ f s e) (scale w (Meets (T₂ s) l f) u))) +
          .ofReal (4 * (x + d)) * wt2 E val h₀ W T₂ C w k (shift l (adds val h₀ f s e) (scale w (Meets (T₂ s) l f) u)) s e
        ≤ .ofReal ((x + d) / x * mass (v - u) + 4 * (x + d) * mass (cut (Meets (W s) l f) u)) +
          .ofReal (4 * (x + d)) * wt2 E val h₀ W T₂ C w k (shift l (adds val h₀ f s e) (scale w (Meets (T₂ s) l f) u)) s e :=
          add_le_add (ENNReal.ofReal_le_ofReal st) le_rfl
      _ = _ := by
          have p1 : 0 ≤ (x + d) / x * mass (v - u) := mul_nonneg (by positivity) (mass_nonneg _)
          have p2 : 0 ≤ 4 * (x + d) * mass (cut (Meets (W s) l f) u) := mul_nonneg (by positivity) hA
          rw [ENNReal.ofReal_add p1 p2, ENNReal.ofReal_mul (p := 4 * (x + d)) (by positivity), mul_add (ENNReal.ofReal (4 * (x + d))),
            add_assoc]; rfl

theorem M_cut_trial {w : ℝ} (hw : w ^ 2 ≤ 1) {P Q : S.Basis → Prop} (hPQ : ∀ z, P z → Q z) (ψ : S.Basis → ℂ) :
    M (cut P (trial w Q 1 *ᵥ ψ)) = .ofReal (1 - w ^ 2) * M (cut P ψ) := by
  have : cut P (trial w Q 1 *ᵥ ψ) = ((√(1 - w ^ 2) : ℝ) : ℂ) • cut P ψ := by
    rw [trial_one]; funext z; simp only [cut, Pi.smul_apply, smul_eq_mul]; by_cases a : P z <;> simp [a, hPQ z]
  rw [this, M, M, mass_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith), ENNReal.ofReal_mul (by linarith)]
/-- The measured layer meets W with the weight of the part on W. -/
theorem measure_met_any (W : σ → Q → Prop) (l) (f : S.X → Prog Q R S.V) (s) (φ : S.Basis → ℂ) :
    ∑ o, met W (some ({x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = x) l f z}, s)) *
      M (measure S o *ᵥ φ) = M (cut (Meets (W s) l f) φ) := by
  rw [← measure_met W l f s φ]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases a : ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (W s) l f z
  · obtain ⟨z, ez, hz⟩ := a
    have : measure S o *ᵥ φ = measure S o *ᵥ cut (Meets (W s) l f) φ := funext fun z' => by
      rw [Textbook.measure, mulVec_diagonal, mulVec_diagonal, cut]
      split_ifs with b c
      · rfl
      · exfalso; apply c
        have : z' = z := (Fintype.equivFin S.Basis).injective (Fin.castSucc_injective _ (b.trans ez.symm))
        exact this ▸ hz
      · rfl
      · simp
    rw [this]
  · have : met W (some ({x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = x) l f z}, s)) = 0 := by
      rw [met, Textbook.ind, if_neg]
      rintro ⟨y, hy, x, hx, hw⟩
      simp only [Option.mem_def, Option.some.injEq] at hy; subst hy
      obtain ⟨z, e, u, hu, x', k', e', rfl⟩ := hx
      exact a ⟨z, e, u, hu, _, k', e', hw⟩
    rw [this, zero_mul, zero_mul]

variable (h : (x : Q) → σ → Prog G RG (R x × σ))
/-- The reporter meets W at a find with the weight of the run on W, scaled by 1 - w², or at a classical call in W. -/
theorem report_two {cl : Bool} {W T stop : σ → Q → Prop} (hWT : ∀ s x, W s x → T s x) {w : ℝ} (hw : w ^ 2 ≤ 1) (t : Tree S Q R α)
    (ψ s e) : fm E val (wreport h cl T stop w t s) (met W) ψ e =
      .ofReal (1 - w ^ 2) * wt2 E val h W T (fun s x => T s x ∨ stop s x) w t ψ s e +
        (if cl then 1 else 0) * cl2 E val h W T (fun s x => T s x ∨ stop s x) w t ψ s e := by
  induction t generalizing ψ s e with
  | ret a => simp [wreport, wt2, cl2, fm_ret, met_none]
  | draw p k ih =>
    simp only [wreport, wt2, cl2, fm_draw, ih, mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    exact tsum_congr fun b => by ring
  | ask x k ih =>
    by_cases a : T s x
    · simp only [wreport, wt2, cl2, a, if_true, true_or, fm_ret, mul_zero, zero_add]
      cases cl
      · simp [met_none]
      rw [if_pos rfl, if_pos rfl, one_mul]
      by_cases b : W s x
      · rw [if_pos b, met, Textbook.ind, if_pos ⟨_, rfl, x, rfl, b⟩, one_mul]
      · rw [if_neg b, met, Textbook.ind, if_neg]; · simp
        rintro ⟨_, hy, y, hy', hy''⟩; simp only [Option.mem_def, Option.some.injEq] at hy; subst hy
        simp only [Set.mem_singleton_iff] at hy'; subst hy'; exact b hy''
    · by_cases b : stop s x
      · have nw : ¬ W s x := fun h => a (hWT s x h)
        simp [wreport, wt2, cl2, a, b, fm_ret, met_none, nw]
      · simp only [wreport, wt2, cl2, a, b, if_false, or_self, fm_after, ih, mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
        exact tsum_congr fun r => by ring
  | act m op k ih =>
    simp only [wreport, wt2, cl2, fm_act, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
  | layer l f k ih =>
    rw [wreport, fm_act, Fin.sum_univ_two]
    simp only [fm_layer, fm_act, fm_ret, ih, wt2, cl2, trial_zero]
    rw [measure_met_any, M_cut_trial hw fun z hz => (meets_iff (fun x => Iff.rfl) l f z).1 (by
      obtain ⟨u, hu, x, k', e', hx⟩ := hz; exact ⟨u, hu, x, k', e', hWT s x hx⟩)]
    ring

/-! ## Sets drawn apart from a run that does not read them -/
section
variable (h : (x : Q) → σ → Prog G RG (R x × σ))
/-- The weight of all classical calls in W, on the run that C alone ends. -/
def cnt2 (W L C : σ → Q → Prop) (w : ℝ) : Tree S Q R α → (S.Basis → ℂ) → σ → ε → ℝ≥0∞
  | .ret _, _, _, _ => 0
  | .draw p k, ψ, s, e => ∑' y, p y * cnt2 W L C w (k y) ψ s e
  | .ask x k, ψ, s, e => (if W s x then M ψ else 0) + if C s x then 0 else
      ∑' r, lawWith E (h x s) e r * cnt2 W L C w (k r.1.1) ψ r.1.2 r.2
  | .act _ op k, ψ, s, e => ∑ o, cnt2 W L C w (k o) (op o *ᵥ ψ) s e
  | .layer l f k, ψ, s, e => cnt2 W L C w k (shift l (adds val h f s e) (scale w (Meets (L s) l f) ψ)) s e

theorem wt2_anti {W L C C' : σ → Q → Prop} (hC : ∀ s x, C s x → C' s x) {w : ℝ} (t : Tree S Q R α) (ψ s e) :
    wt2 E val h W L C' w t ψ s e ≤ wt2 E val h W L C w t ψ s e := by
  induction t generalizing ψ s e with
  | ret a => exact le_rfl
  | draw p k ih => exact wsum_le fun y _ => ih y ψ s e
  | ask x k ih =>
    simp only [wt2]
    by_cases a : C' s x
    · simp [a]
    · rw [if_neg a, if_neg fun b => a (hC s x b)]; exact wsum_le fun r _ => ih _ _ _ _
  | act m op k ih => exact Finset.sum_le_sum fun i _ => ih i _ s e
  | layer l f k ih => exact add_le_add le_rfl (ih _ s e)
theorem cl2_le_cnt2 {W L C : σ → Q → Prop} {w : ℝ} (t : Tree S Q R α) (ψ s e) :
    cl2 E val h W L (fun s x => C s x ∨ W s x) w t ψ s e ≤ cnt2 E val h W L C w t ψ s e := by
  induction t generalizing ψ s e with
  | ret a => exact le_rfl
  | draw p k ih => exact wsum_le fun y _ => ih y ψ s e
  | ask x k ih =>
    simp only [cl2, cnt2]
    by_cases a : C s x ∨ W s x
    · rw [if_pos a]; exact le_self_add
    · rw [if_neg a, if_neg fun b => a (.inl b), if_neg fun b => a (.inr b), zero_add]
      exact wsum_le fun r _ => ih _ _ _ _
  | act m op k ih => exact Finset.sum_le_sum fun i _ => ih i _ s e
  | layer l f k ih => exact ih _ s e

variable {κ : Type} {ω : PMF κ} {W : κ → σ → Q → Prop} {μ : ℝ≥0∞}
theorem M_sum' (ψ : S.Basis → ℂ) : M ψ = ∑ z, ENNReal.ofReal (‖ψ z‖ ^ 2) := ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
theorem apart_layer (hμ : ∀ s x, ∑' k, ω k * Textbook.ind (W · s x) k ≤ μ) (s : σ) (l) (f : S.X → Prog Q R S.V)
    (ψ : S.Basis → ℂ) : ∑' k, ω k * M (cut (Meets (W k s) l f) ψ) ≤ μ * l.card * M ψ := by
  have one (g : Prog Q R S.V) : ∑' k, ω k * Textbook.ind (fun k => Asks (W k s) g) k ≤ μ := by
    cases g with
    | ask x k' => refine le_trans (wsum_le fun k _ => ?_) (hμ s x); unfold Textbook.ind; split_ifs with a b
                  · exact le_rfl
                  · obtain ⟨_, _, e, c⟩ := a; cases e; exact (b c).elim
                  · exact zero_le
                  · exact le_rfl
    | ret b => simp [Textbook.ind, Asks]
    | draw p k => simp [Textbook.ind, Asks]
  have pt (z : S.Basis) : ∑' k, ω k * Textbook.ind (fun k => Meets (W k s) l f z) k ≤ μ * l.card := by
    calc _ ≤ ∑' k, ω k * ∑ u ∈ l, Textbook.ind (fun k => Asks (W k s) (f (z.1 u))) k := wsum_le fun k _ => by
          unfold Textbook.ind; split_ifs with a
          · obtain ⟨u, hu, a⟩ := a
            exact le_trans (by rw [if_pos a]) (Finset.single_le_sum (f := fun u => if Asks (W k s) (f (z.1 u)) then (1 : ℝ≥0∞) else 0)
              (fun _ _ => zero_le) hu)
          · exact zero_le
      _ = ∑ u ∈ l, ∑' k, ω k * Textbook.ind (fun k => Asks (W k s) (f (z.1 u))) k := by
          simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
      _ ≤ ∑ u ∈ l, μ := Finset.sum_le_sum fun u _ => one _
      _ = _ := by simp [mul_comm]
  have eq (k : κ) : M (cut (Meets (W k s) l f) ψ) = ∑ z, Textbook.ind (fun k => Meets (W k s) l f z) k * ENNReal.ofReal (‖ψ z‖ ^ 2) := by
    rw [M_sum']; refine Finset.sum_congr rfl fun z _ => ?_
    unfold Textbook.ind cut; split_ifs <;> simp
  simp only [eq, wsum_fin]
  calc ∑ z, ∑' k, ω k * (Textbook.ind (fun k => Meets (W k s) l f z) k * ENNReal.ofReal (‖ψ z‖ ^ 2))
      = ∑ z, (∑' k, ω k * Textbook.ind (fun k => Meets (W k s) l f z) k) * ENNReal.ofReal (‖ψ z‖ ^ 2) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun k => by ring
    _ ≤ ∑ z, μ * l.card * ENNReal.ofReal (‖ψ z‖ ^ 2) := Finset.sum_le_sum fun z _ => by gcongr; exact pt z
    _ = _ := by rw [M_sum', Finset.mul_sum]
theorem M_scale_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (P : S.Basis → Prop) (ψ : S.Basis → ℂ) : M (scale w P ψ) ≤ M ψ :=
  ENNReal.ofReal_le_ofReal (mass_scale_le h0 h1 P ψ)
/-- A set drawn apart from a run that does not read it has weight at most μ q. -/
theorem wt2_apart {L C : σ → Q → Prop} {o c : Q → Bool} (hμ : ∀ s x, ∑' k, ω k * Textbook.ind (W · s x) k ≤ μ) {w : ℝ} (h0 : 0 ≤ w)
    (h1 : w ≤ 1) {t : Tree S Q R α} {q d n} (ht : t.Caps c (Law.Plain o · 1) q d n) (ψ s e) :
    ∑' k, ω k * wt2 E val h (W k) L C w t ψ s e ≤ μ * q * M ψ := by
  induction t generalizing q d n ψ s e with
  | ret a => simp [wt2]
  | draw p k ih =>
    simp only [wt2]; rw [wswap]
    exact (wsum_le fun y hy => ih y (ht y hy) ψ s e).trans (le_of_eq (psum_const p _))
  | ask x k ih =>
    simp only [wt2]
    by_cases a : C s x
    · simp [a]
    · simp only [a, if_false]; rw [wswap]
      exact (wsum_le fun r _ => ih _ (ht.2 _) ψ _ _).trans (le_of_eq (psum_const _ _))
  | act m op k ih =>
    simp only [wt2]
    rw [wsum_fin]
    refine (Finset.sum_le_sum fun i _ => ih i (ht.2 i) _ s e).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Textbook.M_op ht.1]
  | layer l f k ih =>
    simp only [wt2, wsum_add]
    have card := ht.2.1
    refine (add_le_add (apart_layer hμ s l f ψ) (ih ht.2.2.2 _ s e)).trans ?_
    have mm : M (shift l (adds val h f s e) (scale w (Meets (L s) l f) ψ)) ≤ M ψ := by
      rw [M, mass_shift]; exact M_scale_le h0 h1 _ _
    calc μ * l.card * M ψ + μ * ((q - l.card : ℕ) : ℝ≥0∞) * M (shift l (adds val h f s e) (scale w (Meets (L s) l f) ψ))
        ≤ μ * l.card * M ψ + μ * ((q - l.card : ℕ) : ℝ≥0∞) * M ψ := by gcongr
      _ = μ * q * M ψ := by rw [← add_mul, ← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' card]
/-- The classical calls of such a run meet the set with weight at most μ n. -/
theorem cnt2_apart {L C : σ → Q → Prop} {o c : Q → Bool} (hμ : ∀ s x, ∑' k, ω k * Textbook.ind (W · s x) k ≤ μ)
    (hc : ∀ k s x, W k s x → c x) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) {t : Tree S Q R α} {q d n}
    (ht : t.Caps c (Law.Plain o · 1) q d n) (ψ s e) :
    ∑' k, ω k * cnt2 E val h (W k) L C w t ψ s e ≤ μ * n * M ψ := by
  induction t generalizing q d n ψ s e with
  | ret a => simp [cnt2]
  | draw p k ih =>
    simp only [cnt2]; rw [wswap]
    exact (wsum_le fun y hy => ih y (ht y hy) ψ s e).trans (le_of_eq (psum_const p _))
  | ask x k ih =>
    simp only [cnt2, wsum_add]
    have hn := ht.1
    have first : ∑' j, ω j * (if W j s x then M ψ else 0) ≤ μ * ((c x).toNat : ℝ≥0∞) * M ψ := by
      by_cases cx : c x
      · have := hμ s x
        simp only [cx, Bool.toNat_true, Nat.cast_one, mul_one]
        calc _ = (∑' j, ω j * Textbook.ind (W · s x) j) * M ψ := by
              rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun j => by unfold Textbook.ind; split_ifs <;> simp
          _ ≤ μ * M ψ := by gcongr
      · have : ∀ j, ¬ W j s x := fun j w => cx (hc j s x w)
        simp [this]
    by_cases a : C s x
    · simp only [a, if_true, mul_zero, tsum_zero, add_zero]
      exact first.trans (by gcongr)
    · simp only [a, if_false]; rw [wswap]
      refine (add_le_add first ((wsum_le fun r _ => ih _ (ht.2 _) ψ _ _).trans (le_of_eq (psum_const _ _)))).trans (le_of_eq ?_)
      rw [← add_mul, ← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' hn]
  | act m op k ih =>
    simp only [cnt2]
    rw [wsum_fin]
    refine (Finset.sum_le_sum fun i _ => ih i (ht.2 i) _ s e).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Textbook.M_op ht.1]
  | layer l f k ih =>
    simp only [cnt2]
    refine (ih ht.2.2.2 _ s e).trans ?_
    have mm : M (shift l (adds val h f s e) (scale w (Meets (L s) l f) ψ)) ≤ M ψ := by
      rw [M, mass_shift]; exact M_scale_le h0 h1 _ _
    gcongr

/-- The weights are blind to a map of states that the host, the sets and the stops do not see. -/
theorem wt2_map {W L C : σ → Q → Prop} (φ : σ → σ) (hh : ∀ x s, h x (φ s) = Prod.map id φ <$> h x s)
    (hW : ∀ s x, W (φ s) x ↔ W s x) (hL : ∀ s x, L (φ s) x ↔ L s x) (hC : ∀ s x, C (φ s) x ↔ C s x) {w : ℝ}
    (t : Tree S Q R α) (ψ s e) : wt2 E val h W L C w t ψ (φ s) e = wt2 E val h W L C w t ψ s e := by
  have ad (f : S.X → Prog Q R S.V) (s e) : adds val h f (φ s) e = adds val h f s e := funext fun x => by
    simp only [adds, serve_state (h' := h) (e := φ) (fun x u => hh x u), Law.map_eq]
    rw [Law.bind_assoc]; rfl
  have me (P : σ → Q → Prop) (hP : ∀ s x, P (φ s) x ↔ P s x) (s l) (f : S.X → Prog Q R S.V) :
      Meets (P (φ s)) l f = Meets (P s) l f := funext fun z => propext (meets_iff (fun x => hP s x) l f z)
  induction t generalizing ψ s e with
  | ret a => rfl
  | draw p k ih => exact tsum_congr fun y => by rw [ih]
  | ask x k ih =>
    simp only [wt2, propext (hC s x)]
    split_ifs
    · rfl
    · rw [hh, lawWith_map]
      change avg _ _ = avg _ _
      rw [Textbook.avg_map]
      exact congrArg _ (funext fun r => ih _ _ _ _)
  | act m op k ih => exact Finset.sum_congr rfl fun i _ => ih i _ s e
  | layer l f k ih => simp only [wt2, me W hW, me L hL, ad, ih]
theorem cnt2_map {W L C : σ → Q → Prop} (φ : σ → σ) (hh : ∀ x s, h x (φ s) = Prod.map id φ <$> h x s)
    (hW : ∀ s x, W (φ s) x ↔ W s x) (hL : ∀ s x, L (φ s) x ↔ L s x) (hC : ∀ s x, C (φ s) x ↔ C s x) {w : ℝ}
    (t : Tree S Q R α) (ψ s e) : cnt2 E val h W L C w t ψ (φ s) e = cnt2 E val h W L C w t ψ s e := by
  have ad (f : S.X → Prog Q R S.V) (s e) : adds val h f (φ s) e = adds val h f s e := funext fun x => by
    simp only [adds, serve_state (h' := h) (e := φ) (fun x u => hh x u), Law.map_eq]
    rw [Law.bind_assoc]; rfl
  have me (P : σ → Q → Prop) (hP : ∀ s x, P (φ s) x ↔ P s x) (s l) (f : S.X → Prog Q R S.V) :
      Meets (P (φ s)) l f = Meets (P s) l f := funext fun z => propext (meets_iff (fun x => hP s x) l f z)
  induction t generalizing ψ s e with
  | ret a => rfl
  | draw p k ih => exact tsum_congr fun y => by rw [ih]
  | ask x k ih =>
    simp only [cnt2, propext (hC s x), propext (hW s x)]
    congr 1
    split_ifs
    · rfl
    · rw [hh, lawWith_map]
      change avg _ _ = avg _ _
      rw [Textbook.avg_map]
      exact congrArg _ (funext fun r => ih _ _ _ _)
  | act m op k ih => exact Finset.sum_congr rfl fun i _ => ih i _ s e
  | layer l f k ih => simp only [cnt2, me L hL, ad, ih]
/-- Stops that agree on the states of an invariant give the same weights there. -/
theorem wt2_congr {W L C W' L' C' : σ → Q → Prop} {I : σ → Prop} (hI : ∀ s x, I s → ¬ C s x → Leaves (fun r => I r.2) (h x s))
    (hW : ∀ s x, I s → (W s x ↔ W' s x)) (hL : ∀ s x, I s → (L s x ↔ L' s x))
    (hC : ∀ s x, I s → (C s x ↔ C' s x)) {w : ℝ} (t : Tree S Q R α) (ψ s e) (hs : I s) :
    wt2 E val h W L C w t ψ s e = wt2 E val h W' L' C' w t ψ s e := by
  induction t generalizing ψ s e with
  | ret a => rfl
  | draw p k ih => exact tsum_congr fun y => by rw [ih y ψ s e hs]
  | ask x k ih =>
    simp only [wt2]
    by_cases a : C s x
    · rw [if_pos a, if_pos ((hC s x hs).1 a)]
    · rw [if_neg a, if_neg fun b => a ((hC s x hs).2 b)]
      refine tsum_congr fun r => ?_
      by_cases hr : lawWith E (h x s) e r = 0
      · simp [hr]
      · rw [ih _ _ _ _ (of_leaves' (hI s x hs a) E e r hr)]
  | act m op k ih => exact Finset.sum_congr rfl fun i _ => ih i _ s e hs
  | layer l f k ih =>
    have m1 : Meets (W s) l f = Meets (W' s) l f := funext fun z => propext (meets_iff (fun x => hW s x hs) l f z)
    have m2 : Meets (L s) l f = Meets (L' s) l f := funext fun z => propext (meets_iff (fun x => hL s x hs) l f z)
    simp only [wt2, ih _ s e hs, m1, m2]
theorem cl2_congr {W L C W' L' C' : σ → Q → Prop} {I : σ → Prop} (hI : ∀ s x, I s → ¬ C s x → Leaves (fun r => I r.2) (h x s))
    (hW : ∀ s x, I s → (W s x ↔ W' s x)) (hL : ∀ s x, I s → (L s x ↔ L' s x))
    (hC : ∀ s x, I s → (C s x ↔ C' s x)) {w : ℝ} (t : Tree S Q R α) (ψ s e) (hs : I s) :
    cl2 E val h W L C w t ψ s e = cl2 E val h W' L' C' w t ψ s e := by
  induction t generalizing ψ s e with
  | ret a => rfl
  | draw p k ih => exact tsum_congr fun y => by rw [ih y ψ s e hs]
  | ask x k ih =>
    simp only [cl2]
    by_cases a : C s x
    · rw [if_pos a, if_pos ((hC s x hs).1 a), propext (hW s x hs)]
    · rw [if_neg a, if_neg fun b => a ((hC s x hs).2 b)]
      refine tsum_congr fun r => ?_
      by_cases hr : lawWith E (h x s) e r = 0
      · simp [hr]
      · rw [ih _ _ _ _ (of_leaves' (hI s x hs a) E e r hr)]
  | act m op k ih => exact Finset.sum_congr rfl fun i _ => ih i _ s e hs
  | layer l f k ih =>
    have m2 : Meets (L s) l f = Meets (L' s) l f := funext fun z => propext (meets_iff (fun x => hL s x hs) l f z)
    simp only [cl2, ih _ s e hs, m2]
/-- With no test, the set of the test and a host that agrees on the states of an invariant do not matter. -/
theorem cl2_one {h₀ : (x : Q) → σ → Prog G RG (R x × σ)} {W L L' C : σ → Q → Prop} {I : σ → Prop}
    (hI : ∀ s x, I s → ¬ C s x → Leaves (fun r => I r.2) (h x s)) (ag : ∀ s x, I s → h₀ x s = h x s) {o c : Q → Bool}
    {t : Tree S Q R α} {q d n} (ht : t.Caps c (Law.Plain o · 1) q d n) (ψ s e) (hs : I s) :
    cl2 E val h W L C 1 t ψ s e ≤ cl2 E val h₀ W L' C 1 t ψ s e := by
  induction t generalizing q d n ψ s e with
  | ret a => exact le_rfl
  | draw p k ih => exact wsum_le fun y hy => ih y (ht y hy) ψ s e hs
  | ask x k ih =>
    simp only [cl2]
    by_cases a : C s x
    · rw [if_pos a, if_pos a]
    · rw [if_neg a, if_neg a, ag s x hs]
      exact wsum_le fun r hr => ih _ (ht.2 _) _ _ _ (of_leaves' (hI s x hs a) E e r hr)
  | act m op k ih => exact Finset.sum_le_sum fun i _ => ih i (ht.2 i) _ s e hs
  | layer l f k ih =>
    have ad : adds val h₀ f s e = adds val h f s e := funext fun y => by
      simp only [adds, serve_congr (P := fun _ => False) (fun x _ => ag s x hs) (ht.1 y) fun ⟨_, _, _, u⟩ => u]
    simp only [cl2, scale_one, ad]
    exact ih ht.2.2.2 _ s e hs
/-- The reporter's weights may be changed on outputs that meet no call of the set, and off an invariant. -/
theorem report_congr {cl : Bool} {T stop : σ → Q → Prop} {I : σ → Prop} (hI : ∀ s x, I s → ¬ T s x → ¬ stop s x → Leaves (fun r => I r.2) (h x s))
    {φ φ' : Option (Set Q × σ) → ℝ≥0∞} (hn : φ none = φ' none)
    (hs : ∀ X s, I s → (∃ x ∈ X, T s x) → φ (some (X, s)) = φ' (some (X, s))) {w : ℝ} (t : Tree S Q R α) (ψ s e) (hs0 : I s) :
    fm E val (wreport h cl T stop w t s) φ ψ e = fm E val (wreport h cl T stop w t s) φ' ψ e := by
  induction t generalizing ψ s e with
  | ret a => simp only [wreport, fm_ret, hn]
  | draw p k ih => simp only [wreport, fm_draw, ih _ _ s e hs0]
  | ask x k ih =>
    simp only [wreport]
    split_ifs with a a' b
    · simp only [fm_ret]; rw [hs _ s hs0 ⟨x, Set.mem_singleton x, a⟩]
    · simp only [fm_ret, hn]
    · simp only [fm_ret, hn]
    · rw [fm_after, fm_after]
      refine tsum_congr fun r => ?_
      by_cases hr : lawWith E (h x s) e r = 0
      · simp [hr]
      · rw [ih _ _ _ _ (of_leaves' (hI s x hs0 a b) E e r hr)]
  | act m op k ih => simp only [wreport, fm_act, ih _ _ s e hs0]
  | layer l f k ih =>
    rw [wreport, fm_act, fm_act, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [fm_layer, fm_act, fm_ret, ih _ s e hs0]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases a : ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (T s) l f z
    · obtain ⟨z, ez, u, hu, x, k', e', hx⟩ := a
      have mem : x ∈ {x | ∃ z, (Fintype.equivFin S.Basis z).castSucc = o ∧ Meets (· = x) l f z} := ⟨z, ez, u, hu, x, k', e', rfl⟩
      rw [hs _ s hs0 ⟨x, mem, hx⟩]
    · have : Textbook.measure S o *ᵥ (trial w (Meets (T s) l f) 1 *ᵥ ψ) = 0 := funext fun z => by
        rw [trial_one, Textbook.measure, mulVec_diagonal]
        split_ifs with b
        · simp only [Pi.smul_apply, cut, smul_eq_mul]; rw [if_neg fun c => a ⟨z, b, c⟩]; simp
        · simp
      simp [this, M, mass]
end
end Quantum.Weak
