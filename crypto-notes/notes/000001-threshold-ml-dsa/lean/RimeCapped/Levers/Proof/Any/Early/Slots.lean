import RimeCapped.Levers.Proof.Any.Early.Step
import RimeCapped.Levers.Proof.Any.Joint.Main
import RimeCapped.Levers.Proof.Any.Copy.Late
import RimeCapped.Levers.Proof.Early.EarlyLate
/-! # The early box against the late box, and Lemma 4 -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function MeasureTheory Real Common Levers.Row Any.Early
open RimeCapped.Early (alone law_beside)
open RimeCapped.Any (veiled beneath_veiled)
open scoped ENNReal

/-- The early and the late box on one source. -/
def EarlyLate : Prop := ∀ G κ ℓ, Fit G κ ℓ → ∀ A, Good G.ρ κ A → ∀ S : Source G, S.Stable → (S.e, S.N) ∈ [(0, G.Ns), (G.ρ.η, G.Ns')] →
  ∀ (p : Box.Player G Prop) T, let k := exp ((2 ^ 22 + 2) * (holders G * G.ρ.Qa) * (κ.e1 - 1))
    odds (Box.run false S A p) T ≤ k * (odds (Box.run true S A p) T + stopTerm G) ∧
    odds (Box.run true S A p) T ≤ k * odds (Box.run false S A p) T + stopTerm G
theorem stopTerm_nonneg (G : Sharing) : 0 ≤ stopTerm G := by unfold stopTerm; positivity

theorem earlyLate : EarlyLate := by
  intro G κ ℓ f A g S st m p T k
  have h1 := f.row.1.one_le_e1
  have h2 : 1 ≤ 1 + 2 ^ 22 * (κ.e1 - 1) := le_add_of_nonneg_right (mul_nonneg (by norm_num) (sub_nonneg.2 h1))
  have h3 : 1 ≤ ENNReal.ofReal κ.e1 * .ofReal (1 + 2 ^ 22 * (κ.e1 - 1)) := one_le_mul (ENNReal.one_le_ofReal.2 h1) (ENNReal.one_le_ofReal.2 h2)
  let U : Finset (Name G) := G.C.1ᶜ ×ˢ range G.ρ.Qa
  have hU : #U = holders G * G.ρ.Qa := by
    have := f.sizes.1; have := f.sizes.2.1
    rw [card_product, card_range, card_compl, G.C.2, Fintype.card_fin, holders]; congr 1; omega
  let s₀ : Box.State S := ⟨fun _ => .empty, fun _ => none, fun _ => none, S.start⟩
  have near := beneath_veiled (touch S) (obs S A) (fin S) (Early.late S A) (K := factor κ.e1 _) (E := error)
    (Inv := fun i u => Fine A _ i.1 i.2 u.1 u.2) (fun i => one_le_mul (one_le_pow₀ (ENNReal.one_le_ofReal.2 h1)) (one_le_pow₀ h3))
    (fun x u i h => Early.step h1 h3 st (reads f g m) h x) (alone p T) s₀ (fun _ => PMF.pure (0, none)) (U, U)
    ⟨fun n a _ b => ⟨mem_product.2 ⟨mem_compl.2 a, mem_range.2 b⟩, mem_product.2 ⟨mem_compl.2 a, mem_range.2 b⟩⟩, fun _ h => (nomatch h),
      fun _ _ h => absurd h (notMem_empty _), fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ h => nomatch h⟩
  have early (v) : (lawWith (veiled (touch S) (obs S A) (fin S)) (alone p T) (s₀, v)).map Prod.fst = law (Box.run true S A p) T := by
    rw [lawWith_early A s₀ v _ (fun _ _ h => nomatch h), Box.run, law_beside]; rfl
  have hk : factor κ.e1 (.ofReal κ.e1 * .ofReal (1 + 2 ^ 22 * (κ.e1 - 1))) (U, U) ≤ .ofReal k := by
    rw [factor, hU, ← mul_pow, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ (exp (κ.e1 - 1) * (exp (κ.e1 - 1) * exp (2 ^ 22 * (κ.e1 - 1)))) ^ (holders G * G.ρ.Qa) := by
          gcongr <;> linarith [add_one_le_exp (κ.e1 - 1), add_one_le_exp (2 ^ 22 * (κ.e1 - 1))]
      _ = k := by rw [← exp_add, ← exp_add, ← exp_nat_mul]; congr 1; push_cast; ring
  have he : error (U, U) = .ofReal (stopTerm G) := by
    rw [error, hU, stopTerm, div_eq_mul_one_div (_ * _ : ℝ), ENNReal.ofReal_mul (by positivity), ← Nat.cast_mul, ENNReal.ofReal_natCast]
  simp only [early, PMF.bind_const] at near
  rw [lawWith_late, ← law_beside] at near
  have near := near.mono hk he.le ind ind_le_one
  rw [mean_ind_true, mean_ind_true] at near
  have k0 : 0 ≤ k := (exp_pos _).le
  refine ⟨?_, ?_⟩
  · have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩)) near.2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal k0,
      ENNReal.toReal_ofReal (stopTerm_nonneg G)] at this
  · have := toReal_le_mul_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top near.1
    rwa [ENNReal.toReal_ofReal k0, ENNReal.toReal_ofReal (stopTerm_nonneg G)] at this

theorem own_stable (G : Sharing) (x φ : Centre) : (own G x φ).Stable := fun _ _ _ _ _ => ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, rfl⟩
theorem copy_stable (G : Sharing) (V φ : Centre) (ω : Tape G) : (copy G V φ ω).Stable := fun _ _ _ _ _ =>
  ⟨fun h => by simp only [copy, update_of_ne h.symm], fun _ _ _ _ _ => rfl, rfl⟩

/-- **Lemma 4.** -/
theorem slots : Slots := by
  intro G κ ℓ f A g x φ p T late early m
  have h1 := sub_nonneg.2 f.row.1.one_le_e1
  have s0 := stopTerm_nonneg G
  have o0 (p : P Prop) : 0 ≤ odds p T := ENNReal.toReal_nonneg
  set k := exp ((2 ^ 22 + 2) * (holders G * G.ρ.Qa) * (κ.e1 - 1)) with hk
  set k' := exp (holders G * G.ρ.Qa * (κ.e1 - 1)) with hk'
  have k0 : 0 ≤ k := (exp_pos _).le
  have k1 : 1 ≤ k' := one_le_exp (by positivity)
  have kk : k * k' ≤ boxFactor κ G := by
    rw [hk, hk', ← exp_add, boxFactor]
    exact exp_le_exp.2 (by nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (holders G)) (Nat.cast_nonneg (α := ℝ) G.ρ.Qa)) h1])
  have k2 : k ≤ boxFactor κ G := (le_mul_of_one_le_right k0 k1).trans kk
  rcases List.mem_pair.1 m with rfl | rfl
  · obtain ⟨a, b⟩ := earlyLate G κ ℓ f A g _ (own_stable G x φ) (List.mem_cons_self ..) p T
    exact ⟨a.trans (mul_le_mul_of_nonneg_right k2 (add_nonneg (o0 _) s0)), b.trans (by gcongr; exact o0 _)⟩
  have : IsProbabilityMeasure (standard.prod (tapes G)) := by unfold tapes Levers.tapes standard normal; infer_instance
  obtain ⟨a, b⟩ := lateCopy G κ ℓ f A g x φ p T
  have near (ω : Centre × Tape G) :=
    earlyLate G κ ℓ f A g _ (copy_stable G (noisy (pooled G) x ω.1) φ ω.2) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) p T
  have fin (F : Centre × Tape G → PMF Prop) : ∫⁻ ω, F ω True ∂standard.prod (tapes G) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun ω => PMF.coe_le_one _ _).trans (by simp))
  have lift (F F' : Centre × Tape G → PMF Prop) {e : ℝ} (he : 0 ≤ e) (h : ∀ ω, (F ω True).toReal ≤ k * (F' ω True).toReal + e) :
      (∫⁻ ω, F ω True ∂standard.prod (tapes G)).toReal ≤ k * (∫⁻ ω, F' ω True ∂standard.prod (tapes G)).toReal + e := by
    have : ∫⁻ ω, F ω True ∂standard.prod (tapes G) ≤ .ofReal k * ∫⁻ ω, F' ω True ∂standard.prod (tapes G) + .ofReal e := by
      refine (lintegral_mono fun ω => le_of_toReal_le (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) k0 he (h ω)).trans_eq ?_
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
    have := toReal_le_mul_add (fin F') ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top this
    rwa [ENNReal.toReal_ofReal k0, ENNReal.toReal_ofReal he] at this
  have a := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin _)) a
  have b := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) b
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans k1)] at a b
  have c := lift _ _ (mul_nonneg k0 s0) fun ω => (near ω).1.trans_eq (mul_add _ _ _)
  have d := lift _ _ s0 fun ω => (near ω).2
  refine ⟨?_, ?_⟩
  · calc _ ≤ k' * (k * onCopy A x φ p T + k * stopTerm G) := a.trans (mul_le_mul_of_nonneg_left c (zero_le_one.trans k1))
      _ = k * k' * (onCopy A x φ p T + stopTerm G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right kk (add_nonneg ENNReal.toReal_nonneg s0)
  · calc _ ≤ k * (k' * late) + stopTerm G := d.trans (add_le_add_left (mul_le_mul_of_nonneg_left b k0) _)
      _ ≤ _ := by rw [← mul_assoc]; gcongr; exact o0 _
end RimeCapped.Levers.Any
