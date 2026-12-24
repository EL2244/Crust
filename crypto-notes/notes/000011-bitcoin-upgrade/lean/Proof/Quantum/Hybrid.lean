import Proof.Quantum.Run
/-! The hybrid bound: two worlds end at a squared distance of at most `4 q w`, where `w` is the weight that the queries
of the second put on the inputs at which the worlds differ. It is stated for all inequalities that the distance carries. -/
open ENNReal Matrix Sylvanite Sylvanite.Quantum
namespace Upgrade.Run
variable {Q Y σ α : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q}

theorem sq_add_le {a b D E : ℝ≥0∞} (c : ℕ) (h : a ^ 2 ≤ c * D) (k : b ^ 2 ≤ E) : (a + b) ^ 2 ≤ (c + 1) * (D + E) := by
  by_cases t : D + E = ⊤
  · rw [t, ENNReal.mul_top (by simp)]; exact le_top
  obtain ⟨tD, tE⟩ := not_or.1 (mt ENNReal.add_eq_top.2 t)
  have ta : a ≠ ⊤ := fun e => by
    rw [e, top_pow two_ne_zero] at h; exact ENNReal.mul_ne_top (by simp) tD (top_le_iff.1 h)
  have tb : b ≠ ⊤ := fun e => by rw [e, top_pow two_ne_zero] at k; exact tE (top_le_iff.1 k)
  lift a to NNReal using ta; lift b to NNReal using tb; lift D to NNReal using tD; lift E to NNReal using tE
  have h' : (a : ℝ) ^ 2 ≤ c * D := by exact_mod_cast h
  have k' : (b : ℝ) ^ 2 ≤ E := by exact_mod_cast k
  have : 2 * (a : ℝ) * b ≤ D + c * E := by
    refine le_of_sq_le_sq (b := (D : ℝ) + c * E) ?_ (by positivity)
    have := mul_le_mul h' k' (by positivity) (by positivity)
    nlinarith [sq_nonneg ((D : ℝ) - c * E)]
  have : ((a : ℝ) + b) ^ 2 ≤ (c + 1) * (D + E) := by nlinarith
  exact_mod_cast this

theorem nsq_query (q : Query R M) (H H' : ∀ q, R q) {f : Q → ℝ≥0∞} (h : ∀ x, H x ≠ H' x → 1 ≤ f x) (ψ : Vec M.W) :
    nsq (permLin (q.σ H) ψ - permLin (q.σ H') ψ) ≤ 4 * mass q f ψ := by
  have m : ∀ G, mass q f ψ = ∑ w, (q.at' w).elim 0 f * ‖ψ ((q.σ G).symm w)‖ₑ ^ 2 := fun G => by
    rw [mass, ← Equiv.sum_comp (q.σ G).symm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← q.keeps G, Equiv.apply_symm_apply]
  have e : 4 * mass q f ψ = 2 * mass q f ψ + 2 * mass q f ψ := by ring
  rw [e]; nth_rw 1 [m H]; rw [m H', nsq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases b : ∀ x, q.at' w = some x → H x = H' x
  · have : (q.σ H').symm w = (q.σ H).symm w := by
      rw [Equiv.symm_apply_eq, ← q.reads H H', Equiv.apply_symm_apply]
      intro x hx; rw [← q.keeps H, Equiv.apply_symm_apply] at hx; exact b x hx
    simp [permLin, LinearMap.funLeft_apply, this]
  · push Not at b
    obtain ⟨x, hx, ne⟩ := b
    have p := nsq_par (fun _ : Unit => ψ ((q.σ H).symm w)) fun _ => ψ ((q.σ H').symm w)
    simp only [nsq, Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply] at p
    refine (le_add_self.trans_eq p).trans ?_
    simp only [hx, Option.elim]
    gcongr <;> exact le_mul_of_one_le_left' (h x ne)

variable {X X' : World R RY σ} {w : Y → ℕ} {u u' v v' : α → σ → ℝ≥0∞} {C : ℝ≥0∞} {fq : σ → Q → ℝ≥0∞} {fc : σ → Y → ℝ≥0∞}

theorem hybrid_from (hq : ∀ s x, X.O s x ≠ X'.O s x → 1 ≤ fq s x) (hc : ∀ s y, X.g y s ≠ X'.g y s → 1 ≤ fc s y ∧ 1 ≤ w y)
    (leaf : ∀ a s (x y : ℂ), u a s * ‖x‖ₑ ^ 2 + u' a s * ‖y‖ₑ ^ 2 ≤ v a s * ‖x‖ₑ ^ 2 + v' a s * ‖y‖ₑ ^ 2 + C * ‖x - y‖ₑ ^ 2)
    {A : Prog R M Y RY α} {n : ℕ} (h : A.Cost (weight 1 w) n) (s : σ) (ψ ψ' : Vec M.W) (c : ℕ) (D : ℝ≥0∞)
    (hD : nsq (ψ - ψ') ≤ c * D) :
    fin X u A s ψ + fin X' u' A s ψ' ≤ fin X v A s ψ + fin X' v' A s ψ' + C * ((n + c) * (D + 4 * hits X' fq fc A s ψ')) := by
  induction h generalizing s ψ ψ' c D with
  | pure a n =>
    have : C * nsq (ψ - ψ') ≤ C * ((n + c) * (D + 4 * hits X' fq fc (.pure a : Prog R M Y RY α) s ψ')) := by
      gcongr; exact hD.trans (mul_le_mul' le_add_self le_self_add)
    refine le_trans ?_ (add_le_add_right this _)
    simp only [tot, nsq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => leaf a s _ _
  | sample p k n _ ih =>
    simp only [tot, ← ex_add]
    refine (ex_mono p fun b _ => ih b s ψ ψ' c D hD).trans_eq ?_
    simp only [ex_add, ex_const_mul, ex_const]
  | query x k n _ ih =>
    rcases x with (J | q) | y
    · have a : ∀ i, nsq (J.K i *ᵥ ψ - J.K i *ᵥ ψ') ≤ c * (nsq (J.K i *ᵥ (ψ - ψ')) / c) := fun i => by
        rcases Nat.eq_zero_or_pos c with rfl | p
        · have : ψ - ψ' = 0 := nsq_eq_zero.1 (by simpa using hD)
          rw [← mulVec_sub, this]; simp [nsq]
        · rw [ENNReal.mul_div_cancel (by simpa using p.ne') (by simp), mulVec_sub]
      have b : ∑ i, nsq (J.K i *ᵥ (ψ - ψ')) / c ≤ D := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, nsq_act]
        rw [← div_eq_mul_inv]; exact ENNReal.div_le_of_le_mul' hD
      simp only [tot, ← Finset.sum_add_distrib]
      refine (Finset.sum_le_sum fun i _ => ih i s _ _ c _ (a i)).trans ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, weight, zero_add]
      gcongr
    · have a : nsq (permLin (q.σ (X.O s)) ψ - permLin (q.σ (X'.O s)) ψ') ≤ (c + 1 : ℕ) * (D + 4 * mass q (fq s) ψ') := by
        have e : permLin (q.σ (X.O s)) ψ - permLin (q.σ (X'.O s)) ψ' = permLin (q.σ (X.O s)) (ψ - ψ') +
            (permLin (q.σ (X.O s)) ψ' - permLin (q.σ (X'.O s)) ψ') := by rw [map_sub]; abel
        rw [e]; push_cast
        refine (le_sq_of_rt_le (rt_nsq_add _ _)).trans (sq_add_le c ?_ ?_)
        · rwa [rt_sq, nsq_perm]
        · rw [rt_sq]; exact nsq_query q _ _ (hq s) ψ'
      simp only [tot, Pi.zero_apply, mass_zero, zero_add]
      refine (ih () s _ _ _ _ a).trans_eq ?_
      simp only [weight]; push_cast; ring
    · simp only [tot, Pi.zero_apply, zero_mul, zero_add, weight]
      by_cases e : X.g y s = X'.g y s
      · rw [e]
        refine (ih _ _ ψ ψ' c D hD).trans ?_
        push_cast; gcongr <;> exact le_add_self
      obtain ⟨f1, w1⟩ := hc s y e
      have one : ∀ (Z : World R RY σ) (a b : α → σ → ℝ≥0∞), (∀ x s, a x s ≤ b x s + C) → ∀ (B : Prog R M Y RY α) s φ,
          fin Z a B s φ ≤ fin Z b B s φ + C * nsq φ := fun Z a b hab B s φ => by
        have := tot_add (X := Z) (fd := b) (fd' := fun _ _ => C) (fq := 0) (fq' := 0) (fc := 0) (fc' := 0) B s φ
        exact ((tot_mono' hab (by simp) (by simp) B s φ).trans_eq this).trans
          (add_le_add_right (fin_le (fun _ _ => le_rfl) B s φ) _)
      have l := one X u v (fun a s => by simpa using leaf a s 1 0) (k (X.g y s).1) (X.g y s).2 ψ
      have r := one X' u' v' (fun a s => by simpa using leaf a s 0 1) (k (X'.g y s).1) (X'.g y s).2 ψ'
      have d : nsq ψ + nsq ψ' ≤ (c + 1) * (D + 4 * nsq ψ') := by
        refine le_trans ?_ (sq_add_le (a := rt (nsq (ψ - ψ'))) (b := 2 * rt (nsq ψ')) c (by rwa [rt_sq])
          (by rw [mul_pow, rt_sq]; norm_num))
        have t := rt_nsq_add (ψ - ψ') ψ'
        rw [sub_add_cancel] at t
        calc nsq ψ + nsq ψ' ≤ (rt (nsq ψ) + rt (nsq ψ')) ^ 2 := by
              rw [add_sq, rt_sq, rt_sq]; gcongr; exact le_self_add
          _ ≤ (rt (nsq (ψ - ψ')) + rt (nsq ψ') + rt (nsq ψ')) ^ 2 := by gcongr
          _ = _ := by ring
      refine (add_le_add l r).trans ?_
      rw [add_add_add_comm, ← mul_add]
      gcongr
      refine d.trans (mul_le_mul' ?_ ?_)
      · rw [add_comm]; gcongr; exact_mod_cast w1.trans le_self_add
      · gcongr; exact (le_mul_of_one_le_left' f1).trans le_self_add

/-- The hybrid bound. -/
theorem hybrid (hq : ∀ s x, X.O s x ≠ X'.O s x → 1 ≤ fq s x) (hc : ∀ s y, X.g y s ≠ X'.g y s → 1 ≤ fc s y ∧ 1 ≤ w y)
    (leaf : ∀ a s (x y : ℂ), u a s * ‖x‖ₑ ^ 2 + u' a s * ‖y‖ₑ ^ 2 ≤ v a s * ‖x‖ₑ ^ 2 + v' a s * ‖y‖ₑ ^ 2 + C * ‖x - y‖ₑ ^ 2)
    {A : Prog R M Y RY α} {n : ℕ} (h : A.Cost (weight 1 w) n) (s : σ) (ψ : Vec M.W) :
    fin X u A s ψ + fin X' u' A s ψ ≤ fin X v A s ψ + fin X' v' A s ψ + C * (4 * n * hits X' fq fc A s ψ) :=
  (hybrid_from hq hc leaf h s ψ ψ 0 0 (by simp [nsq])).trans_eq (by push_cast; ring)

end Upgrade.Run
