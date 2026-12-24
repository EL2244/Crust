import Quantum.Proof.HideNamesBase
import Common.Prog
import Common.Oracle
/-! # Names: the weights of hit slots and of bad calls are at most means of naming programs -/
noncomputable section
namespace Quantum.Hiding.Naming
open Classical Common Matrix
open scoped ENNReal
variable {Q N α σ : Type} {R : Q → Type} {S : Regs}
variable (h : (x : Q) → σ → PMF (R x × σ)) (val : σ → Prog Q R S.V → S.V) (χ : Option N × σ → ℝ≥0∞)

/-- The part of a slot's weight is at most the mean of the naming programs on the measured basis state. -/
theorem part_le (ψ : S.Basis → ℂ) (P : S.Basis → Prop) (J : ℕ) (F : ℕ → S.Basis → ℝ≥0∞)
    (hF : ∀ z, P z → 1 ≤ ∑ i ∈ Finset.range J, F i z) :
    part P ψ ≤ ∑ i ∈ Finset.range J, (∑' y, measured ψ y * y.elim 0 (F i)) * .ofReal (mass ψ) := by
  have e (i : ℕ) : (∑' y, measured ψ y * y.elim 0 (F i)) * .ofReal (mass ψ) = ∑ z, .ofReal (‖ψ z‖ ^ 2) * F i z := by
    rw [tsum_fintype, Fintype.sum_option, add_mul, Finset.sum_mul]
    simp only [Option.elim, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_comm (measured ψ (some z)), mul_assoc, measured_some, mul_comm]
  simp_rw [e]
  rw [Finset.sum_comm, part, ENNReal.ofReal_sum_of_nonneg fun z _ => by split_ifs <;> simp]
  refine Finset.sum_le_sum fun z _ => ?_
  split_ifs with hz
  · rw [← Finset.mul_sum]
    calc ENNReal.ofReal (‖ψ z‖ ^ 2) = .ofReal (‖ψ z‖ ^ 2) * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr; exact hF z hz
  · simp

theorem hits_le (hit : σ → Prog Q R S.V → Prop) (J : ℕ) (pick : ℕ → Prog Q R S.V → Prog Q R (Option N)) {o ok}
    (hv : ∀ f s, ok f → lawWith h f s = .pure (val s f, s))
    (hp : ∀ s f, ok f → hit s f → 1 ≤ ∑ i ∈ Finset.range J, mean h (pick i f) s χ) (t : Tree S Q R α) :
    ∀ ψ s q d n, t.Caps o ok q d n →
      hits h val hit t ψ s ≤ ∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J, mean h (atSlot (pick i) t ψ c) s χ * .ofReal (mass ψ) := by
  induction t with
  | ret a => intro ψ s q d n _; simp [hits]
  | draw p k ih =>
    intro ψ s q d n ht
    simp only [hits, atSlot, mean_draw]
    rw [← tsum_mul_sums]
    refine ENNReal.tsum_le_tsum fun b => ?_
    by_cases hb : b ∈ p.support
    · gcongr; exact ih b ψ s q d n (ht b hb)
    · simp [(PMF.apply_eq_zero_iff p b).2 hb]
  | ask x k ih =>
    intro ψ s q d n ht
    simp only [hits, atSlot, mean_ask]
    rw [← tsum_mul_sums (fun r : R x × σ => h x s r)]
    exact ENNReal.tsum_le_tsum fun r => by gcongr; exact ih r.1 ψ r.2 q d _ (ht.2 r.1)
  | act m op k ih =>
    intro ψ s q d n ht
    simp only [hits, atSlot, mean_draw, tsum_fintype]
    calc ∑ o, hits h val hit (k o) (op o *ᵥ ψ) s
        ≤ ∑ o, ∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J,
            mean h (atSlot (pick i) (k o) (op o *ᵥ ψ) c) s χ * .ofReal (mass (op o *ᵥ ψ)) :=
          Finset.sum_le_sum fun o _ => ih o _ s q d n (ht.2 o)
      _ = _ := by
        simp_rw [← born_mul_mass ht.1 ψ]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun o _ => by ring
  | layer l f k ih =>
    intro ψ s q d n ht
    obtain ⟨hok, hq, -, hk⟩ := ht
    have pure_f : ∀ x, lawWith h (f x) s = .pure (val s (f x), s) := fun x => hv (f x) s (hok x)
    have split : q = l.card + (q - l.card) := (Nat.add_sub_cancel' hq).symm
    conv_rhs => rw [split, Finset.sum_range_add]
    simp only [hits]
    refine add_le_add ?_ ?_
    · -- the slots of this layer
      rw [← Finset.sum_coe_sort l]
      rw [← Equiv.sum_comp l.equivFin.symm]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun c _ => ?_
      simp only [atSlot, dif_pos c.isLt, mean_draw]
      refine part_le ψ _ J (fun i z => mean h (pick i (f (z.1 (l.equivFin.symm ⟨c, c.isLt⟩)))) s χ)
        (fun z hz => hp s _ (hok _) hz) |>.trans ?_
      refine Finset.sum_le_sum fun i _ => ?_
      gcongr with y
      cases y with
      | none => simp
      | some z => exact le_rfl
    · -- the later layers
      have e (c : ℕ) (i : ℕ) : mean h (atSlot (pick i) (.layer l f k) ψ (l.card + c)) s χ =
          mean h (atSlot (pick i) k (shift l (fun x => val s (f x)) ψ) c) s χ := by
        simp only [atSlot, show ¬ (l.card + c < l.card) by omega, dite_false, Nat.add_sub_cancel_left]
        exact mean_every_bind h f _ _ s χ pure_f
      simp_rw [e]
      have := ih (shift l (fun x => val s (f x)) ψ) s (q - l.card) _ n hk
      rwa [mass_shift] at this

theorem lost_le (bad : σ → Q → Prop) (name : Q → Option N) {o ok}
    (hv : ∀ f s, ok f → lawWith h f s = .pure (val s f, s))
    (hb : ∀ s x, bad s x → o x ∧ 1 ≤ χ (name x, s)) (t : Tree S Q R α) :
    ∀ ψ s q d n, t.Caps o ok q d n →
      lost h val bad t ψ s ≤ ∑ c ∈ Finset.range n, mean h (atCall o name t ψ c) s χ * .ofReal (mass ψ) := by
  induction t with
  | ret a => intro ψ s q d n _; simp [lost]
  | draw p k ih =>
    intro ψ s q d n ht
    simp only [lost, atCall, mean_draw]
    rw [← tsum_mul_sum]
    refine ENNReal.tsum_le_tsum fun b => ?_
    by_cases hb' : b ∈ p.support
    · gcongr; exact ih b ψ s q d n (ht b hb')
    · simp [(PMF.apply_eq_zero_iff p b).2 hb']
  | ask x k ih =>
    intro ψ s q d n ht
    obtain ⟨hn, hk⟩ := ht
    cases hox : o x with
    | false =>
      have nb : ¬ bad s x := fun hbad => by simpa [hox] using (hb s x hbad).1
      simp only [lost, nb, if_false, zero_add]
      have e (c : ℕ) : atCall o name (.ask x k) ψ c = .ask x fun r => atCall o name (k r) ψ c := by
        simp [atCall, hox]
      simp_rw [e, mean_ask]
      rw [← tsum_mul_sum (fun r : R x × σ => h x s r)]
      refine ENNReal.tsum_le_tsum fun r => ?_
      gcongr
      have := ih r.1 ψ r.2 q d _ (hk r.1)
      simpa [hox] using this
    | true =>
      have n1 : 1 ≤ n := by simpa [hox] using hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finset.sum_range_succ']
      simp only [lost]
      rw [add_comm]
      refine add_le_add ?_ ?_
      · have e (c : ℕ) : atCall o name (.ask x k) ψ (c + 1) = .ask x fun r => atCall o name (k r) ψ c := by
          simp [atCall, hox]
        simp_rw [e, mean_ask]
        rw [← tsum_mul_sum (fun r : R x × σ => h x s r)]
        refine ENNReal.tsum_le_tsum fun r => ?_
        gcongr
        have := ih r.1 ψ r.2 q d _ (hk r.1)
        simpa [hox] using this
      · have e : atCall o name (.ask x k) ψ 0 = .ret (name x) := by simp [atCall, hox]
        rw [e, mean_ret]
        split_ifs with hbad
        · calc ENNReal.ofReal (mass ψ) = 1 * .ofReal (mass ψ) := (one_mul _).symm
            _ ≤ _ := by gcongr; exact (hb s x hbad).2
        · simp
  | act m op k ih =>
    intro ψ s q d n ht
    simp only [lost, atCall, mean_draw, tsum_fintype]
    calc ∑ o, lost h val bad (k o) (op o *ᵥ ψ) s
        ≤ ∑ o, ∑ c ∈ Finset.range n, mean h (atCall _ name (k o) (op o *ᵥ ψ) c) s χ * .ofReal (mass (op o *ᵥ ψ)) :=
          Finset.sum_le_sum fun o _ => ih o _ s q d n (ht.2 o)
      _ = _ := by
        simp_rw [← born_mul_mass ht.1 ψ]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun o _ => by ring
  | layer l f k ih =>
    intro ψ s q d n ht
    obtain ⟨hok, -, -, hk⟩ := ht
    have pure_f : ∀ x, lawWith h (f x) s = .pure (val s (f x), s) := fun x => hv (f x) s (hok x)
    simp only [lost]
    have e (c : ℕ) : mean h (atCall o name (.layer l f k) ψ c) s χ =
        mean h (atCall o name k (shift l (fun x => val s (f x)) ψ) c) s χ := by
      simp only [atCall]
      exact mean_every_bind h f _ _ s χ pure_f
    simp_rw [e]
    have := ih (shift l (fun x => val s (f x)) ψ) s _ _ n hk
    rwa [mass_shift] at this

theorem _root_.Quantum.Hiding.names : Names := by
  intro Q N α σ R S t o ok q d n h val χ ψ s ht hv
  exact ⟨fun hit J pick hp => hits_le h val χ hit J pick hv hp t ψ s q d n ht,
    fun bad name hb => lost_le h val χ bad name hv hb t ψ s q d n ht⟩
end Quantum.Hiding.Naming
