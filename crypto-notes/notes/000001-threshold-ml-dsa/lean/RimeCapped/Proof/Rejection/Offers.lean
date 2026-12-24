import RimeCapped.Proof.Rejection.Claims
import RimeCapped.Proof.BasicsGrid
/-! # All sets of places are equally likely

A permutation of the places that keeps each row moves uniform values and keys to uniform values and keys, keeps the score, and moves the chosen set. -/
noncomputable section
namespace RimeCapped.Reject
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row}

/-- The places that fewer than m places of their row outrank. -/
def chosen (b : ρ.Low) (keys : ρ.Keys) : Finset Place :=
  let rank (p : Place) : ℤ := ρ.nK * ρ.gain (b p) - (keys p).val
  {p | #{p' : Place | p'.divNat = p.divNat ∧ rank p < rank p'} < ρ.m}
/-- The values b and the keys meet (C4) and give the set I. -/
def Gives (I : Places ρ.m) (u : ρ.Low × ρ.Keys) : Prop := ∑ p, ρ.score (u.1 p) ≤ ρ.S0 ∧ chosen u.1 u.2 = I.1
/-- What an offset adds to the values modulo L. -/
def added (A : Mat) (e : Fin ρ.J) : ρ.Low := fun p => ((moved A e p + ρ.dA / 2) / ρ.dA : ℕ)
theorem places_elim (A : Mat) (x : ρ.Low) (keys : ρ.Keys) (e : Fin ρ.J) (G : Places ρ.m → ℝ≥0∞) :
    (places A x keys e).elim 0 G ≤ ∑ I, G I * ind (Gives I (added A e + x, keys)) := by
  rw [add_comm (added A e) x]
  rcases h : places A x keys e with _ | I
  · exact zero_le
  · refine le_trans (le_of_eq ?_) (single_le_sum (f := fun I => G I * ind (Gives I (x + added A e, keys))) (fun _ _ => zero_le) (mem_univ I))
    unfold places at h
    dsimp only at h
    split_ifs at h with c
    rw [ind_pos ⟨c.1, congrArg Subtype.val (Option.some.inj h)⟩, mul_one, Option.elim_some]

/-! ## Permutations that keep each row -/
theorem mem_chosen_comp (σ : Equiv.Perm Place) (hσ : ∀ p, (σ p).divNat = p.divNat) (b : ρ.Low) (keys : ρ.Keys) (p : Place) :
    p ∈ chosen (b ∘ σ) (keys ∘ σ) ↔ σ p ∈ chosen b keys := by
  simp only [chosen, mem_filter, mem_univ, true_and]
  rw [card_equiv σ fun p' => ?_]
  simp only [mem_filter, mem_univ, true_and, hσ, comp_apply]
theorem exists_perm {m : ℕ} (I J : Places m) : ∃ σ : Equiv.Perm Place, (∀ p, (σ p).divNat = p.divNat) ∧ ∀ p, σ p ∈ J.1 ↔ p ∈ I.1 := by
  have inside (I : Places m) (r : Fin 6) : #{p ∈ univ.filter fun p : Place => p.divNat = r | p ∈ I.1} = m :=
    (congrArg card (Finset.ext fun p => by simp only [mem_filter, mem_univ, true_and, and_comm])).trans (I.2 r)
  have count (I : Places m) (c : Fin 6 × Prop) : Fintype.card {p : Place // (p.divNat, p ∈ I.1) = c} =
      if c.2 then m else #(univ.filter fun p : Place => p.divNat = c.1) - m := by
    obtain ⟨r, v⟩ := c
    rw [Fintype.card_subtype]
    split_ifs with h
    · refine (congrArg card (Finset.ext fun p => ?_)).trans (inside I r)
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, eq_iff_iff, iff_true_right h]
    · refine Nat.eq_sub_of_add_eq' ?_
      rw [← card_filter_add_card_filter_not (s := univ.filter fun p : Place => p.divNat = r) (· ∈ I.1), inside I r]
      refine congrArg (m + card ·) (Finset.ext fun p => ?_)
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, eq_iff_iff, iff_false_right h]
  let e (c : Fin 6 × Prop) : {p : Place // (p.divNat, p ∈ I.1) = c} ≃ {p : Place // (p.divNat, p ∈ J.1) = c} :=
    Fintype.equivOfCardEq ((count I c).trans (count J c).symm)
  have := fun p => Prod.mk.inj (Equiv.ofFiberEquiv_map e p)
  exact ⟨Equiv.ofFiberEquiv e, fun p => (this p).1, fun p => (this p).2.to_iff⟩
/-- The chance of the set I. -/
def mass (I : Places ρ.m) : ℝ≥0∞ := mean (unif (ρ.Low × ρ.Keys)) fun u => ind (Gives I u)
theorem mass_eq (I J : Places ρ.m) : mass I = mass J := by
  obtain ⟨σ, hσ, h⟩ := exists_perm I J
  rw [mass, ← mean_unif_equiv ((σ.symm.arrowCongr (.refl _)).prodCongr (σ.symm.arrowCongr (.refl _)))]
  refine congrArg _ (funext fun u => ind_congr (and_congr ?_ ?_))
  · exact (congrArg (· ≤ ρ.S0) (Equiv.sum_comp σ fun p => ρ.score (u.1 p))).to_iff
  · show chosen (u.1 ∘ σ) (u.2 ∘ σ) = I.1 ↔ chosen u.1 u.2 = J.1
    simp only [Finset.ext_iff, mem_chosen_comp σ hσ, ← h]
    exact σ.forall_congr_right (q := fun p => p ∈ chosen u.1 u.2 ↔ p ∈ J.1)
/-- The chance p_ok. -/
def passing (ρ : Row) : ℝ≥0∞ := (unif ρ.Low).toOuterMeasure {b | ∑ p, ρ.score (b p) ≤ ρ.S0}
theorem sum_mass : ∑ I : Places ρ.m, mass I ≤ passing ρ := by
  simp only [mass]
  rw [← mean_sum, mean_unif_prod, passing, ← mean_ind]
  refine mean_mono _ fun b _ => mean_le _ fun keys _ => ?_
  by_cases c : ∃ I, Gives I (b, keys)
  · obtain ⟨I, hI⟩ := c
    rw [sum_eq_single I (fun J _ ne => ind_neg fun hJ => ne (Subtype.ext (hJ.2.symm.trans hI.2))) fun h => absurd (mem_univ I) h]
    exact ind_mono fun h => h.1
  · exact (sum_eq_zero fun J _ => ind_neg fun hJ => c ⟨J, hJ⟩).le.trans zero_le
theorem mass_le (I : Places ρ.m) : mass I ≤ passing ρ / Fintype.card (Places ρ.m) := by
  have : Nonempty (Places ρ.m) := ⟨I⟩
  rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (.inl (ENNReal.natCast_ne_top _))]
  refine le_trans (le_of_eq ?_) sum_mass
  rw [sum_congr rfl fun J _ => mass_eq J I, sum_const, nsmul_eq_mul, mul_comm, card_univ]
theorem mean_moved (c : ρ.Low) (I : Places ρ.m) :
    mean (unif ρ.Index) (fun k => mean (unif ρ.Keys) fun keys => ind (Gives I (c + low k, keys))) = mass I := by
  rw [mass, mean_unif_prod, ← unif_map_add c, mean_map, ← low_unif, mean_map']

theorem offered : Offers := by
  intro ρ A base G
  have e : ENNReal.ofReal (offers ρ) = ρ.J * passing ρ := by
    rw [offers, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (event_ne_top _ _)]; rfl
  calc _ ≤ mean (unif ρ.Index) fun k => mean (unif ρ.Keys) fun keys => ∑ e, ∑ I, G I * ind (Gives I (added A e + base + low k, keys)) :=
        mean_mono _ fun k _ => mean_mono _ fun keys _ => sum_le_sum fun e _ => by
          rw [add_assoc, add_comm base]; exact places_elim ..
    _ = ∑ _e : Fin ρ.J, ∑ I, G I * mass I := by simp only [mean_sum, mean_mul, mean_moved]
    _ ≤ ∑ _e : Fin ρ.J, ∑ I, G I * (passing ρ / Fintype.card (Places ρ.m)) := by gcongr with e _ I; exact mass_le I
    _ = _ := by
      rw [← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, e, div_eq_mul_inv, div_eq_mul_inv]; ring
end RimeCapped.Reject
