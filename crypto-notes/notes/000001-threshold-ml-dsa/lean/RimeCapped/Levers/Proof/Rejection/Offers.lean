import RimeCapped.Levers.Proof.Rejection.Claims
import RimeCapped.Levers.Proof.BasicsGrid
/-! # All sets of places are equally likely

A permutation of the places that keeps each row moves uniform values and keys to uniform values and keys, keeps the score, and moves the chosen set. An
offset reads the values off the scored rows alone, so adding its image on the scored rows is one to one. -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row}

/-- The places of scored rows that fewer than m places of their row outrank. -/
def chosen (b : Place → ℕ) (keys : ρ.Keys) : Finset Place :=
  let rank (p : Place) : ℤ := ρ.nK * ρ.gain (b p) - (keys p).val
  {p | Scored ρ.centred p.divNat ∧ #{p' : Place | p'.divNat = p.divNat ∧ rank p < rank p'} < ρ.m}
/-- The values b and the keys meet (C4) and give the set I. -/
def Gives (I : ρ.Places) (u : ρ.Low × ρ.Keys) : Prop :=
  ∑ p : Place with Scored ρ.centred p.divNat, ρ.score (u.1 p).val ≤ ρ.S0 ∧ chosen (fun p => (u.1 p).val) u.2 = I.1
theorem gives_congr (I : ρ.Places) {b b' : ρ.Low} (h : ∀ p : Place, Scored ρ.centred p.divNat → b p = b' p) (keys : ρ.Keys) :
    Gives I (b, keys) ↔ Gives I (b', keys) := by
  refine and_congr (iff_of_eq (congrArg (· ≤ ρ.S0) (sum_congr rfl fun p hp => congrArg (fun v => ρ.score v.val) (h p (mem_filter.1 hp).2))))
    (Eq.congr_left (filter_congr fun p _ => and_congr_right fun s => iff_of_eq (congrArg (card · < ρ.m) (filter_congr fun p' _ => and_congr_right fun e => ?_))))
  dsimp only
  rw [h p s, h p' (e ▸ s)]
/-- What the image of an offset adds to the values on the scored rows. -/
def added (o : Vec 6 Fq) : ρ.Low := fun p => if Scored ρ.centred p.divNat then (((o p).val + ρ.dA p / 2) / ρ.dA p : ℕ) else 0
theorem offer_elim (os : ρ.Offsets) (x : ρ.Low) (keys : ρ.Keys) (e : Fin ρ.J) (G : ρ.Places → ℝ≥0∞) :
    ((offer os x keys e).elim 0 fun v => G v.2) ≤ ∑ I, G I * ind (Gives I (x + added (os e (beta x)), keys)) := by
  unfold offer
  generalize os e (beta x) = o
  rcases h : places o x keys with _ | I
  · exact zero_le
  · refine le_trans (le_of_eq ?_) (single_le_sum (f := fun I => G I * ind (Gives I (x + added o, keys))) (fun _ _ => zero_le) (mem_univ I))
    unfold places at h
    dsimp only at h
    split_ifs at h with c
    rw [ind_pos ((gives_congr I (b := fun p => x p + (((o p).val + ρ.dA p / 2) / ρ.dA p : ℕ)) (fun p s => by simp [added, s]) keys).1
      ⟨c.1, congrArg Subtype.val (Option.some.inj h)⟩), mul_one]; rfl
theorem beta_added (x : ρ.Low) (o : Vec 6 Fq) : beta (x + added o) = beta x := funext fun i => by
  unfold beta
  split_ifs with c
  · rw [Pi.add_apply, added, if_neg fun s => s ⟨c, Negacyclic.divNat_pair ..⟩, add_zero]
  · rfl
/-- Adding the image that the values off the scored rows name. -/
def shear (f : (Fin 256 → ZMod ρ.L0) → Vec 6 Fq) : ρ.Low ≃ ρ.Low where
  toFun x := x + added (f (beta x))
  invFun x := x - added (f (beta x))
  left_inv x := by simp only [beta_added, add_sub_cancel_right]
  right_inv x := by
    have := beta_added (x - added (f (beta x))) (f (beta x))
    rw [sub_add_cancel] at this
    simp only [← this, sub_add_cancel]

/-! ## Permutations that keep each row -/
theorem mem_chosen_comp (σ : Equiv.Perm Place) (hσ : ∀ p, (σ p).divNat = p.divNat) (b : Place → ℕ) (keys : ρ.Keys) (p : Place) :
    p ∈ chosen (b ∘ σ) (keys ∘ σ) ↔ σ p ∈ chosen b keys := by
  simp only [chosen, mem_filter, mem_univ, true_and, hσ]
  rw [card_equiv σ fun p' => ?_]
  simp only [mem_filter, mem_univ, true_and, hσ, comp_apply]
theorem exists_perm (I J : ρ.Places) : ∃ σ : Equiv.Perm Place, (∀ p, (σ p).divNat = p.divNat) ∧ ∀ p, σ p ∈ J.1 ↔ p ∈ I.1 := by
  let m (r : Fin 6) := if Scored ρ.centred r then ρ.m else 0
  have inside (I : ρ.Places) (r : Fin 6) : #{p ∈ univ.filter fun p : Place => p.divNat = r | p ∈ I.1} = m r :=
    (congrArg card (Finset.ext fun p => by simp only [mem_filter, mem_univ, true_and, and_comm])).trans (I.2 r)
  have count (I : ρ.Places) (c : Fin 6 × Prop) : Fintype.card {p : Place // (p.divNat, p ∈ I.1) = c} =
      if c.2 then m c.1 else #(univ.filter fun p : Place => p.divNat = c.1) - m c.1 := by
    obtain ⟨r, v⟩ := c
    rw [Fintype.card_subtype]
    by_cases h : v
    · rw [if_pos h]
      refine (congrArg card (Finset.ext fun p => ?_)).trans (inside I r)
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, eq_iff_iff, iff_true_right h]
    · rw [if_neg h]
      refine Nat.eq_sub_of_add_eq' ?_
      rw [← card_filter_add_card_filter_not (s := univ.filter fun p : Place => p.divNat = r) (· ∈ I.1), inside I r]
      refine congrArg (m r + card ·) (Finset.ext fun p => ?_)
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, eq_iff_iff, iff_false_right h]
  let e (c : Fin 6 × Prop) : {p : Place // (p.divNat, p ∈ I.1) = c} ≃ {p : Place // (p.divNat, p ∈ J.1) = c} :=
    Fintype.equivOfCardEq ((count I c).trans (count J c).symm)
  have := fun p => Prod.mk.inj (Equiv.ofFiberEquiv_map e p)
  exact ⟨Equiv.ofFiberEquiv e, fun p => (this p).1, fun p => (this p).2.to_iff⟩
/-- The values at the places that σ names. -/
def moved (σ : Place → Place) (b : ρ.Low) : ρ.Low := fun p => ((b (σ p)).val : ℕ)
theorem val_moved {σ : Place → Place} (hσ : ∀ p, (σ p).divNat = p.divNat) (b : ρ.Low) (p : Place) : (moved σ b p).val = (b (σ p)).val :=
  ZMod.val_cast_of_lt ((b (σ p)).val_lt.trans_eq (congrArg PNat.val (byRow_congr _ _ (hσ p))))
theorem moved_moved {σ τ : Place → Place} (hσ : ∀ p, (σ p).divNat = p.divNat) (h : ∀ p, σ (τ p) = p) (b : ρ.Low) : moved τ (moved σ b) = b :=
  funext fun p => by rw [moved, val_moved hσ, congrArg (fun z => (b z).val) (h p), ZMod.natCast_zmod_val]
/-- The chance of the set I. -/
def mass (I : ρ.Places) : ℝ≥0∞ := mean (unif (ρ.Low × ρ.Keys)) fun u => ind (Gives I u)
theorem mass_eq (I J : ρ.Places) : mass I = mass J := by
  obtain ⟨σ, hσ, h⟩ := exists_perm I J
  have hτ (p) : (σ.symm p).divNat = p.divNat := by rw [← hσ, σ.apply_symm_apply]
  let e : ρ.Low ≃ ρ.Low := ⟨moved σ, moved σ.symm, moved_moved hσ σ.apply_symm_apply, moved_moved hτ σ.symm_apply_apply⟩
  rw [mass, ← mean_unif_equiv (e.prodCongr (σ.symm.arrowCongr (.refl _)))]
  refine congrArg _ (funext fun u => ind_congr (and_congr ?_ ?_))
  · show ∑ p : Place with Scored ρ.centred p.divNat, ρ.score (moved σ u.1 p).val ≤ ρ.S0 ↔ _
    rw [sum_equiv σ (t := {p : Place | Scored ρ.centred p.divNat}) (g := fun p => ρ.score (u.1 p).val) (fun p => by simp [hσ])
      fun p _ => by rw [val_moved hσ]]
  · show chosen (fun p => (moved σ u.1 p).val) (u.2 ∘ σ) = I.1 ↔ chosen (fun p => (u.1 p).val) u.2 = J.1
    rw [show (fun p => (moved σ u.1 p).val) = (fun p => (u.1 p).val) ∘ σ from funext (val_moved hσ u.1)]
    simp only [Finset.ext_iff, mem_chosen_comp σ hσ, ← h]
    exact σ.forall_congr_right (q := fun p => p ∈ chosen (fun p => (u.1 p).val) u.2 ↔ p ∈ J.1)
/-- The chance p_ok. -/
def passing (ρ : Row) : ℝ≥0∞ := (unif ρ.Low).toOuterMeasure {b | ∑ p : Place with Scored ρ.centred p.divNat, ρ.score (b p).val ≤ ρ.S0}
theorem sum_mass : ∑ I : ρ.Places, mass I ≤ passing ρ := by
  simp only [mass]
  rw [← mean_sum, mean_unif_prod, passing, ← mean_ind]
  refine mean_mono _ fun b _ => mean_le _ fun keys _ => ?_
  by_cases c : ∃ I, Gives I (b, keys)
  · obtain ⟨I, hI⟩ := c
    rw [sum_eq_single I (fun J _ ne => ind_neg fun hJ => ne (Subtype.ext (hJ.2.symm.trans hI.2))) fun h => absurd (mem_univ I) h]
    exact ind_mono fun h => h.1
  · exact (sum_eq_zero fun J _ => ind_neg fun hJ => c ⟨J, hJ⟩).le.trans zero_le
theorem mass_le (I : ρ.Places) : mass I ≤ passing ρ / Fintype.card (ρ.Places) := by
  have : Nonempty (ρ.Places) := ⟨I⟩
  rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (.inl (ENNReal.natCast_ne_top _))]
  refine le_trans (le_of_eq ?_) sum_mass
  rw [sum_congr rfl fun J _ => mass_eq J I, sum_const, nsmul_eq_mul, mul_comm, card_univ]
theorem mean_moved (c : ρ.Low) (f : (Fin 256 → ZMod ρ.L0) → Vec 6 Fq) (I : ρ.Places) :
    mean (unif ρ.Index) (fun k => mean (unif ρ.Keys) fun keys => ind (Gives I (low k + c + added (f (beta (low k + c))), keys))) = mass I := by
  rw [mass, mean_unif_prod, ← mean_unif_equiv (shear f), ← unif_map_add c, mean_map, ← low_unif, mean_map']
  simp only [add_comm c]; rfl

theorem offered : Offers := by
  intro ρ base G
  have e : ENNReal.ofReal (offers ρ) = ρ.J * passing ρ := by
    rw [offers, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (event_ne_top _ _)]; rfl
  calc _ ≤ mean (unif ρ.Index) fun k => mean (unif ρ.Keys) fun keys => ∑ e, ∑ I, G I *
        ind (Gives I (low k + base.low + added (base.offsets e (beta (low k + base.low))), keys)) :=
        mean_mono _ fun k _ => mean_mono _ fun keys _ => sum_le_sum fun e _ => offer_elim ..
    _ = ∑ _e : Fin ρ.J, ∑ I, G I * mass I := by simp only [mean_sum, mean_mul, mean_moved]
    _ ≤ ∑ _e : Fin ρ.J, ∑ I, G I * (passing ρ / Fintype.card (ρ.Places)) := by gcongr with e _ I; exact mass_le I
    _ = _ := by
      rw [← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, e, div_eq_mul_inv, div_eq_mul_inv]; ring
end RimeCapped.Levers.Reject
