import RimeCapped.Proof.Any.Joint.Lifted
/-! # The second part of the joint process: its masses and the completed squares -/
noncomputable section
namespace RimeCapped.Any
open Finset hiding image
open Classical Function Real Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {e N : ℝ} {H : ℕ} {β : Type}

theorem chain_succ (n : ℕ) (g : Fin (n + 1) → Fq) (x : ℝ) (r : Fin (n + 1) → ℤ) : ρ.chain H e (n + 1) g x (some r) =
    roundTo ρ.dB ((ρ.VA - ρ.VB) * ((H - e) * ρ.VB + n * (ρ.VA - ρ.VB)) / ((H - e) * ρ.VB + n * (ρ.VA - ρ.VB) + (ρ.VA - ρ.VB))) ρ.NB (g 0)
      (-x * (ρ.VA - ρ.VB) / ((H - e) * ρ.VB + n * (ρ.VA - ρ.VB) + (ρ.VA - ρ.VB))) (some (r 0)) *
      ρ.chain H e n (fun i => g i.succ) (x + r 0) (some fun i => r i.succ) := by
  rw [chain]
  refine (bind_apply' _ _ _).trans ?_
  rw [mean_option, tsum_eq_single (r 0)]
  · rw [Option.elim_none, Option.elim_some, show (pure none : PMF _) (some r) = 0 by simp [pure], mul_zero, zero_add]
    congr 1
    conv_lhs => rw [← Fin.cons_self_tail r]
    exact map_some_apply (Fin.cons_right_injective (α := fun _ => ℤ) (r 0)) _ _
  · intro a ha
    rw [Option.elim_some, map_apply', mean_congr (g' := fun _ => 0), mean_const, mul_zero]
    rintro (_ | o) -
    · simp
    · exact ind_neg fun c => ha (congrFun (Option.some.inj c) 0)
/-- **The completed squares at one place.** -/
theorem dens_mul_chain (F : RimeCapped.Fit ρ κ) (S : ρ.Side e N) (hH : 1 ≤ H) : ∀ (n : ℕ) (g : Fin n → Fq) (x : ℝ) (r : Fin n → ℤ),
    .ofReal (dens ((H - e) * ρ.VB + n * (ρ.VA - ρ.VB)) x) * ρ.chain H e n g x (some r) = .ofReal (dens ((H - e) * ρ.VB) (x + ∑ i, r i)) *
      ∏ i, if OnGrid ρ.dB (g i + r i) then .ofReal (dens (ρ.VA - ρ.VB) (r i) / ρ.NB) else 0
  | 0, g, x, r => by simp [chain, pure, Subsingleton.elim r Fin.elim0]
  | n + 1, g, x, r => by
    have v := F.gap_pos
    have l : (1 - e) * ρ.VB ≤ (H - e) * ρ.VB + n * (ρ.VA - ρ.VB) :=
      le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (sub_le_sub_right (Nat.one_le_cast.2 hH) e) F.variances.2.1.le) (by positivity)
    have w := (F.narrow_pos S).trans_le l
    have ih := dens_mul_chain F S hH n (fun i => g i.succ) (x + r 0) fun i => r i.succ
    rw [chain_succ, Fin.prod_univ_succ, Fin.sum_univ_succ, Nat.cast_succ, add_one_mul, ← add_assoc, Int.cast_add, ← add_assoc, mul_left_comm _ (ite ..),
      ← ih, ← mul_assoc, ← mul_assoc]
    generalize (H - e) * ρ.VB + n * (ρ.VA - ρ.VB) = W at l w
    have b (a) : normaliser ρ.dB ((ρ.VA - ρ.VB) * W / (W + (ρ.VA - ρ.VB))) a ≤ ρ.NB := normaliser_le_of_le (F.fineVar_pos S)
      (by rw [fineVar_eq, mul_comm _ W]; exact harmonic_le (F.narrow_pos S) v l le_rfl) (F.fine_le S) a
    rw [roundTo_some (by positivity) (b _)]
    congr 1
    split_ifs
    · have := dens_mul_dens v w (-x) (r 0)
      rw [dens_neg, add_comm _ W, sub_neg_eq_add, add_comm _ x] at this
      rw [← ENNReal.ofReal_mul (dens_nonneg _ _), ← ENNReal.ofReal_mul (div_nonneg (dens_nonneg _ _) F.fine.1.le), ← mul_div_assoc, this,
        div_mul_eq_mul_div]
    · simp

/-- All values from the values that were kept, or a draw from p given that some value is missing. -/
def expand (p : PMF (Fin H → Option β)) (o : Option (Fin H → β)) : PMF (Fin H → Option β) :=
  o.elim (given p fun o => ∃ i, o i = none) fun r => pure fun i => some (r i)
theorem every_bind_expand [Inhabited β] (p : PMF (Fin H → Option β)) : (every <$> p).bind (expand p) = p := ext_mean fun φ => by
  have s (a b : (Fin H → Option β) → ℝ≥0∞) : mean p (fun o => if ∃ i, o i = none then a o else b o) =
      mean p (fun o => if ∃ i, o i = none then a o else 0) + mean p fun o => if ∃ i, o i = none then 0 else b o := by
    rw [← mean_add]; exact mean_congr _ fun o _ => by split_ifs <;> simp
  rw [mean_bind, mean_map', mean_congr p (g' := fun o => if ∃ i, o i = none then mean (given p fun o => ∃ i, o i = none) φ else φ o), s]
  · refine Eq.trans ?_ ((s φ φ).symm.trans (by simp only [ite_self]))
    congr 1
    refine Eq.trans ?_ ((mul_mean_given p (fun o => ∃ i, o i = none) φ).trans (by congr; funext o; congr))
    rw [← mean_ind, ← mean_mul_const]
    exact mean_congr _ fun o _ => by split_ifs with c <;> simp [ind, c]
  · intro o _
    rcases c : every o with _ | r
    · rw [if_pos (every_eq_none.1 c)]; rfl
    · obtain rfl := every_eq_some.1 c
      simp [expand]
theorem bind_expand_some {p : PMF (Fin H → Option β)} (hp : p.toOuterMeasure {o | ∃ i, o i = none} ≠ 0) (d : PMF (Option (Fin H → β)))
    (r : Fin H → β) : d.bind (expand p) (fun i => some (r i)) = d (some r) := by
  rw [bind_apply', ← mean_ind_eq d]
  refine mean_congr _ ?_
  rintro (_ | a) -
  · simp [expand, Common.given_apply hp]
  · simp [expand, pure, ind, funext_iff, eq_comm]

variable (H e) (u : Centre) (k : Fin H → ρ.Index) (z : Pair) (I : Places ρ.m)
/-- The refinements of all members, if all keep. -/
def plain : PMF (Option (Fin H → Vec 6 ℤ)) := Option.map (fun r i p => r p i) <$>
  (every <$> each _ fun p => if p ∈ I.1 then ρ.chain H e H (fun i => point (k i) p) (z.2 p - u.2 p) else pure (some 0))
theorem joint_eq : joint H e u k z I = (plain e H u k z I).bind (expand (each H fun i => idealFiner (k i) I)) := ext_mean fun φ => by
  rw [joint, plain, mean_bind', mean_bind, mean_map', mean_map']
  refine mean_congr _ fun r _ => ?_
  cases every r <;> rfl
theorem plain_some (r : Fin H → Vec 6 ℤ) : plain e H u k z I (some r) =
    ∏ p, (if p ∈ I.1 then ρ.chain H e H (fun i => point (k i) p) (z.2 p - u.2 p) else pure (some 0)) (some fun i => r i p) :=
  (map_some_apply (f := fun (r : Place → Fin H → ℤ) i p => r p i) (fun _ _ c => funext₂ fun p i => congrFun₂ c i p) _ fun p i => r i p).trans
    (every_each_some _ _)
variable {H e}
/-- Some member drops with an ideal chance of at least 2^-21. -/
theorem every_ideal_none (F : RimeCapped.Fit ρ κ) (k : Fin (H + 1) → ρ.Index) :
    .ofReal (1 / 2 ^ 21) ≤ (every <$> each _ fun i => idealFiner (k i) I) none := by
  refine (idealFiner_none F I (k 0)).trans ?_
  rw [none_eq_sub, none_eq_sub, isSome_every_each, Fin.prod_univ_succ]
  exact tsub_le_tsub_left (mul_le_of_le_one_right' (prod_le_one' fun _ _ => PMF.coe_le_one _ _)) _
theorem ideal_drops (F : RimeCapped.Fit ρ κ) (k : Fin (H + 1) → ρ.Index) :
    (each _ fun i => idealFiner (k i) I).toOuterMeasure {o | ∃ i, o i = none} ≠ 0 := by
  simp only [← every_eq_none]
  rw [event_eq_map]
  exact ((ENNReal.ofReal_pos.2 (by norm_num)).trans_le (every_ideal_none I F k)).ne'

/-- **The completed squares.** If all keep, the coarse weight of the sum turns into its weight at the lowered covariance, times the ideal masses. -/
theorem bell_mul_plain {G : Sharing} {h : ℕ} (F : RimeCapped.Fit G.ρ κ) (S : G.ρ.Side e N) (k : Fin (h + 1) → G.ρ.Index) (I : Places G.ρ.m)
    (r : Fin (h + 1) → Vec 6 ℤ) : .ofReal (bell ((lifted G h).broad (e / (h + 1))) (cast z - u)) * plain e (h + 1) u k z I (some r) =
      .ofReal (bell (lowered (ρ := lifted G h) (e / (h + 1)) I) (cast (z.1, z.2 + ∑ i, r i) - u)) * ∏ i, idealFiner (k i) I (some (r i)) := by
  have n1 {n : ℕ} (v x : Fin n → ℝ) : 0 ≤ ∏ i, dens (v i) (x i) := prod_nonneg fun _ _ => dens_nonneg _ _
  have pos : (h + 1 : ℝ) ≠ 0 := (Nat.cast_add_one_pos h).ne'
  simp only [idealFiner_some F I]
  rw [plain_some, prod_comm, bell, bell, ENNReal.ofReal_mul (n1 _ _), ENNReal.ofReal_mul (n1 _ _), mul_assoc, mul_assoc,
    ENNReal.ofReal_prod_of_nonneg (s := (univ : Finset Place)) fun _ _ => dens_nonneg _ _,
    ENNReal.ofReal_prod_of_nonneg (s := (univ : Finset Place)) fun _ _ => dens_nonneg _ _, ← prod_mul_distrib, ← prod_mul_distrib]
  refine congrArg₂ (· * ·) rfl (prod_congr rfl fun p _ => ?_)
  simp only [broad, lowered, var, cast, Prod.snd_sub, Pi.sub_apply, Pi.add_apply, Int.cast_add, lifted_VA, lifted_VB, Finset.sum_apply]
  by_cases c : p ∈ I.1
  · simp only [if_pos c]
    have := dens_mul_chain (H := h + 1) F S le_add_self (h + 1) (fun i => point (k i) p) (z.2 p - u.2 p) fun i => r i p
    convert this using 4
    · push_cast; field_simp; ring
    · push_cast; field_simp
    · ring
  · simp only [if_neg c]
    by_cases a : ∀ i, r i p = 0
    · simp [a, pure, funext_iff]
    · obtain ⟨i, hi⟩ := not_forall.1 a
      rw [prod_eq_zero (mem_univ i) (ind_neg hi), mul_zero]
      simp [pure, funext_iff, a]
end RimeCapped.Any
