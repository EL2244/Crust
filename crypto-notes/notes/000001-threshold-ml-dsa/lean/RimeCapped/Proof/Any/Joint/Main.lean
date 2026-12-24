import RimeCapped.Proof.Any.Joint.Chain
import RimeCapped.Proof.Any.Joint.Cross
import RimeCapped.Proof.Early.Known
/-! # Lemma 2 for a sum of nonces -/
noncomputable section
namespace RimeCapped.Any
open Finset hiding image
open Classical Function Real Common Row
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ h : ℕ} {A : Mat} {e : ℝ} {N : ℕ → ℝ}

theorem Fit.side {x : ℝ} (m : (e, x) ∈ [(0, G.bound (h + 1)), (G.ρ.η, G.bound' (h + 1))]) : ∃ N, G.ρ.Side e N := by
  rcases List.mem_pair.1 m with m | m <;> obtain rfl := (Prod.mk.inj m).1
  exacts [⟨_, G.ρ.side_signer⟩, ⟨_, G.ρ.side_simulator⟩]
theorem keep_first (F : Fit G κ ℓ) (g : Good G.ρ κ A) (hh : h < most G) {x : ℝ} (m : (e, x) ∈ [(0, G.bound (h + 1)), (G.ρ.η, G.bound' (h + 1))])
    (t : Vec 6 Fq) (u : Centre) : .ofReal 0.05 ≤ (Option.isSome <$> (G.ρ.summed (h + 1)).coarse (e / (h + 1)) x A t u) true := by
  obtain ⟨I⟩ := Early.nonempty_places F.row.1.sizes.2.2.1
  rw [show (G.ρ.summed (h + 1)).coarse (e / (h + 1)) x A t u = (lifted G h).coarse (e / (h + 1)) x A t u from rfl]
  exact keep_ge t u (lifted_fit F hh) (lifted_good F.row.1 g h) (lifted_side m) I
theorem sum_points (t : Vec 6 Fq) (K : Fin (h + 1) → G.ρ.Index) (w : Vec 6 Fq) :
    t + ∑ l, point (K l) + w = point (K 0) + w + (t + ∑ l : Fin h, point (K l.succ)) := by
  rw [Fin.sum_univ_succ]; abel

section
variable (F : Fit G κ ℓ) (g : Good G.ρ κ A) (hh : h < most G) (m : (e, N (h + 1)) ∈ [(0, G.bound (h + 1)), (G.ρ.η, G.bound' (h + 1))])
  (t : Vec 6 Fq) (u : Centre) (K : Fin (h + 1) → G.ρ.Index) (I : Places G.ρ.m)
include F g hh m
/-- The weight of the outcome in which all keep, and the law of the refined vector under it. -/
theorem mean_plain : ∃ c : (Fin (h + 1) → Vec 6 ℤ) → ℝ≥0∞, ∀ r, (c r ≤ .ofReal κ.e1 ∧ 1 ≤ .ofReal κ.e1 * c r) ∧ ∀ φ,
    mean (drawn e N A h (t + ∑ l : Fin h, point (K l.succ)) u (K 0)) (fun z => plain e (h + 1) u K z I (some r) * φ (z.1, z.2 + ∑ i, r i)) =
      c r * (∏ i, idealFiner (K i) I (some (r i))) * mean (summedLaw e A h t u K I (∑ i, r i)) φ := by
  obtain ⟨N', S⟩ := Fit.side m
  have F' := lifted_fit F hh; have g' := lifted_good F.row.1 g h; have S' := lifted_side m
  have k (r φ) := mean_given_index (ρ := lifted G h) (t + ∑ l : Fin h, point (K l.succ)) u F' g' S' I (K 0)
    (fun z => bell_mul_plain u z F.row.1 S K I r) φ
  exact ⟨_, fun r => ⟨coset_ratio_mem u F' g' S' I _ _, fun φ => by rw [summedLaw, sum_points]; exact k r φ⟩⟩
/-- The masses of the outcomes in which all keep lie within e₁ of the ideal ones. -/
theorem plain_ratio (r : Fin (h + 1) → Vec 6 ℤ) :
    let p := (drawn e N A h (t + ∑ l : Fin h, point (K l.succ)) u (K 0)).bind (plain e (h + 1) u K · I)
    let p' := every <$> each _ fun i => idealFiner (K i) I
    p (some r) ≤ .ofReal κ.e1 * p' (some r) ∧ p' (some r) ≤ .ofReal κ.e1 * p (some r) := by
  obtain ⟨c, hc⟩ := mean_plain F g hh m t u K I
  have := (hc r).2 fun _ => 1
  simp only [mul_one, mean_const] at this
  simp only [bind_apply', every_each_some, this]
  exact ⟨mul_le_mul_left (hc r).1.1 _, by rw [← mul_assoc]; exact le_mul_of_one_le_left' (hc r).1.2⟩
theorem plain_within : Within (1 + 2 ^ 22 * (κ.e1 - 1))
    ((drawn e N A h (t + ∑ l : Fin h, point (K l.succ)) u (K 0)).bind (plain e (h + 1) u K · I)) (every <$> each _ fun i => idealFiner (K i) I) :=
  within_of_some F.row.1.one_le_e1 F.row.1.e1_sub_le (plain_ratio F g hh m t u K I) (every_ideal_none I F.row.1 K)
theorem planned : Planned (.ofReal κ.e1 * .ofReal (1 + 2 ^ 22 * (κ.e1 - 1)))
    ((drawn e N A h (t + ∑ l : Fin h, point (K l.succ)) u (K 0)).bind fun z => (z, ·) <$> joint (h + 1) e u K z I)
    (fun l => idealFiner (K l) I) (summedLaw e A h t u K I) := by
  have one := F.row.1.one_le_e1
  have w := plain_within F g hh m t u K I
  obtain ⟨c, hc⟩ := mean_plain F g hh m t u K I
  generalize drawn e N A h (t + ∑ l : Fin h, point (K l.succ)) u (K 0) = Y at *
  have j (z r) : joint (h + 1) e u K z I (fun i => some (r i)) = plain e (h + 1) u K z I (some r) := by
    rw [joint_eq, bind_expand_some (ideal_drops I F.row.1 K)]
  have s : (Y.bind fun z => (z, ·) <$> joint (h + 1) e u K z I).map Prod.snd = Y.bind (joint (h + 1) e u K · I) :=
    ext_mean fun φ => by simp only [mean_map, mean_bind, mean_map']
  refine ⟨?_, fun r φ => ?_⟩
  · have := (Cross.of_some (ENNReal.ofReal_le_ofReal (by linarith)) (fun r => ?_) w.1 w.2 (ENNReal.one_le_ofReal.2 one)).bind
      (expand (each _ fun i => idealFiner (K i) I))
    · rw [every_bind_expand, PMF.bind_bind] at this
      rw [s]; simpa only [joint_eq] using this
    · have := (hc r).2 fun _ => 1
      simp only [mul_one, mean_const] at this
      simp only [bind_apply', every_each_some, this]
      exact ⟨mul_le_mul_left (hc r).1.1 _, by rw [← mul_assoc]; exact le_mul_of_one_le_left' (hc r).1.2⟩
  · have := (hc r).2 fun _ => 1
    simp only [mul_one, mean_const] at this
    simp only [s, bind_apply', mean_bind, mean_map', mean_mul_const, mean_ind_eq, j, this, (hc r).2]
end

/-- **Lemma 2, read step by step.** -/
theorem reads (F : Fit G κ ℓ) (g : Good G.ρ κ A) (m : (e, N) ∈ [(0, G.bound), (G.ρ.η, G.bound')]) :
    Reads e N A G κ.e1 (.ofReal κ.e1 * .ofReal (1 + 2 ^ 22 * (κ.e1 - 1))) := by
  have m' (h) : (e, N (h + 1)) ∈ [(0, G.bound (h + 1)), (G.ρ.η, G.bound' (h + 1))] := by
    rcases List.mem_pair.1 m with m | m <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj m
    exacts [List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self]
  obtain ⟨I⟩ := Early.nonempty_places F.row.1.sizes.2.2.1
  exact ⟨fun h hh t u => tries_stop (keep_first F g hh (m' h) t u),
    fun h hh t u => index_within (ρ := lifted G h) t u (lifted_fit F hh) (lifted_good F.row.1 g h) (lifted_side (m' h)) I,
    fun h hh => planned F g hh (m' h)⟩

section
variable {κ' γ : Type} (D : PMF Pair) (idx : Pair → κ') {k : κ'} (pos : D.map idx k ≠ 0)
include pos
theorem bind_given_index (f : Pair → κ' → PMF γ) : (given D (idx · = k)).bind (fun z => f z (idx z)) = (given D (idx · = k)).bind (f · k) :=
  bind_congr_support _ fun z hz => congrArg (f z) (given_passes ((event_eq_map _ _ _).trans_ne pos) hz)
theorem given_outcomes {H : ℕ} {c : ℝ≥0∞} {J : Pair → κ' → PMF (Outcomes H)} {Q : Fin H → PMF (Option (Vec 6 ℤ))} {C : Vec 6 ℤ → PMF Pair}
    (P : Planned c ((given D (idx · = k)).bind fun z => (z, ·) <$> J z k) Q C) {r : Fin H → Vec 6 ℤ} (hr : ∀ i, Q i (some (r i)) ≠ 0) :
    (fun v => (v.1.1, v.1.2 + ∑ i, r i)) <$> given (D.bind fun z => (z, idx z, ·) <$> J z (idx z)) (·.2 = (k, fun i => some (r i))) =
      C (∑ i, r i) := by
  have e1 := bind_given_index D idx pos fun z a => (·, z) <$> J z a
  have s : ((given D (idx · = k)).bind fun z => (·, z) <$> J z k).map Prod.fst = ((given D (idx · = k)).bind fun z => (z, ·) <$> J z k).map Prod.snd :=
    ext_mean fun φ => by simp only [mean_map, mean_bind, mean_map']
  have z : ((given D (idx · = k)).bind fun z => (z, ·) <$> J z k).map Prod.snd (fun i => some (r i)) ≠ 0 :=
    P.cross.right.support_subset ((Gauss.each_eq _ _ _).trans_ne (prod_ne_zero_iff.2 fun i _ => hr i))
  have a := Early.after_given D idx (fun z => J z (idx z)) pos (o := fun i => some (r i)) (by rw [e1, s]; exact z)
  rw [e1] at a
  refine Early.eq_of_mul_mean z (PMF.apply_ne_top _ _) fun φ => Eq.trans ?_ (P.coset r φ)
  have b := congrArg (mean · fun y => φ (y.1, y.2 + ∑ i, r i)) a
  simp only [mean_map'] at b
  rw [mean_map', ← b, ← s, Early.mul_mean_after]
  simp only [mean_bind, mean_map']
end

theorem drawn_cons (t : Vec 6 Fq) (u : Centre) (k' : G.ρ.Index) (k : Fin h → G.ρ.Index) :
    drawn e N A h (t + ∑ l : Fin h, point (Fin.cons (α := fun _ => G.ρ.Index) k' k l.succ)) u (Fin.cons (α := fun _ => G.ρ.Index) k' k 0) =
      given (sure (first e N A h (t + ∑ l, point (k l)) u G)) fun z => index (image A z - (t + ∑ l, point (k l))) = k' := by
  simp only [Fin.cons_succ, Fin.cons_zero, drawn]
theorem first_within (F : Fit G κ ℓ) (g : Good G.ρ κ A) (hh : h < most G) (m : (e, N (h + 1)) ∈ [(0, G.bound (h + 1)), (G.ρ.η, G.bound' (h + 1))])
    (t : Vec 6 Fq) (u : Centre) : Within κ.e1 ((fun z => (index (image A z - t) : G.ρ.Index)) <$> sure (first e N A h t u G)) (unif _) := by
  obtain ⟨I⟩ := Early.nonempty_places F.row.1.sizes.2.2.1
  exact index_within (ρ := lifted G h) t u (lifted_fit F hh) (lifted_good F.row.1 g h) (lifted_side m) I

/-- **Lemma 2.** -/
theorem jointReading : JointReading := by
  intro G κ ℓ F A g h hh x m t u I k ρ' t' draw full
  have w := first_within (N := fun _ => x.2) F g hh m t' u
  have pos (k') : (sure (first x.1 (fun _ => x.2) A h t' u G)).map (fun z => (index (image A z - t') : G.ρ.Index)) k' ≠ 0 :=
    w.2.support_subset (PMF.mem_support_uniformOfFintype k')
  have hf : full = (sure (first x.1 (fun _ => x.2) A h t' u G)).bind fun z =>
      (z, index (image A z - t'), ·) <$> joint (h + 1) x.1 u (Fin.cons (index (image A z - t')) k) z I := rfl
  refine ⟨⟨?_, ?_⟩, fun k' => ?_, fun k' r hr => ?_⟩
  · rw [show draw = (G.ρ.summed (h + 1)).coarse (x.1 / (h + 1)) x.2 A t' u from rfl]
    exact keep_first F g hh m t' u
  · rw [hf, Early.full_index]; exact w
  · have := (plain_within (N := fun _ => x.2) F g hh m t u (Fin.cons k' k) I).bind
      (add_nonneg zero_le_one (mul_nonneg (by norm_num) (sub_nonneg.2 F.row.1.one_le_e1)))
      fun o => Within.refl (expand (each _ fun i => idealFiner (Fin.cons (α := fun _ => G.ρ.Index) k' k i) I) o)
    rw [every_bind_expand, PMF.bind_bind, mul_one, drawn_cons] at this
    rw [hf, ← Early.given_bind _ _ _ (pos k'), bind_given_index _ _ (pos k') fun z a => joint (h + 1) x.1 u (Fin.cons a k) z I]
    simpa only [joint_eq] using this
  · have P := planned (N := fun _ => x.2) F g hh m t u (Fin.cons k' k) I
    rw [drawn_cons] at P
    rw [hf, given_outcomes _ _ (pos k') (J := fun z a => joint (h + 1) x.1 u (Fin.cons a k) z I) P hr, summedLaw, Fin.sum_univ_succ fun l => point _,
      add_comm (point _), ← add_assoc]
    simp only [Fin.cons_succ, Fin.cons_zero, t', ρ']
end RimeCapped.Any
