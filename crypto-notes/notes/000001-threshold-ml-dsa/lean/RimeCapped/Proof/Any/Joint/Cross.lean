import RimeCapped.Proof.Early.Readings
import RimeCapped.Statement.Any.Bound
/-! # Ratios that survive conditioning, and a plan of refinements that is read one entry at a time -/
noncomputable section
namespace RimeCapped.Any
open Classical Finset Function Common Row Early
open scoped ENNReal
variable {α β γ : Type} {k : ℝ≥0∞} {p p' : PMF β}

/-- The ratio of the masses of p and p' moves by at most the factor k from one value to another. -/
def Cross (k : ℝ≥0∞) (p p' : PMF β) : Prop := ∀ a b, p a * p' b ≤ k * (p' a * p b)
theorem Cross.left (h : Cross k p p') : RatioLe k p p' := fun a => by
  have := ENNReal.tsum_le_tsum (h a)
  rwa [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, PMF.tsum_coe, PMF.tsum_coe, mul_one, mul_one] at this
theorem Cross.right (h : Cross k p p') : RatioLe k p' p := fun b => by
  have := ENNReal.tsum_le_tsum (h · b)
  rwa [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, PMF.tsum_coe, one_mul, one_mul] at this
theorem Cross.bind (h : Cross k p p') (f : β → PMF γ) : Cross k (p.bind f) (p'.bind f) := fun a b => by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => ?_
  rw [mul_mul_mul_comm, mul_mul_mul_comm (p' y), ← mul_assoc k]
  exact mul_le_mul_left (h y x) _
/-- Ratios on values within k, and ratios on all masses within k', give the factor k k'. -/
theorem Cross.of_some {p p' : PMF (Option β)} {k' : ℝ≥0∞} (l : k ≤ k') (h : ∀ b, p (some b) ≤ k * p' (some b) ∧ p' (some b) ≤ k * p (some b))
    (h1 : RatioLe k' p p') (h2 : RatioLe k' p' p) (one : 1 ≤ k) : Cross (k * k') p p' := by
  rintro (_ | a) (_ | b)
  · rw [mul_comm (p none)]; exact le_mul_of_one_le_left' (one_le_mul one (one.trans l))
  · exact (mul_le_mul' (h1 none) (h b).2).trans_eq (by ring)
  · exact (mul_le_mul' (h a).1 (h2 none)).trans_eq (by ring)
  · exact (mul_le_mul' (h a).1 (h2 (some b))).trans_eq (by ring)
/-- Both laws may be cut down to an event. -/
theorem Cross.cut (h : Cross k p p') {r r' : PMF β} {c c' : ℝ≥0∞} (c0 : c ≠ 0) (c1 : c ≠ ⊤) (c0' : c' ≠ 0) (c1' : c' ≠ ⊤) {w : β → ℝ≥0∞}
    (e : ∀ a, c * r a = w a * p a) (e' : ∀ a, c' * r' a = w a * p' a) : Cross k r r' := fun a b => by
  rw [← ENNReal.mul_le_mul_iff_right (mul_ne_zero c0 c0') (ENNReal.mul_ne_top c1 c1'), mul_mul_mul_comm, e, e', mul_left_comm _ k,
    mul_comm c, mul_mul_mul_comm c', e, e', mul_mul_mul_comm, mul_mul_mul_comm (w a) (p' a), mul_left_comm k]
  exact mul_le_mul_right (h a b) _

theorem map_given (p : PMF α) (f : α → β) (g : β → γ) {v : γ} (h : v ∈ (p.map fun a => g (f a)).support) :
    (given p fun a => g (f a) = v).map f = given (p.map f) (g · = v) :=
  eq_of_mul_mean (c' := (p.map f).map g v) h (PMF.apply_ne_top _ _) fun φ => by
    rw [mean_map, mul_mean_given' p fun a => g (f a), mul_mean_given', mean_map]
/-- A reply that is a function of the cell leaves the law of the cell given this value. -/
theorem after_read (p : PMF α) (f : α → β) {v : β} (h : v ∈ (p.map f).support) : after (p.map fun a => (f a, a)) v = given p (f · = v) :=
  eq_of_mul_mean (c := (p.map fun a => (f a, a)).map Prod.fst v) (c' := p.map f v) (by rwa [PMF.map_comp]) (PMF.apply_ne_top _ _) fun φ => by
    rw [mul_mean_after, mul_mean_given', mean_map]
/-- A reply that is drawn apart from the cell leaves its law as it is. -/
theorem after_apart (p : PMF α) (d : PMF β) {v : β} (h : v ∈ d.support) : after (p.bind fun a => (·, a) <$> d) v = p := by
  have e : (p.bind fun a => (·, a) <$> d).map Prod.fst = d := ext_mean fun φ => by simp
  refine eq_of_mul_mean (c := (p.bind fun a => (·, a) <$> d).map Prod.fst v) (c' := d v) (by rwa [e]) (PMF.apply_ne_top _ _) fun φ => ?_
  rw [mul_mean_after, ← mean_mul]
  simp only [mean_bind, mean_map', mean_mul_const, mean_ind_eq]

variable {H : ℕ}
abbrev Outcomes (H : ℕ) := Fin H → Option (Vec 6 ℤ)
/-- J is the joint law of a vector and of the outcomes of H refinements. The outcomes are nearly independent with the laws Q. If all keep,
the refined vector has the law that C gives at the sum of the refinements. -/
structure Planned (k : ℝ≥0∞) (J : PMF (Pair × Outcomes H)) (Q : Fin H → PMF (Option (Vec 6 ℤ))) (C : Vec 6 ℤ → PMF Pair) : Prop where
  cross : Cross k (J.map Prod.snd) (each H Q)
  coset : ∀ (r : Fin H → Vec 6 ℤ) φ, mean J (fun v => ind (v.2 = fun i => some (r i)) * φ (v.1.1, v.1.2 + ∑ i, r i)) =
    J.map Prod.snd (fun i => some (r i)) * mean (C (∑ i, r i)) φ
variable {J : PMF (Pair × Outcomes H)} {Q : Fin H → PMF (Option (Vec 6 ℤ))} {C : Vec 6 ℤ → PMF Pair}
theorem each_map_apply (Q : Fin H → PMF β) (l : Fin H) : (each H Q).map (· l) = Q l := ext_mean fun φ => by
  rw [mean_map, mean_each_update Q l]; simp
theorem Planned.reply (h : Planned k J Q C) (l : Fin H) : Beneath k 0 (J.map (·.2 l)) (Q l) := by
  rw [← each_map_apply Q l, show J.map (·.2 l) = (J.map Prod.snd).map (· l) by rw [PMF.map_comp]; rfl]
  exact (Beneath.of_ratio h.cross.left h.cross.right).map _
theorem mul_given (p : PMF α) (f : α → β) (v : β) (a : α) : p.map f v * given p (f · = v) a = ind (f a = v) * p a := by
  rw [← mean_ind_eq (given ..), mul_mean_given', mean, tsum_eq_single a fun b hb => by rw [ind_neg hb, mul_zero, mul_zero], ind_pos rfl,
    mul_one, mul_comm]
theorem Planned.read (h : Planned k J Q C) (l : Fin H) {a : Option (Vec 6 ℤ)} (ha : a ∈ (J.map (·.2 l)).support) :
    Planned k (given J (·.2 l = a)) (update Q l (pure a)) C := by
  have m : (given J (·.2 l = a)).map Prod.snd = given (J.map Prod.snd) (· l = a) := map_given J Prod.snd (· l) ha
  have ha' : ((J.map Prod.snd).map (· l)) a ≠ 0 := by rwa [PMF.map_comp]
  have hq : Q l a ≠ 0 := each_map_apply Q l ▸ (h.cross.left.map (· l)).support_subset ha'
  refine ⟨m ▸ h.cross.cut ha' (PMF.apply_ne_top _ _) hq (PMF.apply_ne_top _ _) (mul_given _ _ a) fun o => ?_, fun r φ => ?_⟩
  · rw [Gauss.each_eq, Gauss.each_eq, ← mul_prod_erase _ _ (mem_univ l), ← mul_prod_erase _ _ (mem_univ l), update_self,
      prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
    by_cases c : o l = a <;> simp [c, pure, ind]
  · rw [← ENNReal.mul_right_inj ha (PMF.apply_ne_top _ _), mul_mean_given', m, ← mul_assoc, show J.map (·.2 l) = (J.map Prod.snd).map (· l) by
      rw [PMF.map_comp]; rfl, mul_given, mul_assoc, ← h.coset, ← mean_mul]
    refine mean_congr _ fun v _ => ?_
    by_cases c : v.2 = fun i => some (r i) <;> simp [c, ind]
/-- Once all entries were read and kept, the refined vector has its law. -/
theorem Planned.done {r : Fin H → Vec 6 ℤ} (h : Planned k J Q C) (e : ∀ l, Q l = pure (some (r l))) :
    J.map (fun v => (v.1.1, v.1.2 + ∑ i, r i)) = C (∑ i, r i) := by
  have s (v) (hv : v ∈ J.support) : v.2 = fun i => some (r i) := funext fun i => by
    have := h.cross.left.support_subset ((PMF.mem_support_map_iff _ _ _).2 ⟨v, hv, rfl⟩)
    rw [PMF.mem_support_iff, Gauss.each_eq, prod_ne_zero_iff] at this
    simpa [e, pure] using this i (mem_univ i)
  refine ext_mean fun φ => ?_
  have := h.coset r φ
  rw [← mean_ind_eq (J.map _), mean_map, mean_congr J (g' := fun _ => 1) fun v hv => ind_pos (s v hv), mean_const, one_mul] at this
  rw [← this, mean_map]
  exact mean_congr _ fun v hv => by rw [ind_pos (s v hv), one_mul]

/-! ## Lemma 2, read step by step -/
variable {G : Sharing} (e : ℝ) (N : ℕ → ℝ) (A : Mat) (h : ℕ) (t : Vec 6 Fq) (u : Centre)
/-- One draw of the first part of the joint process for h + 1 nonces, and its law given that it is kept and has the index k. -/
def first (G : Sharing) : PMF (Option Pair) := (G.ρ.summed (h + 1)).coarse (e / (h + 1)) (N (h + 1)) A t u
def drawn (k : G.ρ.Index) : PMF Pair := given (sure (first e N A h t u G)) fun z => (index (Common.image A z - t) : G.ρ.Index) = k
/-- The law of the summed response, for the indices K and the sum r of the refinements. -/
def summedLaw (K : Fin (h + 1) → G.ρ.Index) (I : Places G.ρ.m) (r : Vec 6 ℤ) : PMF Pair :=
  onCoset (ρ := G.ρ.summed (h + 1)) (e / (h + 1)) A u I (t + ∑ l, point (K l) + modq r)
structure Reads (G : Sharing) (k : ℝ) (k' : ℝ≥0∞) : Prop where
  stop : ∀ h < most G, ∀ t u, tries (first e N A h t u G) 4096 none ≤ .ofReal (1 / 2 ^ 300)
  coarse : ∀ h < most G, ∀ t u, Within k ((fun z => (index (Common.image A z - t) : G.ρ.Index)) <$> sure (first e N A h t u G)) (unif _)
  planned : ∀ h < most G, ∀ t u (K : Fin (h + 1) → G.ρ.Index) I, Planned k'
    ((drawn e N A h (t + ∑ l : Fin h, point (K l.succ)) u (K 0)).bind fun z => (z, ·) <$> joint (h + 1) e u K z I)
    (fun l => idealFiner (K l) I) (summedLaw e A h t u K I)
end RimeCapped.Any
