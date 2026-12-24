import GyreHelped.Proof.Blame.LazyNew
import GyreHelped.Proof.Layer.Fill
/-! # Public blame: a false value passes a fresh key with chance `q^-r`

A checker's test on a false value is an additive map of its key onto the tags, so under a uniform key it meets any given
tag with chance one over the number of tags. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open scoped BigOperators ENNReal

variable {N r : ℕ}

/-- An additive map onto a finite group meets a given value with chance one over the size of the group. -/
theorem mean_ind_onto {A B : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B] (f : A →+ B)
    (hf : Surjective f) (v : B) : mean (unif A) (fun a => ind (f a = v)) ≤ (Fintype.card B : ℝ≥0∞)⁻¹ := by
  have e : mean (unif A) (fun a => ind (f a = v)) = mean (unif B) (fun y => ind (y ∈ ({v} : Set B))) := by
    rw [← Layer.map_unif_onto f hf, mean_map]; rfl
  rw [e]
  simpa using mean_unif_set ({v} : Set B) 1 (by simp)

/-- The same for a function that is additive and onto. -/
theorem mean_ind_onto' {A B : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B] (f : A → B)
    (hadd : ∀ a a', f (a + a') = f a + f a') (hf : Surjective f) (v : B) :
    mean (unif A) (fun a => ind (f a = v)) ≤ (Fintype.card B : ℝ≥0∞)⁻¹ :=
  mean_ind_onto (AddMonoidHom.mk' f hadd) hf v

theorem exists_mul_eq_one {a : Fq} (ha : a ≠ 0) : ∃ u : Fq, u * a = 1 := by
  haveI : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
  exact ⟨a⁻¹, inv_mul_cancel₀ ha⟩

theorem card_tag : (Fintype.card (Tag r) : ℝ≥0∞) = (q : ℝ≥0∞) ^ r := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; push_cast; rfl

theorem mac_add_key (K K' : Key r) (x : Vec 6 Fq) : mac (K + K') x = mac K x + mac K' x := by
  funext l
  show ∑ k, (K l k + K' l k) * x k = ∑ k, K l k * x k + ∑ k, K' l k * x k
  simp only [add_mul, Finset.sum_add_distrib]

theorem macTags_add_key (K K' : Fin r → Fin N → Tag r) (S : Finset (Fin N)) (t : Fin N → Tag r) :
    macTags (K + K') S t = macTags K S t + macTags K' S t := by
  funext l
  show ∑ i ∈ S, ∑ l', (K l i l' + K' l i l') * t i l' = ∑ i ∈ S, ∑ l', K l i l' * t i l' + ∑ i ∈ S, ∑ l', K' l i l' * t i l'
  simp only [add_mul, Finset.sum_add_distrib]

theorem mac_zero_key (x : Vec 6 Fq) : mac (0 : Key r) x = 0 := by
  funext l
  show ∑ k, (0 : Fq) * x k = 0
  simp only [zero_mul, Finset.sum_const_zero]

theorem macTags_zero_key (S : Finset (Fin N)) (t : Fin N → Tag r) : macTags (0 : Fin r → Fin N → Tag r) S t = 0 := by
  funext l
  show ∑ i ∈ S, ∑ l', (0 : Fq) * t i l' = 0
  simp only [zero_mul, Finset.sum_const_zero]

/-- For a nonzero row, some key gives any tag. -/
theorem mac_onto {Δ : Vec 6 Fq} (hΔ : Δ ≠ 0) (v : Tag r) : ∃ K : Key r, mac K Δ = v := by
  obtain ⟨k₀, hk⟩ := Function.ne_iff.1 hΔ
  obtain ⟨u, hu⟩ := exists_mul_eq_one (a := Δ k₀) hk
  refine ⟨fun l k => if k = k₀ then v l * u else 0, funext fun l => ?_⟩
  show ∑ k, (if k = k₀ then v l * u else 0) * Δ k = v l
  rw [Finset.sum_eq_single k₀ (fun k _ h => by rw [if_neg h, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
    if_pos rfl, mul_assoc, hu, mul_one]

/-- For tag shares that are nonzero at a member of `S`, some second key gives any tag. -/
theorem macTags_onto {S : Finset (Fin N)} {t : Fin N → Tag r} {i₀ : Fin N} (hi : i₀ ∈ S) (ht : t i₀ ≠ 0) (v : Tag r) :
    ∃ K' : Fin r → Fin N → Tag r, macTags K' S t = v := by
  obtain ⟨l₀, hl⟩ := Function.ne_iff.1 ht
  obtain ⟨u, hu⟩ := exists_mul_eq_one (a := t i₀ l₀) hl
  refine ⟨fun l i l' => if i = i₀ ∧ l' = l₀ then v l * u else 0, funext fun l => ?_⟩
  show ∑ i ∈ S, ∑ l', (if i = i₀ ∧ l' = l₀ then v l * u else 0) * t i l' = v l
  rw [Finset.sum_eq_single i₀ (fun i _ h => by simp [h]) (fun h => absurd hi h),
    Finset.sum_eq_single l₀ (fun l' _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h),
    if_pos ⟨rfl, rfl⟩, mul_assoc, hu, mul_one]

instance : AddCommGroup (BKeys N r) :=
  inferInstanceAs (AddCommGroup ((Fin N → Key r) × (Key r × (Fin r → Fin N → Tag r))))

/-- **A false sum passes a fresh signer's key with chance at most `q^-r`.** -/
theorem mean_mac_le {Δ : Vec 6 Fq} (hΔ : Δ ≠ 0) (v : Tag r) {L : ℕ} (b : Fin L) (i : Fin N) :
    mean (unif (Fin L → BKeys N r)) (fun Kf => ind (mac ((Kf b).1 i) Δ = v)) ≤ ((q : ℝ≥0∞) ^ r)⁻¹ := by
  rw [← card_tag]
  refine mean_ind_onto' (fun Kf : Fin L → BKeys N r => mac ((Kf b).1 i) Δ) (fun K K' => ?_) (fun y => ?_) v
  · exact mac_add_key ((K b).1 i) ((K' b).1 i) Δ
  · obtain ⟨K, hK⟩ := mac_onto hΔ y
    exact ⟨fun _ => (fun _ => K, 0), hK⟩

/-- **A false message passes a fresh coordinator's keys with chance at most `q^-r`.** -/
theorem mean_macTags_le {ΔM : Vec 6 Fq} {Δt : Fin N → Tag r} {S : Finset (Fin N)} (hΔ : ΔM ≠ 0 ∨ ∃ i ∈ S, Δt i ≠ 0)
    (v : Tag r) {L : ℕ} (b : Fin L) :
    mean (unif (Fin L → BKeys N r)) (fun Kf => ind (mac (Kf b).2.1 ΔM + macTags (Kf b).2.2 S Δt = v)) ≤
      ((q : ℝ≥0∞) ^ r)⁻¹ := by
  rw [← card_tag]
  refine mean_ind_onto' (fun Kf : Fin L → BKeys N r => mac (Kf b).2.1 ΔM + macTags (Kf b).2.2 S Δt) (fun K K' => ?_)
    (fun y => ?_) v
  · show mac ((K b).2.1 + (K' b).2.1) ΔM + macTags ((K b).2.2 + (K' b).2.2) S Δt = _
    rw [mac_add_key, macTags_add_key]; exact add_add_add_comm _ _ _ _
  · rcases hΔ with h | ⟨i₀, hi, h⟩
    · obtain ⟨K, hK⟩ := mac_onto h y
      refine ⟨fun _ => (0, (K, 0)), ?_⟩
      show mac K ΔM + macTags 0 S Δt = y
      rw [hK, macTags_zero_key, add_zero]
    · obtain ⟨K', hK⟩ := macTags_onto hi h y
      refine ⟨fun _ => (0, (0, K')), ?_⟩
      show mac 0 ΔM + macTags K' S Δt = y
      rw [hK, mac_zero_key, zero_add]
end GyreHelped.Blame
