import Mathlib
open Finset
namespace BroadcastKeyShift
/-- distance to the nearest multiple of D -/
def dist (D v : ℤ) : ℤ := min (v % D) (D - v % D)
def bit (D v : ℤ) : ℤ := if D ≤ 2 * (v % D) then 1 else 0
/-- owner's reconciliation from w and one table answer T -/
def recon (D B w T : ℤ) : ℤ := if B < dist D w then w / D else (2 * w + D) / (2 * D) - T

lemma dm {D : ℤ} (hD : 0 < D) (v k r : ℤ) (h : v = D * k + r) (h0 : 0 ≤ r) (h1 : r < D) :
    v / D = k ∧ v % D = r := (Int.ediv_emod_unique hD).2 ⟨by linarith, h0, h1⟩

/-- far: no boundary between v and w; margin is kept (c = 0: the follow case; c = 2B: margin 3B) -/
theorem far {D B c v w : ℤ} (hD : 0 < D) (hc : 0 ≤ c) (h : |v - w| ≤ B) (hf : B + c < dist D w) :
    v / D = w / D ∧ c < dist D v := by
  have e := Int.mul_ediv_add_emod w D
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp only [dist, lt_min_iff] at hf ⊢
  obtain ⟨a, b⟩ := dm hD v (w / D) (w % D + (v - w)) (by linarith) (by linarith) (by linarith)
  rw [b]; exact ⟨a, by linarith, by linarith⟩

theorem near {D B v w : ℤ} (hB : 0 ≤ B) (h4 : 4 * B < D) (h : |v - w| ≤ B) (hn : dist D w ≤ B) :
    dist D v ≤ 2 * B ∧ v / D = (2 * w + D) / (2 * D) - bit D v := by
  have hD : 0 < D := by linarith
  have e := Int.mul_ediv_add_emod w D
  have r0 := Int.emod_nonneg w hD.ne'
  have r1 := Int.emod_lt_of_pos w hD
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp only [dist, min_le_iff, bit] at hn ⊢
  rcases hn with hn | hn
  · have j := (dm (D := 2 * D) (by linarith) (2 * w + D) (w / D) (2 * (w % D) + D)
      (by linarith) (by linarith) (by linarith)).1
    rw [j]
    by_cases s : 0 ≤ w % D + (v - w)
    · obtain ⟨a, b⟩ := dm hD v (w / D) (w % D + (v - w)) (by linarith) s (by linarith)
      rw [a, b, ite_eq_right (by linarith)]; exact ⟨Or.inl (by linarith), by ring⟩
    · obtain ⟨a, b⟩ := dm hD v (w / D - 1) (w % D + (v - w) + D) (by linarith) (by linarith) (by linarith)
      rw [a, b, ite_eq_left (by linarith)]; exact ⟨Or.inr (by linarith), by ring⟩
  · have j := (dm (D := 2 * D) (by linarith) (2 * w + D) (w / D + 1) (2 * (w % D) - D)
      (by linarith) (by linarith) (by linarith)).1
    rw [j]
    by_cases s : w % D + (v - w) < D
    · obtain ⟨a, b⟩ := dm hD v (w / D) (w % D + (v - w)) (by linarith) (by linarith) s
      rw [a, b, ite_eq_left (by linarith)]; exact ⟨Or.inr (by linarith), by ring⟩
    · obtain ⟨a, b⟩ := dm hD v (w / D + 1) (w % D + (v - w) - D) (by linarith) (by linarith) (by linarith)
      rw [a, b, ite_eq_right (by linarith)]; exact ⟨Or.inl (by linarith), by ring⟩

lemma shift {D : ℤ} (hD : 0 < D) (u k : ℤ) : (u + D * k) / D = u / D + k ∧ (u + D * k) % D = u % D :=
  dm hD _ _ _ (by have := Int.mul_ediv_add_emod u D; linarith) (Int.emod_nonneg u hD.ne') (Int.emod_lt_of_pos u hD)

/-- zone lemma mod q = D*P: a table answer that is right whenever v lies within 2B of a boundary gives the mixer's top modulo P -/
theorem follow {D B P v w z k T : ℤ} (hB : 0 ≤ B) (h4 : 4 * B < D) (hz : |z| ≤ B)
    (hv : v = w + z + D * (P * k)) (hT : dist D v ≤ 2 * B → T = bit D v) :
    recon D B w T % P = (v / D) % P := by
  have hD : 0 < D := by linarith
  obtain ⟨a, b⟩ := shift hD (w + z) (P * k)
  have h : |w + z - w| ≤ B := by simpa using hz
  have hd : dist D v = dist D (w + z) := by simp only [dist, hv, b]
  have hb : bit D v = bit D (w + z) := by simp only [bit, hv, b]
  rw [hv, a, Int.add_mul_emod_self_left]
  unfold recon
  split_ifs with c
  · rw [(far (c := 0) hD le_rfl h (by simpa using c)).1]
  · obtain ⟨n1, n2⟩ := near hB h4 h (not_lt.1 c)
    rw [hT (hd ▸ n1), hb, n2]

/-- adding D*rho shifts the top by rho modulo 2 and keeps the distance to the boundary and the hint bit -/
theorem top_xor {D : ℤ} (hD : 0 < D) (u rho : ℤ) :
    ((u + D * rho) / D) % 2 = (u / D + rho) % 2 ∧ dist D (u + D * rho) = dist D u ∧
    bit D (u + D * rho) = bit D u := by
  obtain ⟨a, b⟩ := shift hD u rho
  simp only [dist, bit, a, b, and_self]

variable {n n' : ℕ}
/-- v - w = y + <r,f> - <e,s> (any commutative ring, so also mod q) -/
theorem noise {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n') R) (r f : Fin n → R) (e s : Fin n' → R) (y c : R) :
    (r ⬝ᵥ (A.mulVec s + f) + y + c) - ((Matrix.vecMul r A + e) ⬝ᵥ s + c) = y + (r ⬝ᵥ f - e ⬝ᵥ s) := by
  rw [dotProduct_add, add_dotProduct, Matrix.dotProduct_mulVec]; ring

/-- Cauchy-Schwarz on the joint row: |<r,f> - <e,s>| ≤ G if br2 * (n+n') * be^2 ≤ G^2 -/
theorem noise_bound (r f : Fin n → ℤ) (e s : Fin n' → ℤ) (be br2 G : ℤ) (hG : 0 ≤ G)
    (hf : ∀ i, |f i| ≤ be) (hs : ∀ j, |s j| ≤ be) (hr : r ⬝ᵥ r + e ⬝ᵥ e ≤ br2)
    (hb : br2 * ((n + n') * be ^ 2) ≤ G ^ 2) : |r ⬝ᵥ f - e ⬝ᵥ s| ≤ G := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n ⊕ Fin n')) (Sum.elim r e) (Sum.elim f (-s))
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, mul_neg, neg_sq,
    Finset.sum_neg_distrib] at cs
  have f2 : ∑ i, f i ^ 2 ≤ n * be ^ 2 := by
    have := Finset.sum_le_card_nsmul univ (fun i => f i ^ 2) (be ^ 2)
      (fun i _ => sq_le_sq' (abs_le.1 (hf i)).1 (abs_le.1 (hf i)).2)
    simpa using this
  have s2 : ∑ j, s j ^ 2 ≤ n' * be ^ 2 := by
    have := Finset.sum_le_card_nsmul univ (fun i => s i ^ 2) (be ^ 2)
      (fun i _ => sq_le_sq' (abs_le.1 (hs i)).1 (abs_le.1 (hs i)).2)
    simpa using this
  have r2 : ∑ i, r i ^ 2 + ∑ j, e j ^ 2 ≤ br2 := by simpa [dotProduct, sq] using hr
  have p1 : 0 ≤ ∑ i, r i ^ 2 + ∑ j, e j ^ 2 := by positivity
  have p2 : 0 ≤ ∑ i, f i ^ 2 + ∑ j, s j ^ 2 := by positivity
  have : (r ⬝ᵥ f - e ⬝ᵥ s) ^ 2 ≤ G ^ 2 := by
    have := mul_le_mul r2 (show ∑ i, f i ^ 2 + ∑ j, s j ^ 2 ≤ (n + n') * be ^ 2 by linarith) p2 (p1.trans r2)
    simp only [dotProduct, sub_eq_add_neg]; linarith
  exact abs_le_of_sq_le_sq' this hG |> abs_le.2

/-- The follow theorem for one row, end to end: p, u, v, w are any integer representatives mod q = D*P -/
theorem follow_row (A : Matrix (Fin n) (Fin n') ℤ) (r f p : Fin n → ℤ) (e s u : Fin n' → ℤ)
    {D P B By G be br2 y c v w T : ℤ} (hG : 0 ≤ G) (hy : |y| ≤ By) (hB : By + G ≤ B) (h4 : 4 * B < D)
    (hf : ∀ i, |f i| ≤ be) (hs : ∀ j, |s j| ≤ be) (hr : r ⬝ᵥ r + e ⬝ᵥ e ≤ br2)
    (hb : br2 * ((n + n') * be ^ 2) ≤ G ^ 2)
    (hp : ∀ i, D * P ∣ (p - (A.mulVec s + f)) i) (hu : ∀ j, D * P ∣ (u - (Matrix.vecMul r A + e)) j)
    (hv : D * P ∣ v - (r ⬝ᵥ p + y + c)) (hw : D * P ∣ w - (u ⬝ᵥ s + c))
    (hT : dist D v ≤ 2 * B → T = bit D v) : recon D B w T % P = (v / D) % P := by
  have nb := noise_bound r f e s be br2 G hG hf hs hr hb
  have id := noise A r f e s y c
  have d1 : D * P ∣ r ⬝ᵥ p - r ⬝ᵥ (A.mulVec s + f) := by
    rw [← dotProduct_sub]; exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (hp i) _
  have d2 : D * P ∣ u ⬝ᵥ s - (Matrix.vecMul r A + e) ⬝ᵥ s := by
    rw [← sub_dotProduct]; exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_right (hu i) _
  obtain ⟨k, hk⟩ := dvd_sub (dvd_add hv d1) (dvd_add hw d2)
  have hz : |y + (r ⬝ᵥ f - e ⬝ᵥ s)| ≤ B := (abs_add_le _ _).trans (by linarith)
  exact follow (k := k) ((abs_nonneg _).trans hz) h4 hz (by linarith [mul_assoc D P k]) hT

/-- The mixer must post hint bits within 2B: if the table is right only within B, the owner can get the wrong bit. -/
theorem narrow_fails : ∃ D B v w T : ℤ, 0 ≤ B ∧ 4 * B < D ∧ |v - w| ≤ B ∧ (T = 0 ∨ T = 1) ∧
    (dist D v ≤ B → T = bit D v) ∧ recon D B w T % 2 ≠ (v / D) % 2 :=
  ⟨20, 2, 3, 1, 1, by decide⟩

/-- The owner must ignore the table far from a boundary, where its answer is junk. -/
theorem always_asking_fails : ∃ D B v T : ℤ, 0 ≤ B ∧ 4 * B < D ∧ (T = 0 ∨ T = 1) ∧ 2 * B < dist D v ∧
    recon D B v T % 2 = (v / D) % 2 ∧ ((2 * v + D) / (2 * D) - T) % 2 ≠ (v / D) % 2 :=
  ⟨20, 2, 5, 1, by decide⟩
end BroadcastKeyShift
#print axioms BroadcastKeyShift.follow
#print axioms BroadcastKeyShift.far
#print axioms BroadcastKeyShift.top_xor
#print axioms BroadcastKeyShift.noise
#print axioms BroadcastKeyShift.noise_bound
#print axioms BroadcastKeyShift.follow_row
#print axioms BroadcastKeyShift.narrow_fails
#print axioms BroadcastKeyShift.always_asking_fails
