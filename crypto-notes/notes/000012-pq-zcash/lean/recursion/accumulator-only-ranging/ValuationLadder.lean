import Mathlib
/-! Theorem 3: the forger's invariant and the ladder. Vectors are scaled by D^2: W = D^2 Z. -/
namespace ValuationLadder
open Finset
variable {R S : Type*} [CommRing R] [CommRing S]

/-- ord γ = k -/
def Level (π : R) (k : ℕ) (γ : R) : Prop := ∃ a, γ = π ^ k * a ∧ ¬ π ∣ a

/-- what we use of π: every element that it does not divide is invertible modulo π -/
def Maximal (π : R) : Prop := ∀ u, ¬ π ∣ u → IsCoprime u π

/-- One step. If ord χ = ord w = k, the prover can pick a with ord a = 0 before the challenge, such that every
challenge c with ord (a + c) = h gives ord (χ + c w) = k + h. -/
theorem ladder_step {π : R} (hπ : Maximal π) (k h : ℕ) {χ w : R} (hχ : Level π k χ) (hw : Level π k w) :
    ∃ a, ¬ π ∣ a ∧ ∀ c, Level π h (a + c) → Level π (k + h) (χ + c * w) := by
  obtain ⟨b, rfl, nb⟩ := hχ
  obtain ⟨u, rfl, nu⟩ := hw
  obtain ⟨s, t, hst⟩ := (hπ u nu).pow_right (n := h + 1)
  refine ⟨b * s, fun hd => nb ?_, fun c ⟨e, he, ne⟩ => ⟨e * u + π * (b * t), ?_, fun hd => ne ?_⟩⟩
  · have : b = b * s * u + π * (b * t * π ^ h) := by linear_combination (-b) * hst
    rw [this]; exact dvd_add (hd.mul_right _) (dvd_mul_right _ _)
  · rw [pow_add]; linear_combination (π ^ k * u) * he - π ^ k * b * hst
  · exact (hπ u nu).symm.dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_right _ _)).mp hd)

/-- χ after the uses of tools 0, ..., J - 1 with challenges c -/
def chi (χ0 : R) (w c : ℕ → R) (J : ℕ) : R := χ0 + ∑ j ∈ range J, c j * w j

/-- The ladder. There is a rule aim that picks a from the current χ. As long as each accepted challenge has
ord (a + c) = h, the next a has ord a = 0 again, so that H4 applies to it, and χ climbs h levels per use. -/
theorem ladder {π : R} (hπ : Maximal π) (h : ℕ) (w : ℕ → R) (hw : ∀ j, Level π (j * h) (w j)) :
    ∃ aim : ℕ → R → R, ∀ χ0, ¬ π ∣ χ0 → ∀ (c : ℕ → R) (J : ℕ),
      (∀ j < J, Level π h (aim j (chi χ0 w c j) + c j)) →
      Level π (J * h) (chi χ0 w c J) ∧ ¬ π ∣ aim J (chi χ0 w c J) := by
  have ex : ∀ j χ, ∃ a, Level π (j * h) χ →
      ¬ π ∣ a ∧ ∀ c, Level π h (a + c) → Level π (j * h + h) (χ + c * w j) := fun j χ => by
    by_cases hχ : Level π (j * h) χ
    · obtain ⟨a, ha⟩ := ladder_step hπ _ h hχ (hw j); exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun k => absurd k hχ⟩
  choose aim haim using ex
  refine ⟨aim, fun χ0 h0 c J hc => ?_⟩
  suffices k : Level π (J * h) (chi χ0 w c J) from ⟨k, (haim _ _ k).1⟩
  induction J with
  | zero => exact ⟨χ0, by simp [chi], h0⟩
  | succ J ih =>
    have := (haim J _ (ih fun j hj => hc j (by omega))).2 _ (hc J (by omega))
    rwa [chi, sum_range_succ, ← add_assoc, add_mul, one_mul]

/-- p | π^d, D = p^l: ord γ ≥ 2 l d gives γ = 0 mod D^2 -/
theorem top (π p : R) (d l m : ℕ) (hp : p ∣ π ^ d) (hm : 2 * l * d ≤ m) (γ : R)
    (h : π ^ m ∣ γ) : (p ^ l) ^ 2 ∣ γ := by
  have : (p ^ l) ^ 2 ∣ π ^ (2 * l * d) := by
    have := pow_dvd_pow_of_dvd hp (l * 2)
    rw [← pow_mul π] at this
    rw [← pow_mul]; convert this using 2; ring
  exact this.trans ((pow_dvd_pow π hm).trans h)

section
variable {ι V : Type*} [AddCommGroup V] [Module S V] (ρ : R →+* S) (Φ : (ι → S) →ₗ[S] V)
  (D : R) (v' : ι → R)

/-- W/D^2 lies in R^m + γ v'/D^2 and its image mod q passes the linear checks Φ with value U.
Describes the state, a tool (γ = w_k, W = centred(w_k v' mod D^2)), and a lie (γ = t'). -/
def Held (W : ι → R) (γ : R) (U : V) : Prop :=
  (∃ Z : ι → R, W = D ^ 2 • Z + γ • v') ∧ Φ (fun k => ρ (W k)) = ρ D ^ 2 • U

theorem held_fold {W τ : ι → R} {γ w : R} {U u : V} (c : R) (h : Held ρ Φ D v' W γ U)
    (ht : Held ρ Φ D v' τ w u) : Held ρ Φ D v' (W + c • τ) (γ + c * w) (U + ρ c • u) := by
  obtain ⟨⟨Z, hZ⟩, hU⟩ := h
  obtain ⟨⟨e, he⟩, hu⟩ := ht
  refine ⟨⟨Z + c • e, ?_⟩, ?_⟩
  · rw [hZ, he]; funext k; simp; ring
  · have : (fun k => ρ ((W + c • τ) k)) = (fun k => ρ (W k)) + ρ c • (fun k => ρ (τ k)) := by
      funext k; simp
    rw [this, map_add, map_smul, hU, hu, smul_add, smul_comm]

/-- A lie: the opening x + t v (mod q), with t' = D t, v' = D v mod q, is held with γ = t'.
In Theorem 3, v is a kernel vector mod q from linear algebra, and need not be short. -/
theorem held_lie (x : ι → R) (t' : R) (t : S) (v : ι → S) (ht : ρ t' = ρ D * t)
    (hv : ∀ k, ρ (v' k) = ρ D * v k) :
    Held ρ Φ D v' (D ^ 2 • x + t' • v') t' (Φ ((fun k => ρ (x k)) + t • v)) := by
  refine ⟨⟨x, rfl⟩, ?_⟩
  rw [← map_smul]; congr 1; funext k; simp [ht, hv]; ring

/-- at γ = 0 mod D^2 the held vector is integral and passes the checks -/
theorem held_finish (hD : IsUnit (ρ D)) {W : ι → R} {γ : R} {U : V} (h : Held ρ Φ D v' W γ U)
    (hγ : D ^ 2 ∣ γ) : ∃ Z : ι → R, W = D ^ 2 • Z ∧ Φ (fun k => ρ (Z k)) = U := by
  obtain ⟨⟨Z, hZ⟩, hU⟩ := h
  obtain ⟨g, rfl⟩ := hγ
  have e : W = D ^ 2 • (Z + g • v') := by rw [hZ, smul_add, smul_smul]
  refine ⟨_, e, (hD.pow 2).smul_left_cancel.mp ?_⟩
  rw [← hU, ← map_smul, e]; congr 1; funext k; simp

/-- After J uses that bring χ to 0 modulo D^2, an integral Z passes the check, and
|D^2 Z| ≤ |W0| + J T b, where b bounds the tools. -/
theorem sink_finish (hD : IsUnit (ρ D)) (nm : (ι → R) → ℝ) (nadd : ∀ x y, nm (x + y) ≤ nm x + nm y)
    (T b : ℝ) (hT : 0 ≤ T) (w c : ℕ → R) (hop : ∀ j x, nm (c j • x) ≤ T * nm x)
    (τ : ℕ → ι → R) (uu : ℕ → V) (hτ : ∀ j, Held ρ Φ D v' (τ j) (w j) (uu j)) (hb : ∀ j, nm (τ j) ≤ b)
    (W0 : ι → R) (χ0 : R) (U0 : V) (h0 : Held ρ Φ D v' W0 χ0 U0) (J : ℕ) (hJ : D ^ 2 ∣ chi χ0 w c J) :
    ∃ Z : ι → R, D ^ 2 • Z = W0 + ∑ j ∈ range J, c j • τ j ∧
      Φ (fun k => ρ (Z k)) = U0 + ∑ j ∈ range J, ρ (c j) • uu j ∧
      nm (D ^ 2 • Z) ≤ nm W0 + J * (T * b) := by
  have key : ∀ K, Held ρ Φ D v' (W0 + ∑ j ∈ range K, c j • τ j) (chi χ0 w c K)
      (U0 + ∑ j ∈ range K, ρ (c j) • uu j) ∧
      nm (W0 + ∑ j ∈ range K, c j • τ j) ≤ nm W0 + K * (T * b) := by
    intro K
    induction K with
    | zero => exact ⟨by simpa [chi] using h0, by simp⟩
    | succ K ih =>
      rw [chi, sum_range_succ, sum_range_succ, sum_range_succ, ← add_assoc, ← add_assoc, ← add_assoc]
      refine ⟨held_fold ρ Φ _ v' _ ih.1 (hτ K), ?_⟩
      have := nadd (W0 + ∑ j ∈ range K, c j • τ j) (c K • τ K)
      have := hop K (τ K)
      have := mul_le_mul_of_nonneg_left (hb K) hT
      push_cast; linarith [ih.2]
  obtain ⟨Z, hZ, hΦ⟩ := held_finish ρ Φ _ v' hD (key J).1 hJ
  exact ⟨Z, hZ.symm, hΦ, hZ ▸ (key J).2⟩
end

/-- The climb without retries, for residue field F_2. Each use takes a tool with the order of the current χ, and
any challenge outside (π). Then J uses give ord χ ≥ J. -/
theorem noretry {π : R} (hπ : Maximal π) (hreg : π ∈ nonZeroDivisors R)
    (h2 : ∀ a c : R, ¬ π ∣ a → ¬ π ∣ c → π ∣ a + c) (χ0 : R) (w c : ℕ → R) (J : ℕ)
    (hc : ∀ j < J, ¬ π ∣ c j) (hw : ∀ j < J, ∃ k, Level π k (chi χ0 w c j) ∧ Level π k (w j)) :
    π ^ J ∣ chi χ0 w c J := by
  induction J with
  | zero => simp
  | succ J ih =>
    have ih := ih (fun j hj => hc j (by omega)) (fun j hj => hw j (by omega))
    obtain ⟨k, ⟨b, hb, nb⟩, u, hu, nu⟩ := hw J (by omega)
    have hk : J ≤ k := by
      by_contra hlt
      obtain ⟨e, he⟩ := (pow_dvd_pow π (show k + 1 ≤ J by omega)).trans ih
      refine nb ⟨e, (mul_cancel_left_mem_nonZeroDivisors (pow_mem hreg k)).mp ?_⟩
      rw [← hb, he]; ring
    have ncu : ¬ π ∣ c J * u := fun hd => hc J (by omega) ((hπ u nu).symm.dvd_of_dvd_mul_right hd)
    have e : chi χ0 w c (J + 1) = π ^ k * (b + c J * u) := by
      rw [chi, sum_range_succ, ← add_assoc, ← chi, hb, hu]; ring
    rw [e, pow_succ]
    exact mul_dvd_mul (pow_dvd_pow π hk) (h2 _ _ nb ncu)

/-! The hypotheses on π hold in the ring of Theorem 3. -/
section ring
open Polynomial
abbrev Rd (k : ℕ) := AdjoinRoot (X ^ 2 ^ k + 1 : ℤ[X])
noncomputable def piD (k : ℕ) : Rd k := 1 - AdjoinRoot.root _

lemma root_pow (k : ℕ) : (AdjoinRoot.root _ : Rd k) ^ 2 ^ k = -1 := by
  have := AdjoinRoot.eval₂_root (X ^ 2 ^ k + 1 : ℤ[X])
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at this
  exact eq_neg_of_add_eq_zero_left this

lemma pi_dvd_two (k : ℕ) : piD k ∣ 2 := by
  have := sub_dvd_pow_sub_pow (1 : Rd k) (AdjoinRoot.root _) (2 ^ k)
  rwa [root_pow, one_pow, sub_neg_eq_add, one_add_one_eq_two] at this

lemma zero_or_one (k : ℕ) (a : Rd k) : piD k ∣ a ∨ piD k ∣ a - 1 := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
  have h1 : piD k ∣ ((f.eval 1 : ℤ) : Rd k) - AdjoinRoot.mk _ f := by
    have := sub_dvd_eval_sub (1 : Rd k) (AdjoinRoot.root _) (f.map (Int.castRingHom _))
    rw [eval_one_map, eval_map] at this
    rw [← AdjoinRoot.aeval_eq, aeval_def, RingHom.ext_int (algebraMap ℤ _) (Int.castRingHom _)]; exact this
  rcases Int.even_or_odd' (f.eval 1) with ⟨n, hn | hn⟩ <;> rw [hn] at h1 <;> push_cast at h1
  · left; simpa using dvd_sub ((pi_dvd_two k).mul_right n) h1
  · right
    have := dvd_sub ((pi_dvd_two k).mul_right n) h1
    convert this using 1; ring

theorem ring_instance (k : ℕ) :
    Maximal (piD k) ∧ ¬ piD k ∣ 1 ∧ 2 ∣ piD k ^ 2 ^ k ∧ piD k ∈ nonZeroDivisors (Rd k) ∧
      ∀ a c, ¬ piD k ∣ a → ¬ piD k ∣ c → piD k ∣ a + c := by
  refine ⟨fun u hu => ?_, fun hd => ?_, ?_, ?_, fun a c ha hc => ?_⟩
  · obtain ⟨e, he⟩ := (zero_or_one k u).resolve_left hu
    exact ⟨1, -e, by linear_combination he⟩
  · let φ : Rd k →+* ZMod 2 := AdjoinRoot.lift (Int.castRingHom _) 1 (by simp; decide)
    have := map_dvd φ hd
    have h1 : φ (AdjoinRoot.root _) = 1 := AdjoinRoot.lift_root _
    simp [piD, h1] at this
  · obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq Nat.prime_two (piD k) (AdjoinRoot.root _ : Rd k) k
    rw [root_pow, piD, sub_add_cancel, one_pow, ← piD] at hr
    exact ⟨1 - piD k * AdjoinRoot.root _ * r, by push_cast at hr; linear_combination -hr⟩
  · have hm : (X ^ 2 ^ k + 1 : ℤ[X]).Monic := by
      simpa using monic_X_pow_add_C (1 : ℤ) (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k))
    haveI := Module.Free.of_basis (AdjoinRoot.powerBasis' hm).basis
    obtain ⟨e, he⟩ := pi_dvd_two k
    refine mem_nonZeroDivisors_iff_left.mpr fun y hy => ?_
    have : (2 : ℤ) • y = 0 := by rw [zsmul_eq_mul]; push_cast; rw [he]; linear_combination e * hy
    simpa using (smul_eq_zero.mp this)
  · have := dvd_add (dvd_add ((zero_or_one k a).resolve_left ha) ((zero_or_one k c).resolve_left hc))
      (pi_dvd_two k)
    convert this using 1; ring
end ring

end ValuationLadder
#print axioms ValuationLadder.ladder
#print axioms ValuationLadder.held_fold
#print axioms ValuationLadder.held_lie
#print axioms ValuationLadder.sink_finish
#print axioms ValuationLadder.top
#print axioms ValuationLadder.noretry
#print axioms ValuationLadder.ring_instance
