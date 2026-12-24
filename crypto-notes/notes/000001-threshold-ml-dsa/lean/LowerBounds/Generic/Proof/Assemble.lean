import LowerBounds.Generic.Proof.Steps
import LowerBounds.Generic.Proof.SimStep
import LowerBounds.Generic.Proof.Signer
import Fips204.Proof.Correct
/-! # The assembly: the flooding, Shamir's secrecy, the CPA and PRF games as they stand, and the step to the signer -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact

theorem unforgeable_holds : Unforgeable := by
  intro S K _ _ ρ E B' Q B hS h
  have s1 := simStep ρ E B' Q B h
  obtain ⟨-, hP, hNP, hC, -⟩ := h
  have s2 : law (hyb1 ρ E B) = law (E.cpaGame (toCpaA ρ E) (toCpaD ρ E B) true) := by
    rw [law_hyb1, shape_deal ρ E B _ hP hC hNP, law_cpa]; rfl
  have s3 : law (E.cpaGame (toCpaA ρ E) (toCpaD ρ E B) false) =
      shape ρ E B (fun _ _ => ρ.blank) fun _ => PMF.uniformOfFintype _ := by
    rw [law_cpa]; rfl
  have s4 := prf_split ρ E B
  have s5 := signerStep ρ E hS B
  rw [s2] at s1
  unfold flood at s1
  unfold loss FHE.cpa
  rw [s3]
  linarith

theorem law_draw {α β : Type} (p : PMF α) (f : α → β) : law (sample p >>= fun a => (pure (f a) : Game β)) = p.map f := by
  rw [law_bind, law_sample]
  simp only [law_pure]
  exact PMF.bind_pure_comp _ _

/-- The secret key that key generation gives holds `tr = H(pk)`, or both are empty. -/
theorem keygen_tr (X : Fips204.Xof) (b : Fips204.Bound) (xi : Bytes) :
    let p := (Fips204.keyGenInternal Fips204.ml65 X b xi).getD ([], [])
    (Fips204.skDecode Fips204.ml65 p.2).tr = if p.1 = [] then [] else X.h p.1 64 := by
  cases h : Fips204.keyGenInternal Fips204.ml65 X b xi with
  | none => simp [Fips204.skDecode, Fips204.part]
  | some p =>
    obtain ⟨pk, sk⟩ := p
    have hp := Fips204.paired (.inr (.inl rfl)) h
    have hl : pk ≠ [] := by
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      intro h0
      have := congrArg List.length h0
      rw [Fips204.pkEncode, List.length_append, Fips204.part_h _ (by omega)] at this
      simp at this
    obtain ⟨A, -, -, -, -, -, ht⟩ := hp
    simpa [hl] using ht

/-- The standard's signer is `signMu` on uniform `rnd`. -/
theorem standard_hedged (X : Fips204.Xof) (b : Fips204.Bound) : (standard X b).Hedged := by
  intro k hk msg
  have htr : (Fips204.skDecode Fips204.ml65 k.2).tr = if k.1.1 = [] then [] else X.h k.1.1 64 := by
    have e : law (standard X b).Γ.keygen = (unif (Fin 32 → Fin 256)).map fun xi =>
        let p := (Fips204.keyGenInternal Fips204.ml65 X b (List.ofFn xi)).getD ([], [])
        (((p.1, Vector.replicate 6 (Vector.replicate 256 0)), p.2) : (Bytes × Vector Fips204.R 6) × Bytes) :=
      law_draw _ _
    rw [e] at hk
    obtain ⟨xi, -, hx⟩ := (PMF.mem_support_map_iff _ _ _).1 hk
    subst hx
    exact keygen_tr X b _
  have e : law ((standard X b).Γ.sign k.2 msg) = (unif (Fin 32 → Fin 256)).map fun rnd =>
      Fips204.signInternal Fips204.ml65 X b k.2 msg (List.ofFn rnd) := law_draw _ _
  rw [e]
  simp only [Fips204.signInternal, htr]
  rfl

theorem standard_holds : Standard := fun X b K _ _ ρ E B' Q B h =>
  unforgeable_holds (standard X b) K ρ E B' Q B (standard_hedged X b) h

end LowerBounds.Generic
