import Freshet.Dealing.Statement.Costs
/-! # Deals, plans and submissions are finite data (proof of `FiniteData`) -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}
theorem finite_deal : Finite (Deal G) := by
  haveI : Finite (Party G → Dig × Scores G) := inferInstance
  haveI : Finite (Party G → Lot G → Dig) := inferInstance
  haveI : Finite (Party G → Fin G.K → Lot G) := inferInstance
  haveI : Finite (Party G → Fin (G.ny + 1) → Lot G) := inferInstance
  exact Finite.of_injective (fun d : Deal G => (d.counted, d.hd, d.cm, d.key, d.keeps)) fun a b h => by
    cases a; cases b; simp_all
theorem card_deal : Nat.card (Deal G) = 2 ^ G.N *
    (256 ^ 64 * Common.q ^ (G.N * (G.reps + G.repsE)) * (256 ^ 64) ^ G.Λ * G.Λ ^ (G.K + (G.ny + 1))) ^ G.N := by
  have hq : Nat.card Fq = Common.q := Nat.card_zmod _
  let e : Deal G ≃ Finset (Party G) × (Party G → Dig × Scores G) × (Party G → Lot G → Dig) × (Party G → Fin G.K → Lot G) ×
      (Party G → Fin (G.ny + 1) → Lot G) :=
    ⟨fun d => (d.counted, d.hd, d.cm, d.key, d.keeps), fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hs : Nat.card (Finset (Party G)) = 2 ^ G.N := by simp
  rw [Nat.card_congr e]
  simp only [Nat.card_prod, Nat.card_fun, hq, hs, Nat.card_fin]
  rw [← pow_add Common.q, ← pow_mul Common.q, mul_comm (G.reps + G.repsE), pow_add G.Λ G.K]
  simp only [mul_pow, mul_assoc]
theorem finite_submission (x : Bytes) (y : Party G → Bytes) :
    Finite {s : Submission G // s.extra = x ∧ ∀ l, (s.held l).extra = y l} := by
  haveI : Finite (Lot G → Dig) := inferInstance
  haveI : Finite (Lot G → RangeKeys.Cover G.toSetting) := inferInstance
  haveI : Finite (Lot G → Op) := inferInstance
  haveI : Finite (Party G → Dig) := inferInstance
  haveI : Finite (Fin G.V → Fin 4 → G.F) := inferInstance
  haveI : Finite (Lot G → Share G) := inferInstance
  haveI : Finite (Party G → (Lot G → Op) × (Lot G → Op) × Op × (Fin G.V → Fin 4 → G.F) × (Lot G → Share G)) := inferInstance
  haveI : Finite (Party G → (Fin G.reps → Fq) × (Fin G.repsE → Fq)) := inferInstance
  refine Finite.of_injective (fun s => (s.1.cm, s.1.bodies, s.1.listed, s.1.roots, (fun l => ((s.1.held l).seed,
    (s.1.held l).op, (s.1.held l).master, (s.1.held l).rows, (s.1.held l).packed)), s.1.masks, s.1.scores)) ?_
  rintro ⟨⟨cm, bo, li, ro, he, ma, sc, ex⟩, rfl, h1⟩ ⟨⟨cm', bo', li', ro', he', ma', sc', ex'⟩, h2, h3⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, h4, rfl, rfl⟩ := h
  obtain rfl : he = he' := funext fun l => by
    have e1 := congrFun h4 l
    have e2 : (he l).extra = (he' l).extra := (h1 l).trans (h3 l).symm
    cases hh : he l; cases hh' : he' l
    simp only [hh, hh', Prod.mk.injEq] at e1 e2
    simp [e1, e2]
  obtain rfl : ex' = ex := h2
  rfl
/-- A plan names at most `N` passing dealers, since they are distinct. -/
theorem Plan.r_lt (π : Plan G) : π.r < G.N := by
  simpa using Fintype.card_le_of_injective _ π.P.injective
theorem finite_plan : Finite (Plan G) := by
  haveI := finite_deal (G := G)
  haveI : Finite (Fin G.K → Fin G.D ↪ Party G) := inferInstance
  haveI : Finite (Fin G.K → Vec 6 Fq) := inferInstance
  haveI : Finite (Fin G.V → Fin G.D → ZMod 512) := inferInstance
  haveI : Finite (Σ r : Fin G.N, Fin (r.val + 1) ↪ Party G) := inferInstance
  refine Finite.of_injective (fun π : Plan G =>
    (π.deal, (⟨⟨π.r, π.r_lt⟩, π.P⟩ : Σ r : Fin G.N, Fin (r.val + 1) ↪ Party G), π.Kd, π.sum, π.rot)) fun a b h => ?_
  obtain ⟨d, r, P, Kd, sum, rot⟩ := a
  obtain ⟨d', r', P', Kd', sum', rot'⟩ := b
  simp only [Prod.mk.injEq, Sigma.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨rfl, ⟨rfl, hP⟩, rfl, rfl, rfl⟩ := h
  rw [eq_of_heq hP]
/-- A session's table has no entry outside the session's keys. -/
theorem ents_outside (κ : Fin G.U) (entries : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))) {κ' : ℕ}
    (h : κ' < G.offset κ ∨ G.offset κ + G.K ≤ κ') : G.ents κ entries κ' = fun _ => none := by
  funext n
  refine dif_neg fun ⟨h1, h2⟩ => ?_
  have h3 : G.K * G.L ≤ (κ' - G.offset κ) * G.L := Nat.mul_le_mul_right _ (by omega)
  have h4 : (κ' - G.offset κ) * G.L + n.val < G.K * G.L := h2
  omega

theorem finiteData : FiniteData := fun _ =>
  ⟨card_deal, finite_plan, finite_submission, fun κ entries _ h => ents_outside κ entries h⟩
end Freshet.Dealing
