import GyreHelped.Engine.Statement.Claims
import GyreHelped.Engine.Proof.Check.Natural
import GyreHelped.Engine.Proof.Shares.Points
/-! # Plans read on polynomials

A helper's plan is the plan on polynomials read at its point, and the plan in the clear is the plan on polynomials read at the
lanes. This file gives the tools for that reading: what a mapped plan's first node says of the plan (`Plan.after_map` and
`Plan.run_map` carry a map along a run), the polynomial through the honest helpers' points, the maps from polynomials to points
and lanes, and the two readings of a signing batch and of batch 1 of key generation. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

/-! ## The first node of a mapped plan -/

namespace Plan
variable {κ : ℕ} {S S' α β : Type} {f : S → S'} {g : α → β} {c : Plan κ S α}
theorem map_eq_deal {r n : ℕ} {k : Plan κ S' β} (h : c.map f g = .deal r n k) : ∃ k₀, c = .deal r n k₀ ∧ k = k₀.map f g := by
  cases c <;> simp only [map, reduceCtorEq, deal.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl⟩
theorem map_eq_show {v : List (Show S')} {k : List (Fin κ → Fq) → Plan κ S' β} (h : c.map f g = .show v k) :
    ∃ v₀ k₀, c = .show v₀ k₀ ∧ v = v₀.map (Show.map f) ∧ k = fun o => (k₀ o).map f g := by
  cases c <;> simp only [map, reduceCtorEq, show.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩
theorem map_eq_echo {k : Plan κ S' β} (h : c.map f g = .echo k) : ∃ k₀, c = .echo k₀ ∧ k = k₀.map f g := by
  cases c <;> simp only [map, reduceCtorEq, echo.injEq] at h
  exact ⟨_, rfl, h.symm⟩
theorem map_eq_take {k : Plan κ S' β} (h : c.map f g = .take k) : ∃ k₀, c = .take k₀ ∧ k = k₀.map f g := by
  cases c <;> simp only [map, reduceCtorEq, take.injEq] at h
  exact ⟨_, rfl, h.symm⟩
theorem map_eq_list {v : List (S' × ℕ)} {k : List Fq[X] → Plan κ S' β} (h : c.map f g = .list v k) :
    ∃ v₀ k₀, c = .list v₀ k₀ ∧ v = v₀.map (Prod.map f id) ∧ k = fun ps => (k₀ ps).map f g := by
  cases c <;> simp only [map, reduceCtorEq, list.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩
theorem map_eq_coin {t : Tag} {k : Ext Fq → Plan κ S' β} (h : c.map f g = .coin t k) :
    ∃ k₀, c = .coin t k₀ ∧ k = fun r => (k₀ r).map f g := by
  cases c <;> simp only [map, reduceCtorEq, coin.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl⟩
theorem map_eq_sealed {v : List (S' × ℕ)} {k : List Fq[X] → Plan κ S' β} (h : c.map f g = .sealed v k) :
    ∃ v₀ k₀, c = .sealed v₀ k₀ ∧ v = v₀.map (Prod.map f id) ∧ k = fun ps => (k₀ ps).map f g := by
  cases c <;> simp only [map, reduceCtorEq, sealed.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩
theorem map_eq_pass {b : β} (h : c.map f g = .pass b) : ∃ a, c = .pass a ∧ b = g a := by
  cases c <;> simp only [map, reduceCtorEq, pass.injEq] at h
  exact ⟨_, rfl, h.symm⟩
theorem map_eq_stop (h : c.map f g = .stop) : c = .stop := by
  cases c <;> simp only [map, reduceCtorEq] at h
  rfl
theorem passed_map : (c.map f g).Passed ↔ c.Passed := by cases c <;> simp [map, Passed]
theorem stopped_map : (c.map f g).Stopped ↔ c.Stopped := by cases c <;> simp [map, Stopped]
end Plan

/-! ## The polynomial through the honest helpers' points -/

variable {p : Setup} {L : Layer.LockField}

theorem Setup.Ok.helperPt_injective (hp : p.Ok) : Injective (helperPt : Fin p.M → Fq) :=
  Engine.helperPt_injective (by have := hp.1.small; have := hp.1.1; omega)
theorem Setup.mem_honest {a : Fin p.M} : a ∈ p.honest ↔ a ∉ p.Ch := by simp [Setup.honest]
/-- More than `D₀` helpers are honest, since `2 D₀ < M` and at most `h ≤ D₀` are corrupt. -/
theorem Setup.Ok.D₀_lt_honest (hp : p.Ok) : p.D₀ < #p.honest := by
  have h1 : #p.honest = p.M - #p.Ch := by
    rw [Setup.honest, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  obtain ⟨⟨k1, -, k3, -⟩, -, -, -, hc, -⟩ := hp
  have : p.D₀ = p.h + p.κ - 1 := rfl
  omega
theorem Setup.Ok.h_lt_honest (hp : p.Ok) : p.h < #p.honest := by
  have := hp.D₀_lt_honest
  have h1 := hp.1.1
  have : p.D₀ = p.h + p.κ - 1 := rfl
  omega
/-- At each honest helper's point it takes the given value. -/
theorem honestPoly_eval (hp : p.Ok) (v : Fin p.M → Fq) {a : Fin p.M} (ha : a ∉ p.Ch) :
    (honestPoly v).eval (helperPt a) = v a :=
  Lagrange.eval_interpolate_at_node v hp.helperPt_injective.injOn (Setup.mem_honest.2 ha)
/-- Its degree is below the count of honest helpers. -/
theorem honestPoly_natDegree_lt (hp : p.Ok) (v : Fin p.M → Fq) : (honestPoly v).natDegree < #p.honest := by
  by_cases h0 : honestPoly v = 0
  · rw [h0, natDegree_zero]; exact lt_of_le_of_lt (Nat.zero_le _) hp.D₀_lt_honest
  · exact (natDegree_lt_iff_degree_lt h0).2 (Lagrange.degree_interpolate_lt v hp.helperPt_injective.injOn)
/-- A polynomial of degree below the count of honest helpers that takes the values `v` at their points is `honestPoly v`. -/
theorem honestPoly_eq (hp : p.Ok) {P : Fq[X]} (hP : P.natDegree < #p.honest) {v : Fin p.M → Fq}
    (hv : ∀ a, a ∉ p.Ch → P.eval (helperPt a) = v a) : honestPoly v = P :=
  (Lagrange.eq_interpolate_of_eval_eq v hp.helperPt_injective.injOn
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hP)) fun a ha => hv a (Setup.mem_honest.1 ha)).symm
/-- So such a polynomial is `honestPoly` of its own values. -/
theorem honestPoly_eval_self (hp : p.Ok) {P : Fq[X]} (hP : P.natDegree < #p.honest) :
    honestPoly (fun a : Fin p.M => P.eval (helperPt a)) = P := honestPoly_eq hp hP fun _ _ => rfl
/-- It reads the honest helpers' values alone. -/
theorem honestPoly_congr {v w : Fin p.M → Fq} (h : ∀ a, a ∉ p.Ch → v a = w a) : honestPoly v = honestPoly w :=
  Lagrange.interpolate_eq_of_values_eq_on v w fun a ha => h a (Setup.mem_honest.1 ha)
/-- The honest points fit a degree `d` below their count exactly when `honestPoly` has degree at most `d`. -/
theorem fitsOn_honest_iff (hp : p.Ok) {d : ℕ} (hd : d < #p.honest) {v : Fin p.M → Fq} :
    FitsOn p.honest d v ↔ (honestPoly v).natDegree ≤ d :=
  ⟨fun ⟨P, h1, h2⟩ => by
      rw [honestPoly_eq hp (lt_of_le_of_lt h1 hd) fun a ha => h2 a (Setup.mem_honest.2 ha)]; exact h1,
    fun h => ⟨_, h, fun a ha => honestPoly_eval hp v (Setup.mem_honest.1 ha)⟩⟩

/-! ## From polynomials to points and lanes -/

@[simp] theorem evalAt_apply (x : Fq) (P : Fq[X]) : evalAt x P = P.eval x := rfl
@[simp] theorem toLanes_apply (κ : ℕ) (P : Fq[X]) (s : Fin κ) : toLanes κ P s = P.eval (lanePt s) := rfl
theorem evalAt_comp_lanePoly (κ : ℕ) (x : Fq) : evalAt x ∘ₗ lanePoly κ = At κ x := rfl
theorem evalAt_comp_lanePoly_helper {κ : ℕ} (a : Fin p.M) : evalAt (helperPt a) ∘ₗ lanePoly κ = pubAt a := rfl
theorem laneBasis_eval {κ : ℕ} (hκ : κ ≤ q) (s t : Fin κ) : (laneBasis s).eval (lanePt t) = if s = t then 1 else 0 := by
  simp only [laneBasis, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  split_ifs with e
  · subst e
    refine prod_eq_one fun u hu => inv_mul_cancel₀ (sub_ne_zero.2 fun h => ?_)
    exact (mem_erase.1 hu).1 (lanePt_injective hκ h).symm
  · exact prod_eq_zero (i := t) (mem_erase.2 ⟨fun h => e h.symm, mem_univ _⟩) (by simp)
/-- The lanes of the public value of lanes `ℓ` are `ℓ`. -/
theorem toLanes_comp_lanePoly {κ : ℕ} (hκ : κ ≤ q) : toLanes κ ∘ₗ lanePoly κ = LinearMap.id := by
  ext ℓ t
  simp [lanePoly, eval_finset_sum, laneBasis_eval hκ, Pi.single_apply, eq_comm]
/-- A show read at a point has the value of the show at that point. -/
theorem Show.value_evalAt (x : Fq) (y : Show Fq[X]) : (y.map (evalAt x)).value = y.value.eval x := by
  obtain ⟨ps, l⟩ := y
  simp only [Show.map, Show.value, eval_add, evalAt_apply, List.map_map, add_left_inj]
  induction ps with
  | nil => simp
  | cons a ps ih => simp [ih]
/-- A show read on the lanes has the lanes of the show's value. -/
theorem Show.value_toLanes (κ : ℕ) (y : Show Fq[X]) : (y.map (toLanes κ)).value = toLanes κ y.value := by
  obtain ⟨ps, l⟩ := y
  funext s
  simp only [Show.map, Show.value, toLanes_apply, eval_add, List.map_map, Pi.add_apply, add_left_inj]
  induction ps with
  | nil => simp
  | cons a ps ih => simp [ih]

/-! ## A batch read at a helper and on the lanes -/

section Batch
variable {S S' : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S']
/-- A linear map sends a signing batch to the batch on the mapped tapes. -/
theorem signOn_map (hK : Check.Natural) (hC : Circuit.Natural) (pub : (Fin p.κ → Fq) →ₗ[Fq] S) (f : S →ₗ[Fq] S')
    (t : TaskNo p) (A : Mat) (τ τ' : ℕ → S) :
    (signOn pub t A τ τ').map f (fun o b => (o b).map f) = signOn (f ∘ₗ pub) t A (f ∘ τ) (f ∘ τ') := by
  unfold signOn
  rw [hK p.toGeometry pub f, hC p.κ t.val pub f A τ]
/-- A linear map sends batch 1 of key generation to batch 1 on the mapped tapes. -/
theorem keyOn_map (hK : Check.Natural) (hN : Key.Natural) (M h : ℕ) (pub : (Fin 1 → Fq) →ₗ[Fq] S) (f : S →ₗ[Fq] S')
    (τ τ' : ℕ → S) :
    (batch (Key.geo M h) pub Key.tapeLen Key.showLen τ τ' (Key.circuit pub τ)).map f (Option.map (Key.Out1.map f)) =
      batch (Key.geo M h) (f ∘ₗ pub) Key.tapeLen Key.showLen (f ∘ τ) (f ∘ τ') (Key.circuit (f ∘ₗ pub) (f ∘ τ)) := by
  rw [hK (Key.geo M h) pub f, hN.1 f pub τ]
end Batch

/-- **A helper's signing plan is the plan on polynomials read at its point**, for polynomial tapes that take the helper's held
values there. -/
theorem signPlan_eq_map (hK : Check.Natural) (hC : Circuit.Natural) (expandA : Rho → Mat) (ω : Table p L) {x : Proc p p.κ}
    {a : Fin p.M} {ns : Fin p.M → Nonce p} (ha : x.party = .inl a) (hn : x.nonces = some ns) (V : List (Input p.κ))
    {τP τP' : ℕ → Fq[X]} (h0 : ∀ i, (τP i).eval (helperPt a) = (x.held ω (.inl (x.task, ns)) V 0).1 i)
    (h1 : ∀ i, (τP' i).eval (helperPt a) = (x.held ω (.inl (x.task, ns)) V 1).1 i) :
    x.signPlan expandA ω V = (signOn (lanePoly p.κ) x.task (expandA x.pk.1) τP τP').map (evalAt (helperPt a))
      fun o b => (o b).map (evalAt (helperPt a)) := by
  have e0 : evalAt (helperPt a) ∘ τP = (x.held ω (.inl (x.task, ns)) V 0).1 := funext h0
  have e1 : evalAt (helperPt a) ∘ τP' = (x.held ω (.inl (x.task, ns)) V 1).1 := funext h1
  rw [signOn_map hK hC, evalAt_comp_lanePoly_helper, e0, e1]
  unfold Proc.signPlan
  rw [ha, hn]
  rfl
/-- The same for where the batch stands at the view. -/
theorem signAt_eq_map (hK : Check.Natural) (hC : Circuit.Natural) (expandA : Rho → Mat) (ω : Table p L) {x : Proc p p.κ}
    {a : Fin p.M} {ns : Fin p.M → Nonce p} (ha : x.party = .inl a) (hn : x.nonces = some ns) (V : List (Input p.κ))
    {τP τP' : ℕ → Fq[X]} (h0 : ∀ i, (τP i).eval (helperPt a) = (x.held ω (.inl (x.task, ns)) V 0).1 i)
    (h1 : ∀ i, (τP' i).eval (helperPt a) = (x.held ω (.inl (x.task, ns)) V 1).1 i) :
    x.signAt expandA ω V = ((signOn (lanePoly p.κ) x.task (expandA x.pk.1) τP τP').run V).map (evalAt (helperPt a))
      fun o b => (o b).map (evalAt (helperPt a)) := by
  rw [Proc.signAt, signPlan_eq_map hK hC expandA ω ha hn V h0 h1, Plan.run_map]
/-- **The signing plan in the clear is the plan on polynomials read at the lanes.** -/
theorem signOn_toLanes (hK : Check.Natural) (hC : Circuit.Natural) (hp : p.Ok) (t : TaskNo p) (A : Mat) (τP τP' : ℕ → Fq[X]) :
    (signOn (lanePoly p.κ) t A τP τP').map (toLanes p.κ) (fun o b => (o b).map (toLanes p.κ)) =
      signOn LinearMap.id t A (toLanes p.κ ∘ τP) (toLanes p.κ ∘ τP') := by
  rw [signOn_map hK hC, toLanes_comp_lanePoly (by have := hp.1.small; omega)]
/-- **A helper's batch 1 of key generation is batch 1 on polynomials read at its point.** -/
theorem keyBatch1_eq_map (hK : Check.Natural) (hN : Key.Natural) (ω : Table p L) (x : Proc p 1) (a : Fin p.M)
    (V : List (Input 1)) {τP τP' : ℕ → Fq[X]} (h0 : ∀ i, (τP i).eval (helperPt a) = (x.held ω (.inr ()) V 1).1 i)
    (h1 : ∀ i, (τP' i).eval (helperPt a) = (x.held ω (.inr ()) V 2).1 i) :
    keyBatch1 ω x a V = (batch (Key.geo p.M p.h) (lanePoly 1) Key.tapeLen Key.showLen τP τP'
      (Key.circuit (lanePoly 1) τP)).map (evalAt (helperPt a)) (Option.map (Key.Out1.map (evalAt (helperPt a)))) := by
  have e0 : evalAt (helperPt a) ∘ τP = (x.held ω (.inr ()) V 1).1 := funext h0
  have e1 : evalAt (helperPt a) ∘ τP' = (x.held ω (.inr ()) V 2).1 := funext h1
  rw [keyOn_map hK hN, evalAt_comp_lanePoly_helper, e0, e1]
  rfl
/-- **Batch 1 in the clear is batch 1 on polynomials read at the lane.** -/
theorem keyOn_toLanes (hK : Check.Natural) (hN : Key.Natural) (M h : ℕ) (τP τP' : ℕ → Fq[X]) :
    (batch (Key.geo M h) (lanePoly 1) Key.tapeLen Key.showLen τP τP' (Key.circuit (lanePoly 1) τP)).map (toLanes 1)
        (Option.map (Key.Out1.map (toLanes 1))) =
      batch (Key.geo M h) LinearMap.id Key.tapeLen Key.showLen (toLanes 1 ∘ τP) (toLanes 1 ∘ τP')
        (Key.circuit LinearMap.id (toLanes 1 ∘ τP)) := by
  rw [keyOn_map hK hN, toLanes_comp_lanePoly (by unfold q; omega)]
end GyreHelped.Engine
