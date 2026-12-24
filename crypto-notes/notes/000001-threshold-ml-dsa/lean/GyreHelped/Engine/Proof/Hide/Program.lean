import GyreHelped.Engine.Statement.Hides
import GyreHelped.Engine.Proof.Deal.Points
import GyreHelped.Engine.Proof.PlanMap
import GyreHelped.Engine.Proof.LowDegree
/-! # A natural program on polynomials, at a helper's point and in the clear

A circuit can be fed the openings of its rounds one by one (`feed`), and a map of held values commutes with that. A natural
program at a helper's point, or on the lanes, is the program on polynomials read at that point or at the lanes; on any two
tapes it has one shape; and on polynomials of low degree every value that its shows hold has low degree, since the map to the
high coefficients sends it to the program on zero values. -/
noncomputable section
namespace GyreHelped.Engine.Hide
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {κ : ℕ} {S S' α β : Type}

/-- A circuit fed the openings `os`, round by round: the circuit that remains, and the shows of the rounds fed, each with its
opening. -/
def feed : Circ κ S α → List (List (Fin κ → Fq)) → Circ κ S α × List (Show S × (Fin κ → Fq))
  | c, [] => (c, [])
  | .ret a, _ :: _ => (.ret a, [])
  | .ask v k, o :: os => ((feed (k o) os).1, v.zip o ++ (feed (k o) os).2)

/-- Each opening fed has the length of its round, and the circuit asks at every round fed. -/
def Fed : Circ κ S α → List (List (Fin κ → Fq)) → Prop
  | _, [] => True
  | .ret _, _ :: _ => False
  | .ask v k, o :: os => o.length = v.length ∧ Fed (k o) os

/-- Two circuits have one shape: they ask rounds of as many shows, with as many pairs each, and end at the same rounds. -/
def SameShape (c : Circ κ S α) (c₁ : Circ κ S' β) : Prop :=
  c.map (fun _ => PUnit.unit) (fun _ => PUnit.unit) = c₁.map (fun _ => PUnit.unit) (fun _ => PUnit.unit)

theorem feed_map (f : S → S') (g : α → β) (c : Circ κ S α) (os : List (List (Fin κ → Fq))) :
    feed (c.map f g) os = ((feed c os).1.map f g, (feed c os).2.map (Prod.map (Show.map f) id)) := by
  induction os generalizing c with
  | nil => cases c <;> rfl
  | cons o os ih =>
    cases c with
    | ret a => rfl
    | ask v k => simp only [Circ.map, feed, ih, List.map_append, List.zip_map_left]

theorem fed_map (f : S → S') (g : α → β) (c : Circ κ S α) (os : List (List (Fin κ → Fq))) : Fed (c.map f g) os ↔ Fed c os := by
  induction os generalizing c with
  | nil => cases c <;> exact Iff.rfl
  | cons o os ih =>
    cases c with
    | ret a => exact Iff.rfl
    | ask v k => simp only [Circ.map, Fed, ih, List.length_map]

theorem fed_of_shape {c : Circ κ S α} {c₁ : Circ κ S' β} (h : SameShape c c₁) (os : List (List (Fin κ → Fq))) :
    Fed c os ↔ Fed c₁ os := by
  rw [← fed_map (fun _ => PUnit.unit) (fun _ => PUnit.unit) c, ← fed_map (fun _ => PUnit.unit) (fun _ => PUnit.unit) c₁]
  unfold SameShape at h
  rw [h]

/-- Circuits of one shape, fed the same openings, log shows with as many pairs, with the same openings, and remain of one
shape. -/
theorem feed_shape {c : Circ κ S α} {c₁ : Circ κ S' β} (h : SameShape c c₁) (os : List (List (Fin κ → Fq))) :
    (feed c os).2.map (fun x => (x.1.pairs.length, x.2)) = (feed c₁ os).2.map (fun x => (x.1.pairs.length, x.2)) ∧
      SameShape (feed c os).1 (feed c₁ os).1 := by
  have e := congrArg (feed · os) h
  simp only [feed_map, Prod.mk.injEq] at e
  refine ⟨?_, e.1⟩
  have e2 := congrArg (List.map fun x : Show PUnit × (Fin κ → Fq) => (x.1.pairs.length, x.2)) e.2
  simpa [List.map_map, Function.comp_def, Show.map] using e2

theorem circ_map_map {S'' γ : Type} (f : S → S') (g : α → β) (f' : S' → S'') (g' : β → γ) (c : Circ κ S α) :
    (c.map f g).map f' g' = c.map (f' ∘ f) (g' ∘ g) := by
  induction c with
  | ret a => rfl
  | ask v k ih =>
    simp only [Circ.map, ih, List.map_map]
    congr 1
    refine List.map_congr_left fun y _ => ?_
    simp [Show.map, List.map_map, Function.comp_def, Prod.map]

/-- A show whose held values the map to the coefficients from `d + 1` on sends to zero has held values of degree at most `d`. -/
theorem show_low {d : ℕ} {y₀ : Show PUnit} {y : Show Fq[X]}
    (h : y₀.map (0 : PUnit →ₗ[Fq] (ℕ → Fq)) = y.map (highCoeffs (d + 1))) :
    y.lin.natDegree ≤ d ∧ ∀ p ∈ y.pairs, p.1.natDegree ≤ d ∧ p.2.natDegree ≤ d := by
  simp only [Show.map, Show.mk.injEq] at h
  have low : ∀ P : Fq[X], highCoeffs (d + 1) P = 0 → P.natDegree ≤ d := fun P hP =>
    Nat.lt_succ_iff.1 (natDegree_lt_of_highCoeffs (Nat.succ_pos d) hP)
  refine ⟨low _ (by rw [← h.2]; rfl), fun p hp => ?_⟩
  have hm : Prod.map (highCoeffs (d + 1)) (highCoeffs (d + 1)) p ∈ y₀.pairs.map
      (Prod.map (0 : PUnit →ₗ[Fq] (ℕ → Fq)) (0 : PUnit →ₗ[Fq] (ℕ → Fq))) := by
    rw [h.1]; exact List.mem_map_of_mem hp
  obtain ⟨p₀, -, e⟩ := List.mem_map.1 hm
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  exact ⟨low _ e1.symm, low _ e2.symm⟩

variable (P : Program κ)

/-- At a helper's point `x`, the program on a tape whose values below `n` are those of polynomials `T` at `x` is the program
on `T` read at `x`. -/
theorem circ_at (hP : P.Natural) (T : ℕ → Fq[X]) (τ : ℕ → Fq) (x : Fq) (h : ∀ u < P.n, τ u = (T u).eval x) :
    P.circ (At κ x) τ = (P.circ (lanePoly κ) T).map (evalAt x) (P.mapOut (evalAt x)) := by
  rw [hP.1 (evalAt x) (lanePoly κ) T]
  exact hP.2 (At κ x) τ _ h

/-- In the clear, the program on the lanes of `T` is the program on `T` read at the lanes. -/
theorem circ_clear (hP : P.Natural) (hκ : κ ≤ 1024) (T : ℕ → Fq[X]) :
    P.circ LinearMap.id (fun u => toLanes κ (T u)) = (P.circ (lanePoly κ) T).map (toLanes κ) (P.mapOut (toLanes κ)) := by
  rw [hP.1 (toLanes κ) (lanePoly κ) T, toLanes_comp_lanePoly (by rw [Deal.q_val]; omega)]
  rfl

/-- The program has one shape on any two tapes and public maps. -/
theorem circ_shape (hP : P.Natural) [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S']
    (pub : (Fin κ → Fq) →ₗ[Fq] S) (τ : ℕ → S) (pub' : (Fin κ → Fq) →ₗ[Fq] S') (τ' : ℕ → S') :
    SameShape (P.circ pub τ) (P.circ pub' τ') := by
  have key : ∀ {S₁ : Type} [AddCommGroup S₁] [Module Fq S₁] (pub₁ : (Fin κ → Fq) →ₗ[Fq] S₁) (τ₁ : ℕ → S₁),
      (P.circ pub₁ τ₁).map (fun _ => PUnit.unit) (fun _ => PUnit.unit) =
        (P.circ (0 : (Fin κ → Fq) →ₗ[Fq] PUnit) 0).map id (fun _ => PUnit.unit) := by
    intro S₁ _ _ pub₁ τ₁
    have h := hP.1 (0 : S₁ →ₗ[Fq] PUnit) pub₁ τ₁
    rw [show (0 : S₁ →ₗ[Fq] PUnit) ∘ₗ pub₁ = 0 from Subsingleton.elim _ _,
      show (0 : S₁ →ₗ[Fq] PUnit) ∘ τ₁ = 0 from Subsingleton.elim _ _] at h
    rw [← h, circ_map_map]
  exact (key pub τ).trans (key pub' τ').symm

/-- On tapes of degree at most `d` with `κ ≤ d + 1`, every show that the program logs along openings, and every show of the
round at which it then stands, has pairs and low part of degree at most `d`. -/
theorem circ_low (hP : P.Natural) (hκ : κ ≤ 1024) {d : ℕ} (hd : κ ≤ d + 1) (T : ℕ → Fq[X]) (hT : ∀ u, (T u).natDegree ≤ d)
    (os : List (List (Fin κ → Fq))) :
    (∀ x ∈ (feed (P.circ (lanePoly κ) T) os).2, x.1.lin.natDegree ≤ d ∧ ∀ p ∈ x.1.pairs, p.1.natDegree ≤ d ∧ p.2.natDegree ≤ d) ∧
    ∀ v k, (feed (P.circ (lanePoly κ) T) os).1 = .ask v k →
      ∀ y ∈ v, y.lin.natDegree ≤ d ∧ ∀ p ∈ y.pairs, p.1.natDegree ≤ d ∧ p.2.natDegree ≤ d := by
  have h1 := hP.1 (highCoeffs (d + 1)) (lanePoly κ) T
  have hpub : highCoeffs (d + 1) ∘ₗ lanePoly κ = 0 := LinearMap.ext fun v =>
    highCoeffs_eq_zero_of (P := lanePoly κ v) (by have := lanePoly_natDegree_le v; omega)
  have hT0 : highCoeffs (d + 1) ∘ T = 0 := funext fun u => highCoeffs_eq_zero_of (Nat.lt_succ_of_le (hT u))
  have h0 := hP.1 (0 : PUnit →ₗ[Fq] (ℕ → Fq)) (0 : (Fin κ → Fq) →ₗ[Fq] PUnit) 0
  rw [LinearMap.comp_zero, show (0 : PUnit →ₗ[Fq] (ℕ → Fq)) ∘ (0 : ℕ → PUnit) = 0 from rfl] at h0
  rw [hpub, hT0, ← h0] at h1
  have e := congrArg (feed · os) h1
  simp only [feed_map, Prod.mk.injEq] at e
  refine ⟨fun x hx => ?_, fun v k hv y hy => ?_⟩
  · have hm := List.mem_map_of_mem (f := Prod.map (Show.map (highCoeffs (d + 1))) id) hx
    rw [e.2] at hm
    obtain ⟨x₀, -, hx₀⟩ := List.mem_map.1 hm
    exact show_low (congrArg Prod.fst hx₀)
  · have e1 := e.1
    rw [hv] at e1
    generalize (feed (P.circ (0 : (Fin κ → Fq) →ₗ[Fq] PUnit) 0) os).1 = c₀ at e1
    cases c₀ with
    | ret a => simp [Circ.map] at e1
    | ask v₀ k₀ =>
      simp only [Circ.map, Circ.ask.injEq] at e1
      have hm := List.mem_map_of_mem (f := Show.map (highCoeffs (d + 1))) hy
      rw [e1.1] at hm
      obtain ⟨y₀, -, hy₀⟩ := List.mem_map.1 hm
      exact show_low hy₀

end GyreHelped.Engine.Hide
