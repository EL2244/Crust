import GyreHelped.Proof.AheadShift
/-! # The premises of Ahead are met

`Ahead.Claim` holds for all good roots, every cube root of one other than one, all good rules that keep candidates and succeed
when every candidate passes, and all forms that never vanish. Each exists: roots chosen where they exist, the cube root
`949247`, the rule that keeps the first candidates that pass, and constant forms. At these a lane is not void with a
positive chance. -/
noncomputable section
namespace GyreHelped.Witness
open Classical Finset Function Common GyreHelped.Ahead

/-- A coordinator that names a root of each opened square and cube that has one. -/
def someRoots : Roots where
  sq pw p := if h : ∃ y : Fq, y ^ 2 = pw.1 p then h.choose else 0
  cube pw p := if h : ∃ y : Fq, y ^ 3 = pw.2 p then h.choose else 0

/-- These roots are good. -/
theorem someRoots_good : someRoots.Good := by
  refine ⟨fun pw p _ hs => ?_, fun pw p _ h => ?_⟩
  · have h : ∃ y : Fq, y ^ 2 = pw.1 p := by
      obtain ⟨y, hy⟩ := hs
      exact ⟨y, by rw [hy, sq]⟩
    simp only [someRoots, dif_pos h]
    exact h.choose_spec
  · simp only [someRoots, dif_pos h]
    exact h.choose_spec

/-- `949247 = 2^((q-1)/3)` is a cube root of one modulo `q`, other than one. -/
theorem cubeRoot : (949247 : Fq) ^ 3 = 1 ∧ (949247 : Fq) ≠ 1 := by decide +kernel

/-- The rule that keeps the first `n` candidates that pass, and gives up when fewer pass. -/
def firstPassing (c n : ℕ) : Pick c n := fun pass =>
  if h : n ≤ #{i : Fin c | pass i = true} then
    some fun k => ({i : Fin c | pass i = true} : Finset (Fin c)).orderEmbOfFin rfl (k.castLE h)
  else none

/-- It keeps distinct candidates that passed. -/
theorem firstPassing_good (c n : ℕ) : (firstPassing c n).Good := by
  intro pass f hf
  unfold firstPassing at hf
  split at hf
  · rename_i h
    cases hf
    refine ⟨(orderEmbOfFin _ rfl).injective.comp (Fin.castLE_injective h), fun i => ?_⟩
    exact (mem_filter.1 (orderEmbOfFin_mem ({i : Fin c | pass i = true} : Finset (Fin c)) rfl _)).2
  · cases hf

/-- It succeeds when every candidate passes and there are enough of them. -/
theorem firstPassing_all {c n : ℕ} (h : n ≤ c) : (firstPassing c n fun _ => true).isSome := by
  unfold firstPassing
  rw [dif_pos (by simpa using h)]
  rfl

/-- **The premises of Ahead are met.** -/
theorem ahead_premises : ∃ (ρ : Roots) (ω : Fq) (pickX : Pick 1292 (5 * 256)) (pickR : Pick 1550 (6 * 256))
    (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq),
    ρ.Good ∧ ω ^ 3 = 1 ∧ ω ≠ 1 ∧ pickX.Good ∧ pickR.Good ∧ (pickX fun _ => true).isSome ∧ (pickR fun _ => true).isSome ∧
      ∀ b b' x j, forms b b' x j ≠ 0 :=
  ⟨someRoots, 949247, firstPassing _ _, firstPassing _ _, fun _ _ _ _ => 1, someRoots_good, cubeRoot.1, cubeRoot.2,
    firstPassing_good _ _, firstPassing_good _ _, firstPassing_all (by norm_num), firstPassing_all (by norm_num),
    fun _ _ _ _ => (by decide +kernel : (1 : Fq) ≠ 0)⟩

/-- With good roots and rules that succeed when every candidate passes, a lane is not void with a positive chance. -/
theorem not_void_of (ρ : Roots) (ω : Fq) (A : Mat) (pickX : Pick 1292 (5 * 256)) (pickR : Pick 1550 (6 * 256))
    (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq) (hρ : ρ.Good) (hX : (pickX fun _ => true).isSome)
    (hR : (pickR fun _ => true).isSome) : ∃ o ∈ (lane ρ ω A pickX pickR forms).support, o.2.2 = true := by
  have mem {X Y : Type} [Fintype X] [Nonempty X] (F : X → Y) (E : Y → Prop) (h : ∃ x, E (F x)) :
      ∃ y ∈ ((unif X).map F).support, E y :=
    h.elim fun x hx => ⟨F x, (PMF.mem_support_map_iff _ _ _).2 ⟨x, PMF.mem_support_uniformOfFintype _, rfl⟩, hx⟩
  rw [lane_eq]
  exact mem (body ρ ω A pickX pickR forms) (fun o => o.2.2 = true) (body_nonvoid ρ ω A pickX pickR forms hρ hX hR)

/-- At these premises a lane is not void with a positive chance, so the condition in Ahead is no null event. -/
theorem lane_not_void (A : Mat) (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq) :
    ∃ o ∈ (lane someRoots 949247 A (firstPassing _ _) (firstPassing _ _) forms).support, o.2.2 = true :=
  not_void_of someRoots 949247 A _ _ forms someRoots_good (firstPassing_all (by norm_num)) (firstPassing_all (by norm_num))

/-- **Ahead at these premises**, for every matrix and all forms that never vanish. -/
theorem ahead_at (A : Mat) (forms : (Fin 23 → Bool) → (Fin 4 → Bool) → Fq → Fin 3 → Fq)
    (hforms : ∀ b b' x j, forms b b' x j ≠ 0) :
    let l := given (lane someRoots 949247 A (firstPassing _ _) (firstPassing _ _) forms) (·.2.2 = true)
    l.map (fun o => (o.1, o.2.1)) = (l.map (·.1)).bind fun o => (do
      let xi ← unif (Vec 5 Fq); let e ← maskKey; let u ← unif (Vec 6 (ZMod 16)); pure (o, (xi, e, u))) :=
  claim_holds someRoots 949247 A _ _ forms someRoots_good cubeRoot.1 cubeRoot.2 (firstPassing_good _ _)
    (firstPassing_good _ _) (firstPassing_all (by norm_num)) (firstPassing_all (by norm_num)) hforms
end GyreHelped.Witness
