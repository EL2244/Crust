import LowerBounds.Rounds.Proof.OneOracleCoupleC
/-! # A target's stream runs out rarely

On a fit table, the value at each point runs out of its stream with chance at most $2^{-220}$. The family's set-up and
the forger's pick form one tree that queries each target, so by `fresh_union` some target runs out with chance at most
the tree's calls over $2^{220}$. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) {X₀ : Xof} (b : Bound) (c₀ : Chal) {T : Move (Pk × (Fin n → St)) Cl} {D : ℕ}

/-- The pick of the family's forger makes at most `m q + m'` calls. -/
theorem pick_calls (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb) {f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (r : Fam ℓ nb)
    (F : Finset (Fin n)) (hF : F ∈ S.sets f) {m m' : ℕ} (ν : Fin m ⊕ Fin m' → Str 64) (π : Fin m' → Cl)
    (s : (Pk × (Fin n → St)) × List (Str 64)) (H : Str 64 × W1 → Str 48) :
    (((Whole.birthday (S.famΛ b c₀ hℓ hnb hB r F hF) T ν π).pick ((famA b c₀ hB r F).view s)).tr H).length ≤
      m * q + m' := by
  simp only [Whole.birthday, Tree.tr_bind, Tree.tr_map, Tree.tr_all, List.length_append, List.length_flatten,
    List.map_ofFn, List.sum_ofFn, comp_apply, Tree.tr, List.length_cons, List.length_nil]
  refine add_le_add ?_ (by simp)
  calc _ ≤ ∑ _i : Fin m, q := sum_le_sum fun i _ => (S.famΛ b c₀ hℓ hnb hB r F hF).calls s _ _
    _ = m * q := by simp

/-- Each target is queried by the pick. -/
theorem target_mem (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb) {f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (r : Fam ℓ nb)
    (F : Finset (Fin n)) (hF : F ∈ S.sets f) {m m' : ℕ} (ν : Fin m ⊕ Fin m' → Str 64) (π : Fin m' → Cl)
    (v : Pk × (Fin n → St)) (H : Str 64 × W1 → Str 48) (u : Fin m') :
    ((ν (.inr u), T.target v (π u)), ()) ∈
      ((Whole.birthday (S.famΛ b c₀ hℓ hnb hB r F hF) T ν π).pick v).tr H := by
  simp only [Whole.birthday, Tree.tr_bind, Tree.tr_map, Tree.tr_all, List.mem_append, List.mem_flatten,
    List.mem_ofFn]
  right
  exact ⟨_, ⟨u, rfl⟩, by simp [Tree.tr]⟩

/-- **A target's stream.** -/
theorem stream_le (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb) {f Q q K : ℕ} (hB : S.Listed X₀ T D f Q q K) (r : Fam ℓ nb)
    (F : Finset (Fin n)) (hF : F ∈ S.sets f) {m m' : ℕ} (ν : Fin m ⊕ Fin m' → Str 64) (π : Fin m' → Cl) (ω : Ω)
    (hfit : FitTable X₀ b c₀ (streamsOf r.1)) :
    avg (fun H : Str 64 → W1 → Str 48 => ind (∃ u, sampleInBall ml65 (withStream X₀ (streamsOf r.1)) b
      (H (ν (.inr u)) (T.target (S.view F (S.famSetup r ω H).1) (π u))).1 = none)) ≤ (Q + m * q + m') / 2 ^ 220 := by
  let P := ((famA b c₀ hB r F).setup ω).bind fun s => (Whole.birthday (S.famΛ b c₀ hℓ hnb hB r F hF) T ν π).pick ((famA b c₀ hB r F).view s)
  have hq : ∀ H, (P.tr H).length ≤ Q + m * q + m' := fun H => by
    simp only [P, Tree.tr_bind, List.length_append]
    have := S.pick_calls b c₀ hℓ hnb hB r F hF ν π (((famA b c₀ hB r F).setup ω).run H) H
    have := (famA b c₀ hB r F).setup_calls ω H
    omega
  let E : Str 64 × W1 → Str 48 → Prop := fun _ y => sampleInBall ml65 (withStream X₀ (streamsOf r.1)) b y.1 = none
  have fu := fresh_union P (Q + m * q + m') hq E (1 / 2 ^ 220) (by positivity) fun _ => hfit.2
  have key : ∀ H : Str 64 × W1 → Str 48, (∃ u, sampleInBall ml65 (withStream X₀ (streamsOf r.1)) b
      (curry H (ν (.inr u)) (T.target (S.view F (S.famSetup r ω (curry H)).1) (π u))).1 = none) →
      ∃ e ∈ P.tr H, E e.1 (H e.1) := by
    rintro H ⟨u, hu⟩
    have hs : ((famA b c₀ hB r F).setup ω).run H = S.famSetup r ω (curry H) := by
      have := run_expose r.1 (curry H) (S.setup ω)
      rwa [uncurry_curry] at this
    refine ⟨((ν (.inr u), T.target (S.view F (S.famSetup r ω (curry H)).1) (π u)), ()), ?_, hu⟩
    simp only [P, Tree.tr_bind, List.mem_append]
    right
    rw [hs]
    exact S.target_mem b c₀ hℓ hnb hB r F hF ν π _ H u
  have e := avg_equiv (Equiv.curry (Str 64) W1 (Str 48)) fun H : Str 64 → W1 → Str 48 =>
    ind (∃ u, sampleInBall ml65 (withStream X₀ (streamsOf r.1)) b
      (H (ν (.inr u)) (T.target (S.view F (S.famSetup r ω H).1) (π u))).1 = none)
  rw [← e]
  refine le_trans (avg_mono fun H => ind_mono (key H)) ?_
  rw [← pr_eq]
  refine fu.trans (le_of_eq ?_)
  push_cast; ring


end Signer

/-- Six averages, with the second and third moved to the end. -/
theorem avg6_inner {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (g : α → β → γ → δ → ε → ζ → ℝ) :
    (avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => avg fun z => g a b c d e z) =
      avg fun a => avg fun d => avg fun e => avg fun z => avg fun c => avg fun b => g a b c d e z := by
  have l : (avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => avg fun z => g a b c d e z) =
      avg fun x : α × β × γ × δ × ε × ζ => g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
    simp only [avg_prod]
  have r : (avg fun a => avg fun d => avg fun e => avg fun z => avg fun c => avg fun b => g a b c d e z) =
      avg fun x : α × δ × ε × ζ × γ × β => g x.1 x.2.2.2.2.2 x.2.2.2.2.1 x.2.1 x.2.2.1 x.2.2.2.1 := by
    simp only [avg_prod]
  let e : α × δ × ε × ζ × γ × β ≃ α × β × γ × δ × ε × ζ :=
    ⟨fun x => (x.1, x.2.2.2.2.2, x.2.2.2.2.1, x.2.1, x.2.2.1, x.2.2.2.1),
      fun y => (y.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2, y.2.2.1, y.2.1), fun _ => rfl, fun _ => rfl⟩
  rw [l, r, ← avg_equiv e]
  rfl

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl) (D : ℕ)

set_option maxRecDepth 4000 in
/-- **(C) The bad events of the coupling.** -/
theorem birthday_bad_le [Fintype Ω] [Nonempty Ω] [Fintype Cl] [Nonempty Cl] (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb) {f Q q K : ℕ}
    (hB : S.Listed X₀ T D f Q q K) (F : Finset (Fin n)) (hF : F ∈ S.sets f) (m m' : ℕ) :
    avg (fun r : Fam ℓ nb => pr fun x : (Fin m ⊕ Fin m' → Str 64) × (Fin m' → Cl) × Ω × (Str 64 → W1 → Str 48) =>
      FitTable X₀ b c₀ (streamsOf r.1) ∧ ¬(Injective (r.2 ∘ x.1) ∧ S.setupClear r x.2.2.1 x.2.2.2 (r.2 ∘ x.1) ∧
        S.runsClear T D F r x.2.2.1 x.2.2.2 x.1 ∧ S.targetsClear X₀ b T F r x.2.2.1 x.2.2.2 x.1 x.2.1)) ≤
      (2 * (m + m') ^ 2 + (m + m') * Q + m * (m + m') * (q + Q) + m' * Q) / 2 ^ 512 + (Q + m * q + m') / 2 ^ 220 := by
  set c1 : ℝ := (2 * (m + m') ^ 2 + (m + m') * Q + m * (m + m') * (q + Q) + m' * Q) / 2 ^ 512
  set c2 : ℝ := (Q + m * q + m') / 2 ^ 220
  let SB : Fam ℓ nb → (Fin m ⊕ Fin m' → Str 64) → (Fin m' → Cl) → Ω → (Str 64 → W1 → Str 48) → Prop :=
    fun r ν π ω H => ∃ u, sampleInBall ml65 (withStream X₀ (streamsOf r.1)) b
      (H (ν (.inr u)) (T.target (S.view F (S.famSetup r ω H).1) (π u))).1 = none
  have point : ∀ (r : Fam ℓ nb) (x : (Fin m ⊕ Fin m' → Str 64) × (Fin m' → Cl) × Ω × (Str 64 → W1 → Str 48)),
      ind (FitTable X₀ b c₀ (streamsOf r.1) ∧ ¬(Injective (r.2 ∘ x.1) ∧ S.setupClear r x.2.2.1 x.2.2.2 (r.2 ∘ x.1) ∧
        S.runsClear T D F r x.2.2.1 x.2.2.2 x.1 ∧ S.targetsClear X₀ b T F r x.2.2.1 x.2.2.2 x.1 x.2.1)) ≤
      ind (S.BadFam T D F r x.2.2.1 x.2.2.2 x.1) +
        ind (FitTable X₀ b c₀ (streamsOf r.1) ∧ SB r x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    intro r x
    refine ind_le_add fun h hs => ?_
    unfold BadFam
    rintro ⟨h1, h2, h3, h4⟩
    exact h.2 ⟨h1, h2, h3, fun u => ⟨h4 u, fun e => hs ⟨h.1, u, e⟩⟩⟩
  have t1 : avg (fun r : Fam ℓ nb => avg fun x : (Fin m ⊕ Fin m' → Str 64) × (Fin m' → Cl) × Ω × (Str 64 → W1 → Str 48) =>
      ind (S.BadFam T D F r x.2.2.1 x.2.2.2 x.1)) ≤ c1 := by
    simp only [avg_prod]
    rw [avg6_inner]
    refine avg_le fun Bk => avg_le fun π => avg_le fun ω => avg_le fun H => ?_
    exact S.badFam_le hB F hF Bk ω H m m'
  have t2 : avg (fun r : Fam ℓ nb => avg fun x : (Fin m ⊕ Fin m' → Str 64) × (Fin m' → Cl) × Ω × (Str 64 → W1 → Str 48) =>
      ind (FitTable X₀ b c₀ (streamsOf r.1) ∧ SB r x.1 x.2.1 x.2.2.1 x.2.2.2)) ≤ c2 := by
    refine avg_le fun r => ?_
    simp only [avg_prod]
    refine avg_le fun ν => avg_le fun π => avg_le fun ω => ?_
    by_cases hfit : FitTable X₀ b c₀ (streamsOf r.1)
    · simp only [hfit, true_and]
      exact S.stream_le b c₀ hℓ hnb hB r F hF ν π ω hfit
    · simp only [hfit, false_and, ind_neg not_false, avg_const]
      positivity
  calc _ = avg (fun r : Fam ℓ nb => avg fun x : (Fin m ⊕ Fin m' → Str 64) × (Fin m' → Cl) × Ω × (Str 64 → W1 → Str 48) =>
        ind (FitTable X₀ b c₀ (streamsOf r.1) ∧ ¬(Injective (r.2 ∘ x.1) ∧ S.setupClear r x.2.2.1 x.2.2.2 (r.2 ∘ x.1) ∧
          S.runsClear T D F r x.2.2.1 x.2.2.2 x.1 ∧ S.targetsClear X₀ b T F r x.2.2.1 x.2.2.2 x.1 x.2.1))) := by
        simp only [pr_eq]
    _ ≤ avg (fun r : Fam ℓ nb => avg fun x : (Fin m ⊕ Fin m' → Str 64) × (Fin m' → Cl) × Ω × (Str 64 → W1 → Str 48) =>
        ind (S.BadFam T D F r x.2.2.1 x.2.2.2 x.1) + ind (FitTable X₀ b c₀ (streamsOf r.1) ∧ SB r x.1 x.2.1 x.2.2.1 x.2.2.2)) :=
        avg_mono fun r => avg_mono fun x => point r x
    _ = _ := by simp only [avg_add]
    _ ≤ c1 + c2 := add_le_add t1 t2

end Signer
end LowerBounds.Rounds
