import LowerBounds.Rounds.Proof.OneOracleCoupleA
import LowerBounds.Rounds.Proof.OneOracleSigns
/-! # The real forger's chance, as an average over the family

The table of a real run is a table with the drawn digests planted and the hash values at points merged in, and the drawn
messages are the values of a uniform function at the drawn digests. Averaged over the family, the chance that the messages
are distinct, the set-up reads none of their digest inputs, and the real forger wins on the planted table is at most the
real forger's chance to win. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges

/-- Six averages, with the last moved to the front. -/
theorem avg6_last {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (g : α → β → γ → δ → ε → ζ → ℝ) :
    (avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => avg fun z => g a b c d e z) =
      avg fun z => avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => g a b c d e z := by
  have l : (avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => avg fun z => g a b c d e z) =
      avg fun x : α × β × γ × δ × ε × ζ => g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
    simp only [avg_prod]
  have r : (avg fun z => avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => g a b c d e z) =
      avg fun x : ζ × α × β × γ × δ × ε => g x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 x.1 := by
    simp only [avg_prod]
  let e : ζ × α × β × γ × δ × ε ≃ α × β × γ × δ × ε × ζ :=
    ⟨fun x => (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.1),
      fun y => (y.2.2.2.2.2, y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1), fun _ => rfl, fun _ => rfl⟩
  rw [l, r, ← avg_equiv e]
  rfl

/-- Six averages: `(ν, Fm, π, ω, Bk, H)` in the order `((Bk, Fm), (ν, π, ω, H))`. -/
theorem avg6_fam {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (g : α → β → γ → δ → ε → ζ → ℝ) :
    (avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => avg fun z => g a b c d e z) =
      avg fun r : ε × β => avg fun x : α × γ × δ × ζ => g x.1 r.2 x.2.1 x.2.2.1 r.1 x.2.2.2 := by
  have l : (avg fun a => avg fun b => avg fun c => avg fun d => avg fun e => avg fun z => g a b c d e z) =
      avg fun x : α × β × γ × δ × ε × ζ => g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
    simp only [avg_prod]
  have r : (avg fun r : ε × β => avg fun x : α × γ × δ × ζ => g x.1 r.2 x.2.1 x.2.2.1 r.1 x.2.2.2) =
      avg fun y : (ε × β) × α × γ × δ × ζ => g y.2.1 y.1.2 y.2.2.1 y.2.2.2.1 y.1.1 y.2.2.2.2 := by
    simp only [avg_prod]
  let e : (ε × β) × α × γ × δ × ζ ≃ α × β × γ × δ × ε × ζ :=
    ⟨fun y => (y.2.1, y.1.2, y.2.2.1, y.2.2.2.1, y.1.1, y.2.2.2.2),
      fun x => ((x.2.2.2.2.1, x.2.1), x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩
  rw [l, r, ← avg_equiv e]
  rfl

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl) (D : ℕ)

/-- The event of the family that stands for a real win: distinct messages, a set-up that reads none of their digest
inputs, and a real win on the planted table. -/
def famRealE (F : Finset (Fin n)) {m m' : ℕ} (r : Fam ℓ nb) (ν : Fin m ⊕ Fin m' → Str 64) (π : Fin m' → Cl) (ω : Ω)
    (H : Str 64 → W1 → Str 48) : Prop :=
  Injective (r.2 ∘ ν) ∧ S.setupClear r ω H (r.2 ∘ ν) ∧
    S.realWin X₀ b c₀ T D F (r.2 ∘ ν) π ω (merge (plant r.1 (S.famSetup r ω H).1.1 (r.2 ∘ ν) ν) H)

set_option maxRecDepth 4000 in
/-- **(B)** -/
theorem fam_le_success [Fintype Ω] [Nonempty Ω] [Fintype Cl] [Nonempty Cl] (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb)
    (F : Finset (Fin n)) (m m' : ℕ) :
    avg (fun r : Fam ℓ nb => pr fun x : (Fin m ⊕ Fin m' → Str 64) × (Fin m' → Cl) × Ω × (Str 64 → W1 → Str 48) =>
      S.famRealE X₀ b c₀ T D F r x.1 x.2.1 x.2.2.1 x.2.2.2) ≤ S.success X₀ b c₀ T D F m m' := by
  let RW : (Fin m ⊕ Fin m' → Str 64) → (Fin m' → Cl) → Ω → (Input ℓ → Answer nb) → Prop :=
    fun Ms π ω O => S.realWin X₀ b c₀ T D F Ms π ω O
  let pkOf : Ω → (Input ℓ → Answer nb) → Pk := fun ω O => ((S.setup ω).run O).1.1
  let reads : Ω → (Input ℓ → Answer nb) → List (Input ℓ) := fun ω O => ((S.setup ω).tr O).map Prod.fst
  let good : Ω → (Fin m ⊕ Fin m' → Str 64) → (Input ℓ → Answer nb) → Prop := fun ω Ms O =>
    ∀ x ∈ reads ω O, ∀ i, x.1 ≠ dInB (trOf O (pkOf ω O)) (Ms i)
  let G : (Fin m ⊕ Fin m' → Str 64) → (Fin m' → Cl) → Ω → (Input ℓ → Answer nb) → (Str 64 → W1 → Str 48) →
      (Fin m ⊕ Fin m' → Str 64) → ℝ := fun Ms π ω Bk H ν =>
    ind (Injective Ms ∧ good ω Ms (merge Bk H) ∧ RW Ms π ω (merge (plant Bk (pkOf ω (merge Bk H)) Ms ν) H))
  have hread : ∀ ω O O', (∀ x ∈ reads ω O, O x = O' x) → pkOf ω O = pkOf ω O' ∧ reads ω O = reads ω O' := by
    intro ω O O' h
    have := Tree.run_congr O O' (S.setup ω) fun e he => h e.1 (List.mem_map.2 ⟨e, he, rfl⟩)
    exact ⟨by simp only [pkOf, this.1], by simp only [reads, this.2]⟩
  -- (1) the real chance, and its lower bound for each draw of messages, classes and coins
  have step : ∀ Ms π ω, (avg fun Bk => avg fun H => avg fun ν => G Ms π ω Bk H ν) ≤
      avg fun O : Input ℓ → Answer nb => ind (RW Ms π ω O) := by
    intro Ms π ω
    by_cases hM : Injective Ms
    · have hp0 := avg_plant hℓ hnb (pkOf ω) (reads ω) (hread ω) Ms hM (RW Ms π ω)
      have hp : avg (fun O => ind (good ω Ms O ∧ RW Ms π ω O)) = avg fun O => avg fun ν : Fin m ⊕ Fin m' → Str 64 =>
          ind (good ω Ms O ∧ RW Ms π ω (plant O (pkOf ω O) Ms ν)) :=
        hp0.trans (congrArg avg (funext fun O => avg_inst _ _ _))
      have hm := avg_merge (show 832 ≤ ℓ by omega) (show 48 ≤ nb by omega)
        (fun O : Input ℓ → Answer nb => avg fun ν : Fin m ⊕ Fin m' → Str 64 =>
          ind (good ω Ms O ∧ RW Ms π ω (plant O (pkOf ω O) Ms ν)))
      calc (avg fun Bk => avg fun H => avg fun ν => G Ms π ω Bk H ν)
          = avg fun O : Input ℓ → Answer nb => avg fun ν : Fin m ⊕ Fin m' → Str 64 =>
              ind (good ω Ms O ∧ RW Ms π ω (plant O (pkOf ω O) Ms ν)) := by
            rw [hm]
            refine congrArg avg (funext fun Bk => congrArg avg (funext fun H => congrArg avg (funext fun ν => ?_)))
            simp only [G, plant_merge]
            exact ind_congr ⟨fun h => h.2, fun h => ⟨hM, h⟩⟩
        _ = avg fun O => ind (good ω Ms O ∧ RW Ms π ω O) := hp.symm
        _ ≤ _ := avg_mono fun O => ind_mono fun h => h.2
    · have : ∀ Bk H ν, G Ms π ω Bk H ν = 0 := fun Bk H ν => ind_neg fun h => hM h.1
      simp only [this, avg_const]
      exact avg_nonneg fun _ => ind_nonneg
  -- (2) the messages are a uniform function at the digests
  have named : ∀ ν : Fin m ⊕ Fin m' → Str 64,
      (avg fun Fm : Str 64 → Str 64 => avg fun π => avg fun ω => avg fun Bk => avg fun H => G (Fm ∘ ν) π ω Bk H ν) ≤
        avg fun Ms => avg fun π => avg fun ω => avg fun Bk => avg fun H => G Ms π ω Bk H ν := by
    intro ν
    by_cases hν : Injective ν
    · exact le_of_eq (avg_named ν hν fun Ms => avg fun π => avg fun ω => avg fun Bk => avg fun H => G Ms π ω Bk H ν)
    · have : ∀ (Fm : Str 64 → Str 64) π ω Bk H, G (Fm ∘ ν) π ω Bk H ν = 0 := fun Fm π ω Bk H =>
        ind_neg fun h => hν (Injective.of_comp h.1)
      simp only [this, avg_const]
      exact avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => ind_nonneg
  -- (3) the chain
  have real : S.success X₀ b c₀ T D F m m' =
      avg fun Ms => avg fun π => avg fun ω => avg fun O : Input ℓ → Answer nb => ind (RW Ms π ω O) := by
    rw [success_eq, pr_eq]; simp only [avg_prod]; rfl
  rw [real]
  calc _ = avg fun ν => avg fun Fm : Str 64 → Str 64 => avg fun π => avg fun ω => avg fun Bk => avg fun H =>
          G (Fm ∘ ν) π ω Bk H ν := by
        rw [avg6_fam (fun ν (Fm : Str 64 → Str 64) π ω Bk H => G (Fm ∘ ν) π ω Bk H ν)]
        refine congrArg avg (funext fun r => ?_)
        rw [pr_eq]
        refine congrArg avg (funext fun x => ?_)
        simp only [G, famRealE, good, reads, pkOf, RW, trOf_merge]
        rfl
    _ ≤ avg fun ν => avg fun Ms => avg fun π => avg fun ω => avg fun Bk => avg fun H => G Ms π ω Bk H ν :=
        avg_mono named
    _ = avg fun Ms => avg fun π => avg fun ω => avg fun Bk => avg fun H => avg fun ν => G Ms π ω Bk H ν :=
        (avg6_last G).symm
    _ ≤ _ := avg_mono fun Ms => avg_mono fun π => avg_mono fun ω => step Ms π ω

end Signer
end LowerBounds.Rounds
