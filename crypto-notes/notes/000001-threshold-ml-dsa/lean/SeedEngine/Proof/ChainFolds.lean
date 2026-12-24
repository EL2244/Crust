import SeedEngine.Proof.ChainTable

/-! # The check of one ring under hashed coins

The state of a transcript is the error of the claim after the levels so far. Weights, each level and Open free a false row with
chance at most `14 / k`. -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common Hashing
open scoped ENNReal

namespace Chain
section Values
variable {σ Λ : Type} [CommRing Λ] [Fintype σ] (ν : ℕ → Λ) (s₀ : σ)

/-- The error of the claim after the first `j` levels, or after all levels if there are fewer. -/
def errorAfter : (bs : List ℕ) → Triple σ Λ → (ℕ → (ℕ → Λ) × Λ) → ℕ → Λ
  | [], c, _, _ => c.error 1
  | b :: bs, c, _, 0 => c.error (b * bs.prod)
  | b :: bs, c, st, j + 1 => errorAfter bs (c.next ν b bs.prod s₀ (st 0).1 (st 0).2) (fun i => st (i + 1)) j

theorem errorAfter_zero (bs : List ℕ) (c : Triple σ Λ) (step) : errorAfter ν s₀ bs c step 0 = c.error bs.prod := by
  cases bs <;> simp [errorAfter]

theorem errorAfter_congr (bs : List ℕ) (c : Triple σ Λ) {step step' : ℕ → (ℕ → Λ) × Λ} {j : ℕ}
    (h : ∀ i < j, i < bs.length → step i = step' i) : errorAfter ν s₀ bs c step j = errorAfter ν s₀ bs c step' j := by
  induction bs generalizing c step step' j with
  | nil => rfl
  | cons b bs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [errorAfter, h 0 (by omega) (by simp)]
      exact ih _ fun i h1 h2 => h _ (by omega) (by simpa using h2)

theorem errorAfter_all (bs : List ℕ) (c : Triple σ Λ) (step) {j : ℕ} (h : bs.length ≤ j) :
    errorAfter ν s₀ bs c step j = (Triple.levels ν s₀ bs c step).error 1 := by
  induction bs generalizing c step j with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by simp at h; omega⟩
    exact ih _ _ (by simpa using h)

/-- If all tested wires are zero, the error of the last claim is zero. -/
theorem error_of_tested (c : Triple σ Λ) (x : σ → Λ) (h : ∀ i, ∑ s, c.tested x i s = 0) : c.error 1 = 0 := by
  have hx : ∀ s, c.X s 0 = x s := fun s => by simpa [Triple.tested, sub_eq_zero] using h (some s)
  simpa [Triple.tested, Triple.error, inner, hx] using h none

theorem error_next (b B : ℕ) (c : Triple σ Λ) (g : ℕ → Λ) (z : Λ) :
    (c.next ν b B s₀ g z).error B = ∑ s, (c.part ν b B z s - lag ν (2 * b - 1) 0 z * c.Z s) -
      (∑ m ∈ Ico 1 (2 * b - 1), lag ν (2 * b - 1) m z * g m - lag ν (2 * b - 1) 0 z * ∑ m ∈ Ico 1 b, g m) := by
  simp only [Triple.error, Triple.next, Triple.part, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  ring

/-- With the true replies at Open, an error of zero leaves all tested wires zero. -/
theorem tested_of_error (c : Triple σ Λ) (h : c.error 1 = 0) (i : Option σ) :
    ∑ s, c.tested (fun s => c.X s 0) i s = 0 := by
  cases i with
  | none => simpa [Triple.tested, Triple.error, inner] using h
  | some t => simp [Triple.tested]

/-- One more level keeps an error but for a chance of `14 / k`. -/
theorem errorAfter_step [IsLocalRing Λ] [Fintype Λ] (hL : LevelSound) (hν : Nodes ν) (bs : List ℕ) (hb : ∀ b ∈ bs, 1 ≤ b ∧ b ≤ 8)
    (c : Triple σ Λ) (step : ℕ → (ℕ → Λ) × Λ) (step' : Λ → ℕ → (ℕ → Λ) × Λ) (g : ℕ → Λ) (j : ℕ)
    (old : ∀ z, ∀ i < j, step' z i = step i) (new : ∀ z, step' z j = (g, z)) (h : errorAfter ν s₀ bs c step j ≠ 0) :
    mean (unif Λ) (fun z => ind (errorAfter ν s₀ bs c (step' z) (j + 1) = 0)) ≤ 14 / residues Λ := by
  induction bs generalizing c step step' j with
  | nil => exact mean_le _ fun z _ => (ind_neg h).le.trans zero_le
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [errorAfter, new, errorAfter_zero]
      exact hL σ Λ ν hν b bs.prod (hb b (by simp)).1 (hb b (by simp)).2 c s₀ g (.inl h)
    | succ j =>
      simp only [errorAfter, fun z => old z 0 (by omega)]
      exact ih (fun b h => hb b (by simp [h])) _ _ (fun z i => step' z (i + 1)) j (fun z i h => old z _ (by omega)) new h
end Values

variable {Name Dg Str σ Λ A B R : Type} [CommRing Λ] [Fintype σ] [Fintype R] (F : Folding Name Dg Str σ Λ A B R)

/-- The kept values and coins of the levels in the replies after the first. -/
def steps (x : Name) (g : Dg) (rest : List (Str × ((A → Λ) × (B → Λ)) × Λ)) : ℕ → (ℕ → Λ) × Λ :=
  fun l => (rest[l]?.map fun r => (fun m => F.mask x g l m + F.kept r.1 m, r.2.2)).getD 0

/-- A row is false, and the error after the levels so far is zero. -/
def Free (x : Name) (g : Dg) : List (Str × ((A → Λ) × (B → Λ)) × Λ) → Prop
  | [] => False
  | (e, α, _) :: rest => F.rows x g e ≠ 0 ∧ errorAfter F.node F.base F.blocks
      (F.start x g e fun p => α.1 (F.pair p).1 * α.2 (F.pair p).2) (steps F x g rest) rest.length = 0

/-- A row is false, and the weighted sum of the rows is zero. -/
def FreeAtOnce (x : Name) (g : Dg) : List (Str × ((A → Λ) × (B → Λ)) × Λ) → Prop
  | [] => False
  | (e, α, _) :: _ => F.rows x g e ≠ 0 ∧ ∑ p, α.1 (F.pair p).1 * α.2 (F.pair p).2 * F.rows x g e p = 0

omit [Fintype R] in
theorem free_of_fooled {x g t} (h : F.Fooled x g t) : Free F x g t := by
  obtain ⟨e, α, z, rest, last, rfl, len, row, h⟩ := h
  refine ⟨row, ?_⟩
  rw [errorAfter_congr _ _ _ _ (step' := steps F x g rest) fun i _ hi => by
    simp only [steps, List.append_eq]; rw [List.getElem?_append_left (len ▸ hi)], errorAfter_all _ _ _ _ _ (by simp [len])]
  exact error_of_tested _ _ h

variable [IsLocalRing Λ] [Fintype Λ] [Fintype A] [Fintype B]

omit [Fintype σ] in
theorem weights_le (hW : Weights) (x : Name) (g : Dg) (e : Str) : mean (unif (((A → Λ) × (B → Λ)) × Λ))
    (fun c => ind (F.rows x g e ≠ 0 ∧ ∑ p, c.1.1 (F.pair p).1 * c.1.2 (F.pair p).2 * F.rows x g e p = 0)) ≤ 2 / residues Λ := by
  by_cases h : F.rows x g e = 0
  · exact mean_le _ fun _ _ => (ind_neg fun k => k.1 h).le.trans zero_le
  · rw [mean_unif_prod]
    simp only [mean_const]
    exact (mean_ind_mono _ fun _ _ k => k.2).trans ((hW Λ A B R _ h).1 F.pair)

theorem rounds_free (hW : Weights) (hL : LevelSound) (ok : F.Ok) : Rounds (fun x g t => ¬ Free F x g t) (14 / residues Λ) := by
  intro x g t e h
  simp only [not_not]
  rcases t with _ | ⟨⟨e₀, α, z₀⟩, rest⟩
  · refine le_trans (mean_ind_mono _ ?_) ((weights_le F hW x g e).trans (by gcongr; norm_num))
    rintro ⟨α, z⟩ - ⟨row, h⟩
    exact ⟨row, by rwa [List.length_nil, errorAfter_zero, ok.2.2] at h⟩
  · by_cases row : F.rows x g e₀ = 0
    · exact mean_le _ fun _ _ => (ind_neg fun k => k.1 row).le.trans zero_le
    · rw [mean_unif_prod]
      refine mean_le _ fun β _ => le_trans (mean_ind_mono _ fun z _ k => ?_)
        (errorAfter_step F.node F.base hL ok.1 F.blocks ok.2.1 _ (steps F x g rest) (fun z => steps F x g (rest ++ [(e, β, z)]))
          (fun m => F.mask x g rest.length m + F.kept e m) rest.length (fun z i hi => ?_) (fun z => ?_) fun k => h ⟨row, k⟩)
      · simpa using k.2
      · simp only [steps]; rw [List.getElem?_append_left hi]
      · simp [steps]

omit [Fintype σ] in
theorem rounds_freeAtOnce (hW : Weights) : Rounds (fun x g t => ¬ FreeAtOnce F x g t) (2 / residues Λ) := by
  intro x g t e h
  simp only [not_not]
  rcases t with _ | ⟨⟨e₀, α, z₀⟩, rest⟩
  · exact weights_le F hW x g e
  · exact mean_le _ fun _ _ => (ind_neg h).le.trans zero_le
end Chain

theorem foldsHashed_of (hW : Weights) (hL : LevelSound) : FoldsHashed := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F ok P Q hQ =>
  (Chain.hashed_of_le (fun _ _ => id) (Chain.rounds_free F hW hL ok) (fun _ _ _ h k => h (Chain.free_of_fooled F k)) P Q hQ).trans
    (add_le_add (le_of_eq (by rw [mul_div_assoc', mul_comm])) (Chain.sq_le _ _))

theorem atOnceHashed_of (hW : Weights) : AtOnceHashed := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F P Q hQ =>
  (Chain.hashed_of_le (fun _ _ => id) (Chain.rounds_freeAtOnce F hW)
    (fun _ _ _ h ⟨_, _, _, e, k⟩ => h (by subst e; exact k)) P Q hQ).trans
    (add_le_add (le_of_eq (by rw [mul_div_assoc', mul_comm])) (Chain.sq_le _ _))

end SeedEngine.Proof
