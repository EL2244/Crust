import ExactSeeds.Proof.FactorCalls
import ExactSeeds.Proof.GameTheta
/-! # From one attempt to many

A hybrid over the index of the attempt carries the bound for one attempt to all attempts, and a union bound over that
index carries the bound on a guess. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common Online
open scoped ENNReal
variable {δ ε α : Type}

/-- The first `k` attempts are answered by `c₂`, and the later ones by `c₁`. -/
def mixed (c₁ : FactorClosed δ) (c₂ : FactorClosed ε) (k : ℕ) : FactorClosed (δ ⊕ ε) where
  make j _ := if j < k then Sum.inr <$> c₂.make 0 none else Sum.inl <$> c₁.make 0 none
  spoil h := h.elim c₁.spoil c₂.spoil
  top h m := h.elim (fun h => (fun r => (r.1, .inl r.2)) <$> c₁.top h m) fun h => (fun r => (r.1, .inr r.2)) <$> c₂.top h m
  low h lie := h.elim (c₁.low · lie) (c₂.low · lie)
  nonce h c lie := h.elim (c₁.nonce · c lie) (c₂.nonce · c lie)
  window h c named := h.elim (c₁.window · c named) (c₂.window · c named)
  release h := h.elim c₁.release c₂.release

section Hybrid
variable {S : Setting} {c₁ : FactorClosed δ} {c₂ : FactorClosed ε} {k : ℕ}
theorem embeds_left : Embeds Sum.inl c₁ (mixed c₁ c₂ k) := by constructor <;> intros <;> rfl
theorem embeds_right : Embeds Sum.inr c₂ (mixed c₁ c₂ k) := by constructor <;> intros <;> rfl
theorem plant_left : plant k Sum.inl c₁ (mixed c₁ c₂ k) = mixed c₁ c₂ k := by
  simp only [plant, mixed, Core.mk.injEq, and_true]
  funext j _
  split
  · rw [if_neg (by omega)]
  · rfl
theorem plant_right : plant k Sum.inr c₂ (mixed c₁ c₂ k) = mixed c₁ c₂ (k + 1) := by
  simp only [plant, mixed, Core.mk.injEq, and_true]
  funext j _
  split
  · rw [if_pos (by omega)]
  · exact if_congr (by omega) rfl rfl
theorem value_first (h₁ : ∀ j o, c₁.make j o = c₁.make 0 none) (P : Driver α) (g : α → Log → ℝ≥0∞) :
    value S (mixed c₁ c₂ 0) P g = value S c₁ P g :=
  value_through embeds_left (fun j o => by rw [h₁]; rfl) P g
theorem value_last (h₂ : ∀ j o, c₂.make j o = c₂.make 0 none) {P : Driver α} {N : ℕ} (hP : P.Starts N)
    (g : α → Log → ℝ≥0∞) : value S (mixed c₁ c₂ N) P g = value S c₂ P g := by
  rw [← value_through (ι := Sum.inr) (core := { mixed c₁ c₂ N with make := fun _ _ => Sum.inr <$> c₂.make 0 none })
    (by constructor <;> intros <;> rfl) (fun j o => by rw [h₂ j o]) P g, value, value, run, run,
    serve_make_congr S _ (mixed c₁ c₂ N) (fun _ _ => Sum.inr <$> c₂.make 0 none)
      (fun j hj => funext fun _ => (if_pos hj).symm) hP]

/-- A bound for drivers with one attempt gives a bound for drivers with `N` attempts. The factors multiply and the terms
add. Both cores make each attempt alike, whatever it carries. -/
theorem hybrid (d₁ : δ) (d₂ : ε) (h₁ : ∀ j o, c₁.make j o = c₁.make 0 none) (h₂ : ∀ j o, c₂.make j o = c₂.make 0 none)
    {θ t : ℝ≥0∞} (hθ : 1 ≤ θ)
    (one : ∀ (α : Type) (P : Driver α) (g : α → Log → ℝ≥0∞), P.Starts 1 → (∀ x l, g x l ≤ 1) →
      value S c₁ P g ≤ θ * (value S c₂ P g + t))
    {P : Driver α} {N : ℕ} {g : α → Log → ℝ≥0∞} (hP : P.Starts N) (hg : ∀ x l, g x l ≤ 1) :
    value S c₁ P g ≤ θ ^ N * (value S c₂ P g + N * t) := by
  have step (k : ℕ) : value S (mixed c₁ c₂ k) P g ≤ θ * (value S (mixed c₁ c₂ (k + 1)) P g + t) := by
    rw [← plant_right, value_factor embeds_right d₂]
    conv_lhs => rw [← plant_left, value_factor embeds_left d₁]
    exact one _ _ _ (factor_starts P) fun _ _ => hg _ _
  have all (k : ℕ) : value S c₁ P g ≤ θ ^ k * (value S (mixed c₁ c₂ k) P g + k * t) := by
    induction k with
    | zero => simp [value_first h₁]
    | succ k ih =>
      calc _ ≤ θ ^ k * (θ * (value S (mixed c₁ c₂ (k + 1)) P g + t) + θ * (k * t)) :=
            ih.trans (mul_le_mul_right (add_le_add (step k) (le_mul_of_one_le_left' hθ)) _)
        _ = _ := by push_cast; ring
  rw [← value_last (c₁ := c₁) h₂ hP]
  exact all N
end Hybrid

/-- All attempts on nonces of their own, from one attempt. -/
theorem fresh_of (h : OneMessage) : Fresh := fun H S L a s _ _ _ _ k1 k2 hδ hP hg =>
  hybrid ⟨0, [], 0⟩ .blank (fun _ _ => rfl) (fun _ _ => rfl) (Terms.one_le_ofReal_theta S hδ)
    (fun α P g hP hg => h H S L a s α P g k1 k2 hδ hP hg) hP hg

/-- The driver outputs the answer of the stock signer to attempt `k`, which no release gave. -/
def GuessedAt (k : ℕ) (r : (Bytes × Sig) × State Plan) : Prop :=
  (∃ x, r.2.attempts[k]? = some x ∧ x.hidden.sig = some r.1.2 ∧ x.msg = r.1.1) ∧ (r.1.1, some r.1.2) ∉ r.2.log

theorem guessed_inner {k : ℕ} {x : Bytes × Sig} {so : State (Option Plan)} {si : State Plan} (T : Tied k so si)
    (h : GuessedAt k (x, glue id .blank so si)) : Guessed (x, si) := by
  obtain ⟨⟨y, e, e1, e2⟩, hl⟩ := h
  rw [glue_get, Option.map_eq_some_iff] at e
  obtain ⟨r, er, rfl⟩ := e
  obtain ⟨e0, p, st, ei, -⟩ := T.here r er
  refine ⟨⟨⟨p, st, r.msg⟩, by simp [ei], ?_, e2⟩, fun hm => hl (T.log hm)⟩
  simpa [e0, fill, ei] using e1

/-- A guess among `N` attempts, from a guess on one attempt. -/
theorem guessAmong_of (h : GuessAmong 1) (N : ℕ) : GuessAmong N := by
  intro H S L a s P k1 k2 hP
  have E : Embeds id (signed H S L a s) (signed H S L a s) := ⟨fun _ => rfl, fun _ _ => (id_map _).symm, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  have same (k : ℕ) : plant k id (signed H S L a s) (signed H S L a s) = signed H S L a s := by
    have : (plant k id (signed H S L a s) (signed H S L a s)).make = (signed H S L a s).make :=
      funext fun j => funext fun _ => ite_self (c := j = k) (pure Plan.blank)
    exact congrArg (fun m => { signed H S L a s with make := m }) this
  have one (k : ℕ) : mean (run S (signed H S L a s) P) (fun r => ind (GuessedAt k r)) ≤ guessTerm S L a.2 := by
    have := h H S L a s (Prod.fst <$> factor S k (signed H S L a s) P) k1 k2 (factor_starts P).map
    rw [Nat.cast_one, one_mul, ← mean_ind, run] at this
    erw [serve_map, LowerBounds.Exact.law_map, mean_map] at this
    rw [← same k, run_factor E .blank, mean_map]
    exact (mean_ind_mono _ fun r hr => guessed_inner (run_tied E .blank P r hr)).trans this
  rw [← mean_ind]
  calc _ ≤ mean (run S (signed H S L a s) P) fun r => ind (∃ k ∈ Finset.range N, GuessedAt k r) := by
        refine mean_ind_mono _ fun r hr ⟨⟨x, hx, e⟩, hl⟩ => ?_
        obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
        have l1 : k < r.2.attempts.length := (List.getElem?_eq_some_iff.1 hk).1
        have l2 : r.2.attempts.length ≤ N := leaves_support (serve_length S _ _ hP) r hr
        exact ⟨k, Finset.mem_range.2 (by omega), ⟨x, hk, e⟩, hl⟩
    _ ≤ ∑ _k ∈ Finset.range N, guessTerm S L a.2 :=
        (mean_ind_exists_le ..).trans (Finset.sum_le_sum fun k _ => one k)
    _ = _ := by simp
end ExactSeeds.Proof
