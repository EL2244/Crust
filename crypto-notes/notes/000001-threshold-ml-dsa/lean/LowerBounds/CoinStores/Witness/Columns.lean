import LowerBounds.CoinStores.Main

/-! # The game of verdicts on values and tags

The bound under a stop holds for a prover that sends values and tags on columns of seeds, and each move of the game is
played by some values and tags. -/

noncomputable section

namespace LowerBounds.CoinStores.Witness

open Finset
open scoped Classical

/-- One session on columns: the residues under its label, and the values and tags that the prover sends. -/
structure Move (F Col : Type) (K : ℕ) where
  r : Col → Fin K → F
  u : Col → F
  t : Col → F

/-- All columns agree. -/
def Move.ok {F Col : Type} [Field F] {K : ℕ} (ι : Fin K → F) (m : Move F Col K) (Δ : Col → Fin K) : Prop :=
  ∀ c, Agrees ι (m.r c) (m.u c) (m.t c) (Δ c)

/-- The columns with a false value. -/
def Move.bad {F Col : Type} [Field F] [Fintype Col] {K : ℕ} (m : Move F Col K) : Finset Col :=
  univ.filter fun c => m.u c ≠ ∑ x, m.r c x

/-- The verdicts of the first `n` sessions. -/
def rv {F Col : Type} [Field F] {K : ℕ} (ι : Fin K → F) (ρ : List Bool → Move F Col K) (Δ : Col → Fin K) : ℕ → List Bool
  | 0 => []
  | n + 1 => decide ((ρ (rv ι ρ Δ n)).ok ι Δ) :: rv ι ρ Δ n

/-- The columns that passed with a false value in the first `n` sessions. -/
def rp {F Col : Type} [Field F] [Fintype Col] {K : ℕ} (ι : Fin K → F) (ρ : List Bool → Move F Col K) (Δ : Col → Fin K) :
    ℕ → Finset Col
  | 0 => ∅
  | n + 1 => if (ρ (rv ι ρ Δ n)).ok ι Δ then rp ι ρ Δ n ∪ (ρ (rv ι ρ Δ n)).bad else rp ι ρ Δ n

/-- No prover on values and tags passes with false values in `d` columns before refusal number `Fs` with a chance over
the bound of the game. -/
theorem on_columns {F Col : Type} [Field F] [Fintype Col] {K : ℕ} (ι : Fin K → F) (hι : Function.Injective ι)
    (hK : 1 ≤ K) (d Fs : ℕ) (hF : 1 ≤ Fs) (ρ : List Bool → Move F Col K) :
    chance (fun Δ : Col → Fin K => ∃ n, (rv ι ρ Δ n).count false < Fs ∧ d ≤ (rp ι ρ Δ n).card) ≤ best K d Fs := by
  choose σ h1 h2 using fun h : List Bool => sessionClaim F Col K ι (ρ h).r (ρ h).u (ρ h).t hι
  have hv : ∀ Δ n, verdicts σ Δ n = rv ι ρ Δ n := fun Δ n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : (σ (rv ι ρ Δ n)).Passes Δ ↔ (ρ (rv ι ρ Δ n)).ok ι Δ := h2 _ _
      simp only [verdicts, rv, ih, e]
  have hp : ∀ Δ n, rp ι ρ Δ n ⊆ passed σ Δ n := fun Δ n => by
    induction n with
    | zero => exact subset_rfl
    | succ n ih =>
      have e : (σ (rv ι ρ Δ n)).Passes Δ ↔ (ρ (rv ι ρ Δ n)).ok ι Δ := h2 _ _
      simp only [passed, rp, hv, e]
      split_ifs
      · refine union_subset_union ih fun c hc => (h1 _ c).2 fun e => ?_
        exact (mem_filter.1 hc).2 e.1
      · exact ih
  refine le_trans ?_ ((stopClaim Col K d Fs hK hF).2.1 σ)
  unfold chance
  gcongr with Δ
  rintro ⟨n, a, b⟩
  exact ⟨n, by rw [hv]; exact a, b.trans (card_le_card (hp Δ n))⟩

/-- Each session of the game is played by values and tags, with a false value in each altered column where it names a digit. -/
theorem played {F Col : Type} [Field F] {K : ℕ} (ι : Fin K → F) (hι : Function.Injective ι) (r : Col → Fin K → F)
    (s : Session Col K) : ∃ u t : Col → F, (∀ c, c ∈ s.altered → s.agrees c ≠ none → u c ≠ ∑ x, r c x) ∧
      ∀ Δ, s.Passes Δ ↔ ∀ c, Agrees ι (r c) (u c) (t c) (Δ c) := by
  have key : ∀ c, ∃ u t : F, (c ∈ s.altered → s.agrees c ≠ none → u ≠ ∑ x, r c x) ∧
      ∀ δ, (c ∈ s.altered → s.agrees c = some δ) ↔ Agrees ι (r c) u t δ := fun c => by
    obtain ⟨a1, a2, a3, -⟩ := columnClaim F (Fin K) ι (r c) hι
    by_cases hc : c ∈ s.altered
    · cases hg : s.agrees c with
      | none =>
        refine ⟨∑ x, r c x, ∑ x, ι x * r c x + 1, fun _ h => absurd rfl h, fun δ => ?_⟩
        have := a1 δ
        simp only [hc, true_imp_iff, reduceCtorEq, false_iff]
        intro h
        unfold Agrees at this h
        have : (1 : F) = 0 := by linear_combination this - h
        exact one_ne_zero this
      | some g =>
        have hu : ∑ x, r c x + 1 ≠ ∑ x, r c x := by simp
        refine ⟨∑ x, r c x + 1, ∑ x, ι x * r c x + ι g * (∑ x, r c x + 1 - ∑ x, r c x), fun _ _ => hu, fun δ => ⟨fun h => ?_, fun h _ => ?_⟩⟩
        · obtain rfl : g = δ := Option.some.inj (h hc)
          exact a3 _ g
        · rw [a2 _ _ _ _ hu h (a3 _ g)]
    · exact ⟨_, _, fun h => absurd h hc, fun δ => ⟨fun _ => a1 δ, fun _ h => absurd h hc⟩⟩
  choose u t h1 h2 using key
  exact ⟨u, t, h1, fun Δ => forall_congr' fun c => h2 c (Δ c)⟩

end LowerBounds.CoinStores.Witness

end
