import ExactSeeds.Proof.LinesLeaders
import ExactSeeds.Proof.LinesShort
import ExactSeeds.Proof.LinesNonce
/-! # Witnesses and controls for leaders at the rounding, for gates and for counts of lines -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset ExactSeeds.Lines ExactSeeds.Proof
open Common hiding shown

/-- The premises on leaders that open no difference can be met for every matrix, place and number of leaders, and all
residues of leaders: let each line have the residue `2^20`. -/
theorem noDifferenceMet (A : Mat) (f : ℕ) (ξ : Fin f → Vec 5 Fq) (t : Fin (6 * 256)) :
    ∃ (ξ₀ : Vec 5 Fq) (h : Vec 5 ℕ) (u : Vec 5 (ℕ → Bit)) (V : Fin f → ℕ) (V₀ : ℕ),
      (∀ i, h i ≠ 0 ∧ NonceFits 8191 (∑ d, ξ d i + ξ₀ i) (h i) (u i)) ∧
      (∀ d, V d < 2 ^ 23 ∧ (V d : Fq) = -16 * A.app (ξ d) t) ∧ V₀ < 2 ^ 23 ∧
      (V₀ : Fq) = 4190208 - 16 * A.app (fun i => ξ₀ i + (8191 : ℕ) - 2 ^ 20 * h i - 524288 + 1) t := by
  obtain ⟨-, h1, h2⟩ := openTop (2 ^ 20) (by norm_num)
  have lt (x : Fq) : x.val < 2 ^ 23 := (ZMod.val_lt x).trans (by norm_num)
  refine ⟨fun i => (2 ^ 20 : ℕ) - ∑ d, ξ d i, fun _ => _, fun _ => _, fun d => (-16 * A.app (ξ d) t).val, _,
    fun i => ⟨?_, by simpa only [add_sub_cancel] using h2⟩, fun d => ⟨lt _, ZMod.natCast_zmod_val _⟩, lt _,
    ZMod.natCast_zmod_val _⟩
  rw [h1]
  exact (by decide : (2 ^ 20 % q + 8191) / 2 ^ 20 ≠ 0)
/-- The premises on the families of a gate hold if each leader sums the pieces of all sets of `f` parties that lack it. -/
theorem gateFamiliesMet {P : Type} [Fintype P] (f : ℕ) (L : Finset P) (hL : #L = f) :
    let family (d : P) : Finset (Finset P) := {T ∈ powersetCard f univ | d ∉ T}
    (∀ d, ∀ T ∈ family d, d ∉ T) ∧ ∀ T, #T = f → T ≠ L → ∃ d ∈ L, T ∈ family d := by
  refine ⟨fun d T h => (mem_filter.1 h).2, fun T hT hne => ?_⟩
  by_contra h
  push Not at h
  refine hne (eq_of_subset_of_card_le (fun d hd => ?_) (by rw [hT, hL])).symm
  by_contra c
  exact h d hd (by simp [hT, c])
/-- Control: if no leader holds a piece of the corrupt set, then no summand is hidden. Among three parties with the leader 0,
a family that holds the set `{2}` alone and the corrupt party 1, the gate does not read the pieces of the set `{1}`. -/
theorem gateNeedsCover (b : ℕ) (piece piece' : Option (Fin 3) → Finset (Fin 3) → Fin b → Bit)
    (h : ∀ i T, T ≠ {1} → piece i T = piece' i T) :
    number (piece none {0}) + ∑ d ∈ ({0} : Finset (Fin 3)), number (∑ T ∈ ({{2}} : Finset (Finset (Fin 3))), piece (some d) T) =
      number (piece' none {0}) +
        ∑ d ∈ ({0} : Finset (Fin 3)), number (∑ T ∈ ({{2}} : Finset (Finset (Fin 3))), piece' (some d) T) := by
  simp only [sum_singleton]
  rw [h none {0} (by decide), h (some 0) {2} (by decide)]
/-- Control: with fewer than 2,816 lines no key comes out. -/
theorem noKeyFromFewLines (n : ℕ) (hn : n < 2816) (keep : Fin n → Prop) (s : Fin n → ℤ) :
    keyOf (keptList keep s id) = none := by
  refine if_neg (not_le.2 (lt_of_le_of_lt ?_ hn))
  simpa [keptList] using List.length_filter_le (fun x => decide (keep x)) (List.ofFn id)
end ExactSeeds.Witness
