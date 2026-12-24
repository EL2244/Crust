import SeedEngine.Proof.PlainRun

/-! # Bundles on a program

The rules on masks, claims, gaps and rows do not read bundles. So a program that meets all rules meets them with any bundles that
meet the rules on packed places and spare parties. The latter holds among 25 holders with `f = 8` and nine slots, for keys from two groups. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Setting Proof.Plain

variable {G : Setting} [G.Chosen] (P : G.Program) (bundle : G.Place → Option G.Bundle)
  (pack : (p : G.Place) → (b : G.Bundle) → (G.kind (G.sort p)).Pack (G.carrier b))

/-- The program with these bundles and ways into them. -/
def bundled : G.Program := { P with bundle := bundle, pack := pack }

theorem bundled_run (h x named r) : (bundled P bundle pack).run h x named r = P.run h x named r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext p
    rw [run_succ, run_succ, ih]
    rfl

variable {P bundle pack}

/-- **Bundles stand apart from the other rules.** -/
theorem good_bundled {X : G.Profile} {M : G.Matching} (h : P.Good M X)
    (k : ∀ p b, bundle p = some b → P.Spare ∧ (bundled P bundle pack).Packs p b) : (bundled P bundle pack).Good M X :=
  { h with
    shape := { h.shape with packs := k }
    cancels := fun a b x named r => by
      rw [bundled_run, bundled_run]
      exact h.cancels a b x named r }

theorem round_bundle {p b} (h : P.bundle p = some b) (all : ∀ p', P.bundle p' = some b → P.round p' = P.round p) :
    P.round p = P.when (.bundle b) :=
  le_antisymm (le_sup (f := P.round) (mem_filter.2 ⟨mem_univ p, h⟩)) (Finset.sup_le fun p' k => (all p' (mem_filter.1 k).2).le)

theorem joined_eq {ι : Type} [Fintype ι] {e : ι → G.Place} (inj : Injective e) {b s}
    (h : ∀ p, P.bundle p = some b ∧ P.maskSlot p = s ↔ ∃ i, e i = p) (y) : P.joined b y s = ∑ i, (P.pack (e i) b).map (y (e i)) := by
  rw [Program.joined, ← sum_image (s := univ) (f := fun p => (P.pack p b).map (y p)) inj.injOn]
  exact sum_congr (Finset.ext fun p => by simpa using h p) fun _ _ => rfl

/-- **Spare parties at 25 holders,** with `f = 8` and nine slots. The holders form two groups, such as groups of 12 and 13. Each set of
nine in one group is an anchor, and each anchor with one more holder has a key. -/
theorem spare_25 (G : Setting) (P : G.Program) (hf : G.f = 8) (hσ : Fintype.card G.σ = 9) (hH : Fintype.card G.H = 25)
    (all : P.preparers = univ) (g : Finset G.H)
    (fam : ∀ B, B ∈ G.family ↔ #B = 10 ∧ ∃ O ⊆ B, #O = 9 ∧ (O ⊆ g ∨ Disjoint O g)) : P.Spare := by
  unfold Program.Spare
  simp only [hσ, hf, all, card_univ, hH, fam]
  refine ⟨by norm_num, by norm_num, fun B hB => hB.1, fun A _ hA => ?_⟩
  have split := card_inter_add_card_sdiff A g
  obtain ⟨O, hO, e, k⟩ : ∃ O ⊆ A, #O = 9 ∧ (O ⊆ g ∨ Disjoint O g) := by
    rcases (by omega : 9 ≤ #(A ∩ g) ∨ 9 ≤ #(A \ g)) with k | k <;> obtain ⟨O, hO, e⟩ := exists_subset_card_eq k
    exacts [⟨O, hO.trans inter_subset_left, e, .inl (hO.trans inter_subset_right)⟩,
      ⟨O, hO.trans sdiff_subset, e, .inr (disjoint_of_subset_left hO sdiff_disjoint)⟩]
  exact ⟨O, hO, e, fun j _ hj => ⟨by rw [card_insert_of_notMem hj, e], O, subset_insert _ _, e, k⟩⟩

end SeedEngine.Witness
