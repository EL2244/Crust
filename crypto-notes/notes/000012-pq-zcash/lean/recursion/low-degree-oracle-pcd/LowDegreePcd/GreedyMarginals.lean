import Mathlib
/-! The set B(U) of greedy marginals, quantum case. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Finset Classical Module
noncomputable section
namespace LowDegreeOracle.Stair.GreedyMarginals
variable {F Φ W : Type*} [Field F] [AddCommGroup Φ] [Module F Φ] [Module.Finite F Φ] [LinearOrder W] (e : W → Φ)
def sp (Y : Finset W) : Submodule F Φ := Submodule.span F (e '' Y)
def val (U : Submodule F Φ) (Y : Finset W) : ℤ := 2 * (finrank F (U ⊓ sp e Y : Submodule F Φ) : ℤ) - Y.card
def ht (U : Submodule F Φ) (G : Finset W) : ℤ := G.powerset.sup' ⟨∅, by simp⟩ (val e U)
def B (U : Submodule F Φ) (G : Finset W) : Finset W :=
  G.filter fun w => ht e U (G.filter (w < ·)) < ht e U (G.filter (w ≤ ·))
variable {e}
theorem le_ht (U : Submodule F Φ) {G Y : Finset W} (h : Y ⊆ G) : val e U Y ≤ ht e U G :=
  le_sup' (val e U) (mem_powerset.2 h)
theorem ex_ht (U : Submodule F Φ) (G : Finset W) : ∃ Y ⊆ G, ht e U G = val e U Y := by
  obtain ⟨Y, a, b⟩ := exists_mem_eq_sup' (s := G.powerset) ⟨∅, by simp⟩ (val e U)
  exact ⟨Y, mem_powerset.1 a, b⟩
theorem val_empty (U : Submodule F Φ) : val e U ∅ = 0 := by
  have : U ⊓ sp e ∅ = ⊥ := by simp [sp]
  rw [val, this]; simp
theorem ht_nonneg (U : Submodule F Φ) (G : Finset W) : 0 ≤ ht e U G :=
  (val_empty (e := e) U).ge.trans (le_ht U (empty_subset G))
theorem small {U : Submodule F Φ} {Y} (h : 0 ≤ val e U Y) : Y.card ≤ 2 * finrank F U := by
  have : finrank F (U ⊓ sp e Y : Submodule F Φ) ≤ finrank F U := Submodule.finrank_mono inf_le_left
  unfold val at h; omega
theorem gap {A A' : Submodule F Φ} (h : A ≤ A') (S : Submodule F Φ) :
    finrank F (A' ⊓ S : Submodule F Φ) + finrank F A ≤ finrank F (A ⊓ S : Submodule F Φ) + finrank F A' := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq (A' ⊓ S) A
  have b : finrank F (A' ⊓ S ⊔ A : Submodule F Φ) ≤ finrank F A' := Submodule.finrank_mono (sup_le inf_le_left h)
  have c : finrank F (A' ⊓ S ⊓ A : Submodule F Φ) ≤ finrank F (A ⊓ S : Submodule F Φ) :=
    Submodule.finrank_mono (le_inf inf_le_right (inf_le_left.trans inf_le_right))
  omega
theorem ht_grow {U U' : Submodule F Φ} (h : U ≤ U') (G : Finset W) :
    ht e U' G + 2 * finrank F U ≤ ht e U G + 2 * finrank F U' := by
  obtain ⟨Y, a, b⟩ := ex_ht (e := e) U' G
  have := le_ht (e := e) U a
  have := gap h (sp e Y)
  unfold val at *; omega
theorem ht_insert (U : Submodule F Φ) (G : Finset W) (a : W) :
    ht e U G ≤ ht e U (insert a G) ∧ ht e U (insert a G) ≤ ht e U G + 1 := by
  constructor
  · obtain ⟨Y, x, y⟩ := ex_ht (e := e) U G
    exact y ▸ le_ht U (x.trans (subset_insert _ _))
  · obtain ⟨Y, x, y⟩ := ex_ht (e := e) U (insert a G)
    by_cases c : a ∈ Y
    · have h1 := le_ht (e := e) U (subset_insert_iff.1 x)
      have s : sp (F := F) e Y = Submodule.span F {e a} ⊔ sp e (Y.erase a) := by
        conv_lhs => rw [← insert_erase c]
        rw [sp, coe_insert, Set.image_insert_eq, Submodule.span_insert]; rfl
      have h2 := gap (show sp (F := F) e (Y.erase a) ≤ sp e Y from s ▸ le_sup_right) U
      have h3 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span F {e a}) (sp e (Y.erase a))
      have h4 : finrank F (Submodule.span F {e a}) ≤ 1 := by simpa using finrank_span_le_card (R := F) {e a}
      rw [← s] at h3
      rw [inf_comm, inf_comm (sp e (Y.erase a))] at h2
      have := card_erase_add_one c
      unfold val at *; omega
    · have := le_ht (e := e) U ((subset_insert_iff_of_notMem c).1 x); omega
/-- the marginals sum to h~ -/
theorem B_card (U : Submodule F Φ) (G : Finset W) : ((B e U G).card : ℤ) = ht e U G := by
  induction G using Finset.induction_on_min with
  | empty => simp [B, ht, val_empty]
  | insert a G ha ih =>
    have na : a ∉ G := fun c => lt_irrefl _ (ha a c)
    have e1 : (insert a G).filter (a < ·) = G := by ext x; have := ha x; simp; grind
    have e2 : (insert a G).filter (a ≤ ·) = insert a G := by ext x; have := ha x; simp; grind
    have e3 : G.filter (fun w => ht e U ((insert a G).filter (w < ·)) < ht e U ((insert a G).filter (w ≤ ·)))
        = B e U G := filter_congr fun w hw => by
      rw [filter_insert, filter_insert, if_neg (not_lt.2 (ha w hw).le), if_neg (not_le.2 (ha w hw))]
    have := ht_insert (e := e) U G a
    rw [B, filter_insert, e1, e2, e3]
    split_ifs with c
    · rw [card_insert_of_notMem (show a ∉ B e U G from fun d => na (mem_filter.1 d).1)]; push_cast; omega
    · omega
/-- B grows by at most 2 a dimension -/
theorem B_grow {U U' : Submodule F Φ} (h : U ≤ U') (G : Finset W) :
    (B e U' G).card + 2 * finrank F U ≤ (B e U G).card + 2 * finrank F U' := by
  have := ht_grow (e := e) h G
  rw [← B_card, ← B_card] at this; omega
/-- monotone, given that spans of small sets intersect as the sets do (any 4 n0 points independent) -/
theorem B_mono {n0} (hI : ∀ Y Y' : Finset W, Y.card ≤ 2 * n0 → Y'.card ≤ 2 * n0 →
      sp (F := F) e Y ⊓ sp e Y' ≤ sp e (Y ∩ Y'))
    {U U' : Submodule F Φ} (h : U ≤ U') (hd : finrank F U' ≤ n0) (G : Finset W) : B e U G ⊆ B e U' G := by
  intro w hw
  obtain ⟨wG, lt⟩ := mem_filter.1 hw
  refine mem_filter.2 ⟨wG, ?_⟩
  obtain ⟨Y, a, b⟩ := ex_ht (e := e) U (G.filter (w ≤ ·))
  obtain ⟨Y', a', b'⟩ := ex_ht (e := e) U' (G.filter (w < ·))
  have d := Submodule.finrank_mono h
  have s := small (b ▸ ht_nonneg (e := e) U _)
  have s' := small (b' ▸ ht_nonneg (e := e) U' _)
  have h1 := le_ht (e := e) U (inter_subset_right.trans a' : Y ∩ Y' ⊆ _)
  have h2 := le_ht (e := e) U' (union_subset a (a'.trans (monotone_filter_right _ fun _ _ => le_of_lt)))
  have k := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ sp e Y) (U' ⊓ sp e Y')
  have m : ∀ {X X' : Finset W}, X ⊆ X' → sp (F := F) e X ≤ sp e X' := fun x =>
    Submodule.span_mono (Set.image_mono (coe_subset.2 x))
  have k1 : finrank F (U ⊓ sp e Y ⊔ U' ⊓ sp e Y' : Submodule F Φ) ≤ finrank F (U' ⊓ sp e (Y ∪ Y') : Submodule F Φ) :=
    Submodule.finrank_mono (sup_le (inf_le_inf h (m subset_union_left)) (inf_le_inf_left _ (m subset_union_right)))
  have k2 : finrank F (U ⊓ sp e Y ⊓ (U' ⊓ sp e Y') : Submodule F Φ) ≤ finrank F (U ⊓ sp e (Y ∩ Y') : Submodule F Φ) :=
    Submodule.finrank_mono (le_inf (inf_le_left.trans inf_le_left)
      ((inf_le_inf inf_le_right inf_le_right).trans (hI Y Y' (by omega) (by omega))))
  have := card_union_add_card_inter Y Y'
  unfold val at *; omega
/-- determined points are in B -/
theorem B_mem {U : Submodule F Φ} {G : Finset W} {w} (wG : w ∈ G) (hU : e w ∈ U)
    (hI : ∀ Y : Finset W, Y.card ≤ 2 * finrank F U → w ∉ Y → e w ∉ sp (F := F) e Y) : w ∈ B e U G := by
  refine mem_filter.2 ⟨wG, ?_⟩
  obtain ⟨Y, a, b⟩ := ex_ht (e := e) U (G.filter (w < ·))
  have nw : w ∉ Y := fun c => lt_irrefl _ (mem_filter.1 (a c)).2
  have n := hI Y (small (b ▸ ht_nonneg (e := e) U _)) nw
  have h2 := le_ht (e := e) U (insert_subset (mem_filter.2 ⟨wG, le_rfl⟩)
    (a.trans (monotone_filter_right _ fun _ _ => le_of_lt)) : insert w Y ⊆ G.filter (w ≤ ·))
  have k : finrank F (U ⊓ sp e Y : Submodule F Φ) < finrank F (U ⊓ sp e (insert w Y) : Submodule F Φ) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
      (inf_le_inf_left _ (Submodule.span_mono (Set.image_mono (coe_subset.2 (subset_insert _ _))))) fun c => by
        have : e w ∈ U ⊓ sp e (insert w Y) := ⟨hU, Submodule.subset_span ⟨w, by simp, rfl⟩⟩
        rw [← c] at this; exact n this.2)
  have := card_insert_of_notMem nw
  unfold val at *; omega
end LowDegreeOracle.Stair.GreedyMarginals
#print axioms LowDegreeOracle.Stair.GreedyMarginals.B_mem
#print axioms LowDegreeOracle.Stair.GreedyMarginals.B_grow
#print axioms LowDegreeOracle.Stair.GreedyMarginals.B_mono
