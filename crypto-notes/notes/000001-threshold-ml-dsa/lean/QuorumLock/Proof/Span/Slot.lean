import QuorumLock.Proof.Span.Reduce
import QuorumLock.Proof.Span.BoundOne
/-! # The union over sets of messages in one slot -/
open Finset
open scoped BigOperators

namespace QuorumLock

open Classical in
theorem card_restrict {G X : Type} [Fintype G] [Fintype X] (T : Finset G)
    (P : (T → X) → Prop) :
    (univ.filter (fun H : G → X => P (fun g : T => H g))).card =
      (univ.filter P).card * Fintype.card X ^ (Fintype.card G - T.card) := by
  let e : (G → X) ≃ (T → X) × ({g // g ∉ T} → X) :=
    (Equiv.piEquivPiSubtypeProd (fun g => g ∈ T) (fun _ => X))
  have h1 : (univ.filter (fun H : G → X => P (fun g : T => H g))).card =
      (univ.filter (fun p : (T → X) × ({g // g ∉ T} → X) => P p.1)).card := by
    refine Finset.card_bij (fun H _ => e H) (fun H hH => by simpa [e] using hH) (fun H _ H' _ h => e.injective h) ?_
    intro p hp
    exact ⟨e.symm p, by simpa [e] using hp, by simp⟩
  rw [h1, show (univ.filter (fun p : (T → X) × ({g // g ∉ T} → X) => P p.1)) =
      (univ.filter P) ×ˢ (univ : Finset ({g // g ∉ T} → X)) by ext p; simp]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun]
  congr 2
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

theorem tableProb_restrict {F G : Type} [Fintype F] [Nonempty F] [Fintype G] (K : ℕ) (T : Finset G)
    (E : (T → Fin K → F) → Prop) :
    tableProb K (fun H : G → Fin K → F => E (fun g : T => H g)) = tableProb K E := by
  classical
  unfold tableProb
  have h1 := card_restrict (X := Fin K → F) T E
  have hle : T.card ≤ Fintype.card G := by simpa using Finset.card_le_univ T
  have hX : 0 < Fintype.card (Fin K → F) := Fintype.card_pos
  have hNT : Nat.card (T → Fin K → F) = Fintype.card (Fin K → F) ^ T.card := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin K → F), Nat.card_eq_fintype_card (α := T), Fintype.card_coe]
  have hNG : Nat.card (G → Fin K → F) = Fintype.card (Fin K → F) ^ Fintype.card G := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin K → F), Nat.card_eq_fintype_card (α := G)]
  have key : (univ.filter (fun H : G → Fin K → F => E (fun g : T => H g))).card * Nat.card (T → Fin K → F) =
      (univ.filter E).card * Nat.card (G → Fin K → F) := by
    rw [h1, hNT, hNG, mul_assoc, ← pow_add]
    congr 2; omega
  have hpos1 : (0 : ℝ) < Nat.card (G → Fin K → F) := by rw [hNG]; positivity
  have hpos2 : (0 : ℝ) < Nat.card (T → Fin K → F) := by rw [hNT]; positivity
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, div_eq_div_iff hpos1.ne' hpos2.ne']
  have key' : ((univ.filter (fun H : G → Fin K → F => E (fun g : T => H g))).card : ℝ) * Nat.card (T → Fin K → F) =
      ((univ.filter E).card : ℝ) * Nat.card (G → Fin K → F) := by exact_mod_cast key
  convert key' using 3
  congr
  exact Subsingleton.elim _ _

theorem tableProb_le_sum {F G : Type} [Fintype F] [Fintype G] (K : ℕ) {α : Type} (s : Finset α)
    (E : (G → Fin K → F) → Prop) (E' : α → (G → Fin K → F) → Prop) (h : ∀ H, E H → ∃ a ∈ s, E' a H) :
    tableProb K E ≤ ∑ a ∈ s, tableProb K (E' a) := by
  classical
  unfold tableProb
  rw [← Finset.sum_div]
  gcongr
  have hsub : univ.filter E ⊆ s.biUnion (fun a => univ.filter (E' a)) := by
    intro H hH
    obtain ⟨a, ha, h'⟩ := h H (Finset.mem_filter.1 hH).2
    exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

theorem sum_sets {G : Type} [Fintype G] [DecidableEq G] (φ : ℕ → ℝ) :
    ∑ T ∈ (univ : Finset G).powerset.filter (fun T => 2 ≤ T.card), φ T.card =
      ∑ r ∈ Finset.Icc 2 (Fintype.card G), ((Fintype.card G).choose r : ℝ) * φ r := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 2 (Fintype.card G)) (fun T hT => by
    have := (Finset.mem_filter.1 hT).2
    have h3 : T.card ≤ Fintype.card G := by simpa using Finset.card_le_univ T
    exact Finset.mem_Icc.2 ⟨this, h3⟩)]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr2 := (Finset.mem_Icc.1 hr).1
  rw [Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.1 hT).2], Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : ((univ : Finset G).powerset.filter (fun T => 2 ≤ T.card)).filter (fun T => T.card = r) =
      (univ : Finset G).powersetCard r := by
    ext T; simp only [mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  rw [this, Finset.card_powersetCard, Finset.card_univ]

theorem span_slot (F : Type) [Field F] [Fintype F] [DecidableEq F] (ι G : Type) [Fintype ι] [DecidableEq ι]
    [Fintype G] [DecidableEq G] (x : ι → F) (n f g K : ℕ) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (hF : 3 ≤ Fintype.card F) (hn : 3 * f + 1 ≤ n) (hg : g ≤ f) (hι : Fintype.card ι ≤ n - g) :
    tableProb K (fun H : G → Fin K → F => ∃ vote : ι → Option G, KeyInSpan K (n - f - g) x H vote) ≤
      ∑ r ∈ Finset.Icc 2 (Fintype.card G), ((Fintype.card G).choose r : ℝ) *
        spanBound (Fintype.card F) K r n f g (n - f - g) := by
  classical
  have hD : 1 ≤ n - f - g := by omega
  refine le_trans (tableProb_le_sum K ((univ : Finset G).powerset.filter (fun T => 2 ≤ T.card)) _
    (fun T H => SmallRelation K (n - f - g) x (fun g : T => H g)) ?_) ?_
  · intro H ⟨vote, hv⟩
    obtain ⟨T, hT, hrel⟩ := reduce F ι G x K (n - f - g) H vote hx h0 hD hv
    exact ⟨T, by simp [hT], hrel⟩
  · rw [← sum_sets (G := G) (fun r => spanBound (Fintype.card F) K r n f g (n - f - g))]
    refine Finset.sum_le_sum fun T hT => ?_
    have h2 : 2 ≤ T.card := (Finset.mem_filter.1 hT).2
    rw [tableProb_restrict K T (fun h => SmallRelation K (n - f - g) x h)]
    have hs := small_relation_bound F ι T x n f g K hx h0 hF hn hg hι (by simpa using h2)
    simpa using hs

end QuorumLock
