import KeyMoves.Proof.Plain
import KeyMoves.Proof.Shares
import KeyMoves.Proof.Draws

/-! # A lazy table is a finite uniform table, and moves of tables -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
open scoped ENNReal
variable {T : Sorts} {α β β' σ σ' Sig : Type}

/-- A table that is zero outside `I`. -/
def ext (I : Finset (Pos T)) (u : I → Val T) : Pos T → Val T := fun z => if h : z ∈ I then u ⟨z, h⟩ else 0
/-- The value of the program reads positions of `I` only. -/
def Covers (I : Finset (Pos T)) (G : Tab T β) : Prop := ∀ t t', (∀ z ∈ I, t z = t' z) → tabVal t G = tabVal t' G
/-- The share of tables on `I` on which the result meets `W`. -/
def eager (I : Finset (Pos T)) (G : Tab T β) (W : β → (Pos T → Val T) → Prop) : ℝ :=
  share (I → Val T) fun u => ∃ b, tabVal (ext I u) G = some b ∧ W b (ext I u)

theorem ext_mem {I : Finset (Pos T)} (u : I → Val T) {z} (h : z ∈ I) : ext I u z = u ⟨z, h⟩ := dif_pos h
theorem ext_not_mem {I : Finset (Pos T)} (u : I → Val T) {z} (h : z ∉ I) : ext I u z = 0 := dif_neg h
theorem ext_cut {I : Finset (Pos T)} (t : Pos T → Val T) : ∀ z ∈ I, ext I (fun z => t z) z = t z := fun _ h => ext_mem _ h
theorem Covers.mono {I J : Finset (Pos T)} {G : Tab T β} (h : Covers I G) (hIJ : I ⊆ J) : Covers J G := fun t t' e => h t t' fun z hz => e z (hIJ hz)
/-- The program asks positions of `J` only. -/
def Asks (J : Finset (Pos T)) : Tab T β → Prop
  | .ret _ => True
  | .draw .. => True
  | .ask z k => z ∈ J ∧ ∀ v, Asks J (k v)
theorem Asks.mono {I J : Finset (Pos T)} {G : Tab T β} (h : Asks I G) (hIJ : I ⊆ J) : Asks J G := by
  induction G with
  | ret a => trivial
  | draw p k ih => trivial
  | ask z k ih => exact ⟨hIJ h.1, fun v => ih v (h.2 v)⟩
theorem exists_asks (G : Tab T β) : ∃ J, Asks J G := by
  induction G with
  | ret a => exact ⟨∅, trivial⟩
  | draw p k ih => exact ⟨∅, trivial⟩
  | ask z k ih =>
    choose J hJ using ih
    exact ⟨insert z (univ.biUnion J), mem_insert_self .., fun v => (hJ v).mono ((subset_biUnion_of_mem J (mem_univ v)).trans (subset_insert ..))⟩
theorem Asks.covers {J : Finset (Pos T)} {G : Tab T β} (h : Asks J G) : Covers J G := by
  intro t t' e
  induction G with
  | ret a => rfl
  | draw p k ih => rfl
  | ask z k ih => simp only [tabVal, ← e z h.1]; exact ih _ (h.2 _)
theorem exists_cover {G : Tab T β} (_hG : NoDraw G) : ∃ I, Covers I G := (exists_asks G).imp fun _ h => h.covers

/-- A uniform table on `J`, read along an injective map of positions, is a uniform table on `I`. -/
theorem share_along {I J : Finset (Pos T)} {π : Pos T → Pos T} (hπ : Injective π) (h : ∀ z ∈ I, π z ∈ J) (p : (I → Val T) → Prop) :
    share (J → Val T) (fun u => p fun z => ext J u (π z)) = share (I → Val T) p := by
  let i : I → J := fun z => ⟨π z, h z z.2⟩
  have hi : Injective i := fun a b e => Subtype.ext (hπ (congrArg Subtype.val e))
  rw [← share_onto' (⟨⟨fun u => u ∘ i, rfl⟩, fun _ _ => rfl⟩ : (J → Val T) →+ (I → Val T)) (hi.surjective_comp_right) p]
  refine share_congr fun u => ?_
  rw [show (fun z : I => ext J u (π z)) = u ∘ i from funext fun z => ext_mem u (h z z.2)]; rfl
theorem eager_along {G : Tab T β} {I J : Finset (Pos T)} (hI : Covers I G) {π : Pos T → Pos T} (hπ : Injective π) (h : ∀ z ∈ I, π z ∈ J) (W : β → Prop) :
    eager I G (fun b _ => W b) = share (J → Val T) fun u => ∃ b, tabVal (ext J u ∘ π) G = some b ∧ W b := by
  rw [eager, ← share_along hπ h]
  refine share_congr fun u => ?_
  rw [hI (ext I fun z => ext J u (π z)) (ext J u ∘ π) (ext_cut (ext J u ∘ π))]
theorem eager_cover {G : Tab T β} {I J : Finset (Pos T)} (hI : Covers I G) (hJ : Covers J G) (W : β → Prop) :
    eager I G (fun b _ => W b) = eager J G fun b _ => W b :=
  (eager_along hI injective_id (J := I ∪ J) (fun _ h => mem_union_left _ h) W).trans
    (eager_along hJ injective_id (J := I ∪ J) (fun _ h => mem_union_right _ h) W).symm

theorem mean_unif_share {X : Type} [Fintype X] [Nonempty X] (p : X → Prop) : (mean (unif X) fun x => ind (p x)).toReal = share X p := by
  rw [mean_unif, share_eq, card_filter]
  simp only [ind, ENNReal.toReal_div, ENNReal.toReal_natCast, sum_boole, Nat.cast_id]
theorem mean_redraw {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V] (c : ι) (g : (ι → V) → ℝ≥0∞) :
    mean (unif (ι → V)) g = mean (unif V) fun v => mean (unif (ι → V)) fun u => g (update u c v) := by
  let e : Equiv.Perm (V × (ι → V)) := ⟨fun z => (z.2 c, update z.2 c z.1), fun z => (z.2 c, update z.2 c z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => g z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm
theorem lazy_mean {G : Tab T β} (hG : NoDraw G) {J} (hJ : Asks J G) (W : β → Prop) (S : Pos T → Option (Val T)) :
    mean (lazy (fun _ => unif (Val T)) G S) (fun b => ind (W b)) =
      mean (unif (J → Val T)) fun u => ind (∃ b, tabVal (fun z => (S z).getD (ext J u z)) G = some b ∧ W b) := by
  induction G generalizing S with
  | ret a => simp [lazy, tabVal]
  | draw p k ih => exact hG.elim
  | ask c k ih =>
    rw [lazy]
    cases hS : S c with
    | some v => simp only [tabVal, hS, Option.getD_some, ih v (hG v) (hJ.2 v)]
    | none =>
      simp only [mean_bind, fun v => ih v (hG v) (hJ.2 v)]
      refine Eq.trans ?_ (mean_redraw (⟨c, hJ.1⟩ : J) _).symm
      refine congrArg _ (funext fun v => congrArg _ (funext fun u => ?_))
      have (i : DecidableEq (Pos T)) : (fun z => (@update _ _ i S c (some v) z).getD (ext J u z)) = fun z => (S z).getD (ext J (update u ⟨c, hJ.1⟩ v) z) := by
        funext z; by_cases hz : z = c
        · subst hz; simp [hS, ext_mem _ hJ.1]
        · by_cases hm : z ∈ J <;> simp [hz, ext, hm]
      simp only [tabVal, this, hS, Option.getD_none, ext_mem _ hJ.1, update_self]
      congr!
theorem lazy_eager {G : Tab T β} (hG : NoDraw G) {I} (hI : Covers I G) (W : β → Prop) :
    chance (lazy (fun _ => unif (Val T)) G fun _ => none) W = eager I G fun b _ => W b := by
  obtain ⟨J, hJ⟩ := exists_asks G
  rw [chance_eq_mean, lazy_mean hG hJ, mean_unif_share, eager_cover hI hJ.covers]; rfl

theorem eager_mono {G : Tab T β} {G' : Tab T β'} {I} {W : β → (Pos T → Val T) → Prop} {W' : β' → (Pos T → Val T) → Prop}
    (h : ∀ t b, tabVal t G = some b → W b t → ∃ b', tabVal t G' = some b' ∧ W' b' t) : eager I G W ≤ eager I G' W' :=
  share_mono fun _ ⟨b, e, w⟩ => h _ b e w
theorem eager_or {G : Tab T β} {I} (W W' : β → (Pos T → Val T) → Prop) : eager I G (fun b t => W b t ∨ W' b t) ≤ eager I G W + eager I G W' :=
  (share_mono fun _ ⟨b, e, w⟩ => w.imp (fun w => ⟨b, e, w⟩) fun w => ⟨b, e, w⟩).trans (share_or _ _)
theorem eager_exists {G : Tab T β} {I} (n : ℕ) (W : ℕ → β → (Pos T → Val T) → Prop) {e : ℝ} (h : ∀ q < n, eager I G (W q) ≤ e) :
    eager I G (fun b t => ∃ q < n, W q b t) ≤ n * e := by
  have := share_exists (range n) (fun q (u : I → Val T) => ∃ b, tabVal (ext I u) G = some b ∧ W q b (ext I u)) fun q hq => h q (mem_range.1 hq)
  rw [card_range] at this
  exact (share_mono fun _ ⟨b, e, q, hq, w⟩ => ⟨q, mem_range.2 hq, b, e, w⟩).trans this
theorem eager_not {G : Tab T β} (hG : NoDraw G) {I} (W : β → (Pos T → Val T) → Prop) : eager I G (fun b t => ¬ W b t) = 1 - eager I G W := by
  rw [eager, eager, ← share_not]
  refine share_congr fun u => ?_
  obtain ⟨b, e⟩ := tabVal_some (ext I u) hG
  simp [e]

end KeyMoves
