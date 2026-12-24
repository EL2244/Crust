import ExactSeeds.SlotBatch.Proof.Prep.ComputedDeals
import ExactSeeds.SlotBatch.Proof.ValuesBase
import Common.Tools.Product
/-! # The residues of a batch as a map of one uniform value -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Function Batch Lines Design ExactSeeds.Proof ExactSeeds.SlotBatch.Proof.Batch
open Common hiding shown law
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

/-- An affine map that is onto carries a uniform value to a uniform value. -/
theorem unif_map_affine {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] (Φ : G → H)
    (add : ∀ a b, Φ (a + b) + Φ 0 = Φ a + Φ b) (onto : Surjective Φ) : (unif G).map Φ = unif H := by
  have := unif_map_surjective (AddMonoidHom.mk' (fun a => Φ a - Φ 0) fun a b => by
    rw [eq_sub_of_add_eq (add a b)]; abel) (fun y => (onto (y + Φ 0)).imp fun a h => by simp [h]) (Φ 0)
  simpa using this
/-- Ten bits and their number. -/
def ten : (Fin 10 → Bit) ≃ Fin 1024 where
  toFun β := ⟨bits 10 β, num_lt 10 _⟩
  invFun x i := bit x.val i
  left_inv β := funext fun i => by simp only [bits, bit_num, below, i.2, if_true, dif_pos]
  right_inv x := Fin.ext (by simp only [bits_eq le_rfl, num_bit]; exact Nat.mod_eq_of_lt x.2)
theorem spread_add {α : Type} [AddMonoid α] {n : ℕ} (v w : Fin n → α) (i : ℕ) :
    spread 0 (v + w) i = spread 0 v i + spread 0 w i := by
  unfold spread; split_ifs <;> simp

variable {N : ℕ} (B : Batch.Program N) (r : BatchReq N)
abbrev Three := (Fin (B.lay .low).slots → Fp) × (Fin (B.lay .kept).slots → Fp) × (Fin (B.lay .fresh).slots → Fp)
/-- The masks of index `i` from three lists. -/
def three (i : ℕ) (t : Three B) (P : Part) : ℕ → Fp :=
  if i < made r P then (match P with | .low => spread 0 t.1 | .kept => spread 0 t.2.1 | .fresh => spread 0 t.2.2) else 0
abbrev most := max r.attempts.length (max r.kept r.fresh)
theorem masks_eq : law (masks B.slots r) =
    (unif (Fin (most r) → Three B)).map fun v => spread 0 fun i : Fin (most r) => three B r i (v i) := by
  have one (i : Fin (most r)) : (uniformSlots B.slots
      (fun | .low => i.val < r.attempts.length | .kept => i.val < r.kept | .fresh => i.val < r.fresh) :
      LowerBounds.Exact.Plain _).Same (sample ((unif (Three B)).map (three B r i))) := by
    refine (same_bind (several_same _ _ _) fun _ => same_bind (several_same _ _ _) fun _ =>
      same_bind (several_same _ _ _) fun _ => same_pure _).trans (.of_eq (congrArg _ (ext_mean fun g => ?_)))
    simp only [mean_bind, mean_pure, mean_map, mean_many_unif, mean_unif_prod]
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun c => congrArg _ (funext fun P => ?_))))
    cases P <;> exact @if_congr _ _ _ (_) (_) _ _ _ _ Iff.rfl rfl rfl
  refine (law_of_same (same_map (same_each one) _)).trans ?_
  rw [← Subgaussian.pi_eq_each, Subgaussian.pi_map, Subgaussian.pi_eq_each, each_unif, PMF.map_comp]
  rfl
/-- The values that a batch draws, with the hidden summands as bits. -/
abbrev Raw := (Fin (B.lines r) → Fq) × (Fin r.attempts.length → Vec 6 Fq) × ((u : Use) → Fin (B.digits r u) → Fp) ×
  (Fin (most r) → Three B) × (Fin r.gates → Vec 6 Fq) × (Fin r.gates → Fin (6 * 256) → Fin 10 → Bit)
set_option synthInstance.maxSize 1024 in
instance : AddCommGroup (Raw B r) := inferInstance
instance : Fintype (Raw B r) := inferInstance
variable {B r}
def Raw.res (w : Raw B r) : Residues := ⟨spread 0 w.1, spread 0 w.2.1, fun u => spread 0 (w.2.2.1 u),
  spread 0 fun i : Fin (most r) => three B r i (w.2.2.2.1 i), spread 0 w.2.2.2.2.1, spread 0 fun g k => ten (w.2.2.2.2.2 g k)⟩
theorem mean_draw (φ : Residues → ℝ≥0∞) : mean (draw B r) φ = mean (unif (Raw B r)) fun w => φ w.res := by
  simp only [draw_eq, masks_eq, mean_bind, mean_pure, mean_map, mean_many_unif, mean_unif_prod]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun c => congrArg _ (funext fun d =>
    congrArg _ (funext fun e => ?_)))))
  exact (mean_unif_congr (Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => ten) _).symm
end ExactSeeds.SlotBatch.Prep.Proof
