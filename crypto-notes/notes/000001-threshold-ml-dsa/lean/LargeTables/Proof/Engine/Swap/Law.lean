import LargeTables.Proof.Engine.Shift.Defs

/-! The hidden values of all names at once: the pieces from uniform values, and products over names. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common LargeTables.Setting
open scoped ENNReal

/-- The part of a group element in a subgroup, for fixed representatives of the cosets. -/
def part {A : Type} [AddCommGroup A] (H : AddSubgroup A) (a : A) : H := (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := H) a).2
theorem mean_pi_map {ι : Type} [Fintype ι] {A B D : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (e : ∀ i, A i ≃ D i × B i) (φ : (∀ i, B i) → ℝ≥0∞) :
    mean (unif (∀ i, A i)) (fun a => φ fun i => (e i (a i)).2) = mean (unif (∀ i, B i)) φ := by
  let E : (∀ i, A i) ≃ (∀ i, D i) × ∀ i, B i := (Equiv.piCongrRight e).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have := mean_unif_congr E fun r => φ r.2
  rw [mean_unif_prod] at this
  simp only [mean_const] at this
  exact this
variable {G : Setting}
/-- The pieces that uniform values give. -/
def pick (P : G.Program) (r : G.Vals) : G.Vals := (fun ρ x => part (P.shape ρ x).domain (r.1 ρ x), r.2)
theorem pick_mem (P : G.Program) (r : G.Vals) (ρ x) : (pick P r).1 ρ x ∈ (P.shape ρ x).domain := (part _ _).2
theorem mean_pick (P : G.Program) (φ : G.Vals → ℝ≥0∞) : mean (unif G.Vals) (fun r => φ (pick P r)) = mean P.pieces φ := by
  simp only [Program.pieces, mean_bind', mean_pure', mean_unif_prod, pick]
  exact mean_pi_map (fun ρ => (Equiv.piCongrRight fun x => AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := (P.shape ρ x).domain)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)) fun m => mean (unif _) fun b => φ (fun ρ x => m ρ x, b)
/-- Factors that read one name each, with no name twice. -/
theorem mean_prod {K V : Type} [Fintype K] [Fintype V] [Nonempty V] (L : List (Option K × (V → ℝ≥0∞))) (nd : (L.filterMap (·.1)).Nodup)
    (const : ∀ a ∈ L, a.1 = none → ∀ v v', a.2 v = a.2 v') :
    mean (unif (K → V)) (fun r => (L.map fun a => a.2 (a.1.elim (Classical.arbitrary V) r)).prod) = (L.map fun a => mean (unif V) a.2).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨k, f⟩ := a
    simp only [List.map_cons, List.prod_cons]
    have c := fun a h => const a (List.mem_cons_of_mem _ h)
    cases k with
    | none =>
      rw [← ih (by simpa using nd) c, ← mean_mul]
      have : mean (unif V) f = f (Classical.arbitrary V) := (mean_congr _ fun v _ => const _ List.mem_cons_self rfl v _).trans (mean_const ..)
      rw [this]; rfl
    | some k =>
      simp only [List.filterMap_cons, List.nodup_cons] at nd
      rw [← ih nd.2 c]
      let R (r : K → V) := (L.map fun a => a.2 (a.1.elim (Classical.arbitrary V) r)).prod
      have free (r v) : R (update r k v) = R r := congrArg List.prod (List.map_congr_left fun a ha => by
        obtain ⟨_ | k', f'⟩ := a
        · rfl
        · have : k' ≠ k := fun e => nd.1 (List.mem_filterMap.2 ⟨_, ha, by simp [e]⟩)
          simp [update_of_ne this])
      let E : (K → V) × V ≃ (K → V) × V := Function.Involutive.toPerm (fun x => (update x.1 k x.2, x.1 k)) fun x => by simp
      have := mean_unif_equiv E fun x => f x.2 * R x.1
      have e (x : (K → V) × V) : f (E x).2 * R (E x).1 = f (x.1 k) * R x.1 := congrArg (f (x.1 k) * ·) (free ..)
      simp only [e, mean_unif_prod, mean_const, mean_mul_const] at this
      exact this.trans (mean_mul ..)
end LargeTables.Engine.Swap
