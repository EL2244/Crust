import Gyre.Async.Proof.Count.Map
import Gyre.Async.Proof.Signing.LuckAgree
import Gyre.Async.Proof.Signing.LuckArgs
import Gyre.Async.Proof.Signing.LuckCore
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join
open Common (mean ind mean_le mean_comm mean_const mean_unif_congr mean_unif_prod)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

structure Cls (L : Type) [Field L] [Algebra Fq L] where
  call : Place (V L) → Prop
  pre : Place (V L) → List (Place (V L))
  top : Ctx Fq (V L) ℕ → Reads L → Option (Place (V L))
  bad : Tb L → Place (V L) → Set (V L)
  Rd : (Place (V L) → Prop) → State ℕ (V L) → Prop
  ev : Ctx Fq (V L) ℕ → State ℕ (V L) → Prop
  named : State ℕ (V L) → List (Place (V L))
variable (C : Cls L)
def Cls.list (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (a : Act ℕ (V L)) : List (Place (V L)) :=
  (C.top c (readsOf c σ a)).elim [] (upto C.pre)
def IsChain : Place (V L) → Prop | .deal .. | .kings _ | .check .. => True | _ => False
variable {τ τ' : Tb L}
theorem off_chain {cls : Place (V L) → Prop} (hc : ∀ y, cls y → IsChain y) (h : OffBy cls τ τ') {y} (hy : ¬ IsChain y) :
    τ' y = τ y := h y fun e => hy (hc y e)
theorem keys_congr (h : ∀ y, ¬ IsChain y → τ' y = τ y) : keys τ' = keys τ := by
  funext s b i
  simp only [keys, h (.key ..) id]
theorem resolve_congr (h : ∀ y, ¬ IsChain y → τ' y = τ y) (o σ a) : resolve τ' o σ a = resolve τ o σ a := by
  unfold resolve
  simp only [keys_congr h]
section Means
variable {X Y : Type} [Fintype Y] [Nonempty Y] [Zero Y]
theorem table_update (S : Finset X) (f : S → Y) (i : S) (a : Y) : table S (update f i a) = update (table S f) i.1 a := by
  funext x
  by_cases e : x = i.1
  · subst e
    simp [table]
  · rw [update_of_ne e]
    unfold table
    split_ifs with h
    · exact update_of_ne (fun e' => e (congrArg Subtype.val e')) ..
    · rfl
theorem mean_anew (S : Finset X) (l : List X) (hl : ∀ x ∈ l, x ∈ S) (g : (X → Y) → ℝ≥0∞) :
    mean (unif (S → Y)) (fun f => g (table S f)) = mean (unif (S → Y)) fun f => mean (anew (table S f) l) g := by
  induction l generalizing g with
  | nil => simp [anew]
  | cons x l ih =>
    simp only [mean_over_cons]
    rw [← ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), mean_comm, Count.unif_eq_prodDist,
      Count.mean_prodDist_update _ ⟨x, hl x List.mem_cons_self⟩]
    simp only [table_update]
theorem mean_restrict {S S' : Finset X} (h : S ⊆ S') (g : (S → Y) → ℝ≥0∞) :
    mean (unif (S' → Y)) (fun f => g fun x => f ⟨x, h x.2⟩) = mean (unif (S → Y)) g := by
  let e : {x : S' // x.1 ∈ S} ≃ S := ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, h x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← mean_unif_congr (e.arrowCongr (.refl Y)) g, ← mean_const (unif ({x : S' // x.1 ∈ S} → Y)) (mean _ _)]
  have := mean_unif_congr (Equiv.piEquivPiSubtypeProd (fun x : S' => x.1 ∈ S) fun _ => Y)
    fun z => g (e.arrowCongr (.refl Y) z.1)
  rw [mean_unif_prod] at this
  simp only [mean_const] at this ⊢
  exact this
end Means

end Gyre.Async.Base.Luck
