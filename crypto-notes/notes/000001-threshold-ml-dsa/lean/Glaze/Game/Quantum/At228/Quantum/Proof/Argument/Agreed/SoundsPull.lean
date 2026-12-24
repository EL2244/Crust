import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Tools
import Glaze.Game.Quantum.Proof.Argument.Agreed.SoundsPull
/-! # The board rarely differs: what an extraction finds in a database that fits -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds notes upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (short)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Agree
export Glaze.Game.Quantum.Argument.Agree (Walks short_fin walks_bind walks_call walks_each walks_map walks_pure walks_via)
end Glaze.Game.At228.Quantum.Argument.Agree
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
open _root_.Quantum.Extract (Plan)
variable {Γ : Setting} {α δ : Type} {V : Trail Γ} {D : DB (Cell Γ) Dig} {γ : Tables Γ}

theorem mark_key {c c' : Cell Γ} {y y' : Dig} (e : mark c y = mark c' y') : narrow y = narrow y' := by
  rcases c with c | c | c | c | c <;> rcases c' with c' | c' | c' | c' | c' <;> simp only [mark, reduceCtorEq] at e
  · exact (Tag.leaf.inj e).2.2
  · exact (Tag.entries.inj e).2.2
  · exact Tag.node.inj e
  · exact (Tag.block.inj e).2
  · exact congrArg narrow (Tag.tree.inj e)
/-- An entry that was read is the one that an extraction finds. -/
theorem Trail.Fits.first_eq (h : V.Fits D γ) {c y} (k : V (.hash c) y) : first mark (mark c y) D = some c := by
  have : (univ.filter fun c' => ∃ y', D c' = some y' ∧ mark c' y' = mark c y) = {c} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, y, h.hash _ _ k, rfl⟩, fun c' m => ?_⟩
    obtain ⟨y', a, e⟩ := (mem_filter.1 m).2
    exact h.once _ _ _ _ a (h.hash _ _ k) (mark_key e)
  unfold first
  exact (congrArg Finset.min (by convert this)).trans min_singleton
/-- The answers of the database to extractions. -/
def Finds (D : DB (Cell Γ) Dig) (τ : Tag Γ) (a : Option (Cell Γ)) : Prop := a = first mark τ D
theorem Trail.Fits.plan (h : V.Fits D γ) {p : Plan (Cell Γ) (Tag Γ) α} {a} (k : Walks V.deep p.code a) : Walks (Finds D) p a :=
  ((walks_via ..).1 k).mono fun τ a w => h.got τ a ((walks_call ..).1 w)
theorem walks_find (τ : Tag Γ) (a) : Walks (Finds D) (call (R := fun _ => Option (Cell Γ)) τ) a ↔ a = first mark τ D := walks_call ..

theorem Trail.Fits.descend (h : V.Fits D γ) {d p x z o} (l : Leads (Stored V) d p x z) (k : Walks (Finds D) (descend d p z) o) : o = some x := by
  induction d generalizing p z with
  | zero => exact (show o = some z from k).trans (congrArg some l.2.symm)
  | succ d ih =>
    obtain ⟨a, b, s, l⟩ := l
    rw [Quantum.descend, walks_bind] at k
    obtain ⟨c, e, k⟩ := k
    obtain rfl : c = some (.inr (.inr (.inr (.inr (a, b))))) := ((walks_find ..).1 e).trans (h.first_eq s)
    by_cases c : p < 2 ^ d <;> simp only [c, if_true, if_false] at l k <;> exact ih l k
theorem unfold_eq {tag : δ → Tag Γ} {kids d x ds} (k : Walks (Finds D) (unfold tag kids d x) ds) (p : ℕ) :
    ds p = HashTree.walk (fun x => (first mark (tag x) D).bind kids) d p x := by
  induction d generalizing p x ds with
  | zero => rw [show ds = fun _ => some x from k]; rfl
  | succ d ih =>
    rw [Quantum.unfold, walks_bind] at k
    obtain ⟨c, e, k⟩ := k
    obtain rfl := (walks_find ..).1 e
    rw [HashTree.walk]
    generalize (first mark (tag x) D).bind kids = o at k
    obtain _ | y := o
    · rw [show ds = fun _ => none from k]; rfl
    · simp only [walks_bind, walks_pure] at k
      obtain ⟨l, hl, r, hr, rfl⟩ := k
      simp only [Option.bind_eq_bind, Option.bind_some, ih hl, ih hr]
theorem Trail.Fits.walk (h : V.Fits D γ) {kids : Cell Γ → Option (Dig × Dig)} (hk : ∀ z, kids (.inr (.inr (.inl z))) = some z) {d p x z}
    (l : Leads (Nodes V) d p x z) : HashTree.walk (fun x => (first mark (.node x) D).bind kids) d p z = some x := by
  induction d generalizing p z with
  | zero => exact congrArg some l.2.symm
  | succ d ih =>
    obtain ⟨a, b, ⟨y, s, rfl⟩, l⟩ := l
    rw [HashTree.walk, show first mark (.node (narrow y)) D = _ from h.first_eq s]
    by_cases c : p < 2 ^ d <;> simp only [c, if_true, if_false, Option.bind_eq_bind, Option.bind_some, hk] at l ⊢ <;> exact ih l
/-- A leaf that leads to the root stands among the leaves of the database. -/
theorem Trail.Fits.leaf (h : V.Fits D γ) {b : Name Γ} {a root p x salt y} (e : short b = some a) (k : V (.hash (.inl (a, p, x, salt))) y)
    (l : Leads (Nodes V) 13 p (narrow y) root) : leavesAt D b root p = some x := by
  unfold leavesAt
  rw [e]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [h.walk (fun _ => rfl) l, Option.bind_some, show first mark (.leaf a p (narrow y)) D = _ from h.first_eq k]

attribute [local irreducible] each Quantum.unfold Quantum.descend HashTree.walk
variable {r : Root Γ} {B : ℕ} {b : Fin (2 ^ 16)} {y : Behind Γ}
theorem Trail.Fits.measure_block (h : V.Fits D γ) (k : Walks (Finds D) (measure r B b) y) {d root t u}
    (l : Leads (Stored V) (depth Γ B) b d r.2.2) (s : V (.hash (.inr (.inr (.inr (.inl ((r.1, r.2.1, b), root, t)))))) u)
    (e : narrow u = narrow d) : y.1 = some ((root, t), leavesAt D (r.1, r.2.1, b) root) := by
  simp only [measure, walks_bind, walks_pure] at k
  obtain ⟨block, ⟨o, k₁, k⟩, leaves, -, rfl⟩ := k
  obtain rfl := h.descend l k₁
  simp only [walks_bind] at k
  obtain ⟨c, k₂, k⟩ := k
  have found : first mark (.block (r.1, r.2.1, b) (narrow u)) D = _ := h.first_eq s
  obtain rfl := ((walks_find ..).1 k₂).trans (e ▸ found)
  simp only [walks_bind, walks_pure, walks_each] at k
  obtain ⟨ds, k₃, xs, k₄, rfl⟩ := k
  refine congrArg (fun xs => some ((root, t), xs)) (funext fun p => ?_)
  have k := k₄ p
  unfold leavesAt
  rw [short_fin]
  simp only [Option.bind_eq_bind, Option.bind_some]
  erw [← unfold_eq k₃ p]
  generalize ds p = o at k
  obtain _ | d := o
  · exact k
  · simp only [Option.elim_some, walks_map, walks_find, exists_eq_left] at k
    exact k
theorem Trail.Fits.measure_leaf (h : V.Fits D γ) (k : Walks (Finds D) (measure r B b) y) {n x salt u}
    (l : Leads (Stored V) (depth Γ B) (B + (b * Γ.ρ.K + n.val)) (widen (narrow u)) r.2.2)
    (s : V (.hash (.inr (.inl ((r.1, r.2.1, b), n, x, salt)))) u) : y.2 n = some x := by
  simp only [measure, walks_bind, walks_pure, walks_each] at k
  obtain ⟨block, -, leaves, k, rfl⟩ := k
  obtain ⟨o, k₁, k⟩ := k n
  obtain rfl := h.descend l k₁
  simp only [At228.Argument.narrow_widen, if_true, walks_map, walks_find, exists_eq_left] at k
  rw [show first mark (.entries (r.1, r.2.1, b) n (narrow u)) D = _ from h.first_eq s] at k
  exact k
theorem columns_rows (t : At228.Test) (xs : Leaves') (w : Fin 22 → Rows) : columns t xs w = (rowsIn t xs w).map colsOf := by
  unfold columns rowsIn passes; dsimp only; generalize anyOf _ = o; cases o <;> rfl

end Glaze.Game.At228.Quantum.Argument.Agree
