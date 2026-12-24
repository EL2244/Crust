import Graupel.Proof.Resharing.SigRel
import Graupel.Proof.Top.MirLastTests
/-! # Graupel across resharing: what the last step below tests, from what the ideal game tests -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open Graupel.Mirror hiding Ground seat Frame Takes task_of_seat Low Floor
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
namespace Base
variable {G : Base F T N C} {l : Seen E}

/-! ## Two inputs below with one hash are equal -/
/-- The forms of the inputs that the name of a pad hashes. -/
inductive Formed (G : Base F T N C) (l : Seen E) : Wide.HashIn (setup E T N C) → Prop
  | task (h t) : Formed G l (.task (G.taskOf h t))
  | sid (h t L coin) : .task h t ∈ l → Formed G l ((G.batchOf h t L coin).sidIn (links F T N C))
  | rid (h t L coin) : .task h t ∈ l → lift F ((G.batchOf h t L coin).sidIn (links F T N C)) ∈ l →
      Formed G l ((G.batchOf h t L coin).ridIn (links F T N C))
  | ready (d x) : Formed G l (.ready d x)
  | wave (d I μ) : Formed G l (.request d I μ)
  | seeds (d x) : Formed G l (.seeds d x)
  | told (d x) : Formed G l (.told d x)
  | cts (ct) : Formed G l (.cts [ct])
  | half (c) : Formed G l (.half c)
  | halves (d h) : Formed G l (.halves d h)
theorem Fit.formed {x} (h : G.Fit l x) : ∀ a ∈ x.hashed (links F T N C), G.Formed l a := by
  obtain ⟨⟨k, t, L, coin, e⟩, listed⟩ := h
  have task : HashInput.task k t ∈ l := by
    have := listed _ List.mem_cons_self
    rw [e] at this; exact this
  have sid := listed _ (List.mem_cons_of_mem _ List.mem_cons_self)
  intro a m
  rcases List.mem_cons.1 m with rfl | m
  · rw [e]; exact .task k t
  rcases List.mem_cons.1 m with rfl | m
  · rw [e]; exact .sid k t L coin task
  rcases List.mem_cons.1 m with rfl | m
  · rw [e] at sid ⊢; exact .rid k t L coin task sid
  cases x <;> simp only [Wide.Content.chain, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at m
  case lock => rcases m with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, -, rfl⟩ <;> constructor
  all_goals rcases m with rfl | rfl | rfl | rfl | rfl <;> constructor
theorem batch_inj (apart : Apart F l) {h h' t t' L L' coin coin'} (a : .task h t ∈ l) (b : .task h' t' ∈ l)
    (e : lift F ((G.batchOf h t L coin).sidIn (links F T N C)) = lift F ((G.batchOf h' t' L' coin').sidIn (links F T N C))) :
    G.batchOf h t L coin = G.batchOf h' t' L' coin' := by
  obtain ⟨e1, e2, e3⟩ := HashInput.batch.inj e
  obtain ⟨rfl, rfl⟩ : h = h' ∧ t = t' := HashInput.task.inj (apart _ a _ b e1)
  obtain rfl : L = L' := e2
  obtain rfl : coin = coin' := e3
  rfl
theorem Formed.inj (apart : Apart F l) {a b} (x : G.Formed l a) (y : G.Formed l b) (e : lift F a = lift F b) : a = b := by
  cases x <;> cases y <;> first | (cases e <;> rfl) | skip
  · rename_i h t h' t'
    obtain ⟨rfl, rfl⟩ : h = h' ∧ t = t' := HashInput.task.inj e
    rfl
  · rename_i u _ _ _ _ v
    rw [batch_inj apart u v e]
  · rename_i u u' _ _ _ _ v v'
    rw [batch_inj apart u v (apart _ u' _ v' (HashInput.blocks.inj e).1)]
theorem no_clash (apart : Apart F l) {x y} (a : G.Fit l x) (b : G.Fit l y) : ¬ Wide.Clash (links F T N C) x y := by
  rintro ⟨u, m, v, m', ne, e⟩
  have f := a.formed u m; have f' := b.formed v m'
  rw [hash_lift u, hash_lift v] at e
  exact ne (f.inj apart f' (apart _ (a.2 u m) _ (b.2 v m') e))

/-! ## The cap on attempts -/
/-- The attempts that were opened below are no more than those of a set that names each by its batch. -/
theorem opened_le (apart : Apart F l) {log : List (Party × Wide.Content (setup E T N C))} {A : Set (Digest × Attempt)}
    (h : ∀ e ∈ log, lift F (e.2.ridIn (links F T N C)) ∈ l ∧ ∀ a ∈ e.2.tries, (e.2.rid (links F T N C), a) ∈ A) :
    (Wide.opened (links F T N C) log).ncard ≤ A.ncard := by
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_image_le (f := Prod.map (sidOf F l) id) (Set.toFinite _))
  rintro ⟨s, a⟩ ⟨e, m, rfl, mem⟩
  exact ⟨(e.2.rid (links F T N C), a), (h e m).2 a mem, congrArg (·, a) (Graupel.Mirror.Ground.sidOf_eq apart (h e m).1)⟩
end Base
end Graupel.Reshare.Mirror
