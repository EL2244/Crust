import MoulinMajority.Strong.Proof.Plan
import MoulinMajority.Proof.Reduction.DitherEval
import Moulin.Proof.Chain.DitherPoints
import Common.Tools.Verify
/-! # The verdicts at a fixed hash -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Function Shared.Games MoulinMajority.Reduction
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt Output Finds Stage verdict)
open Moulin.Proof.Chain (Cover one)
open Moulin.Proof.Chain.Dither (rd pickOf pickAt)
open Shared.Gauss (Key)
open Shared.Gauss.Core (muOf highOf)
open Common.Hop (val val_ask val_draw val_ret val_le_rel avg_le_avg chance_on comp_on fixed_bind fixed_map fixed_pure)
open scoped ENNReal
variable (C : Caps)

/-- The verifier accepts, and the point at which it reads H. -/
def okAt (H : Bytes → Out) (pk : PK) (m : Bytes) (σ : Sig) : Prop :=
  (size (centred σ.z) < 524288 - 196 ∧ σ.ct = take 48 (H (muOf H pk m ++ w1Encode (highOf H pk σ)))) ∧ KeyOnly.weight σ.h ≤ 55
def ptAt (H : Bytes → Out) (pk : PK) (m : Bytes) (σ : Sig) : Bytes := muOf H pk m ++ w1Encode (highOf H pk σ)
def cutAt (o : Many) : List Sig := o.2.take (C.opens + 1)
def marksAt (H : Bytes → Out) (pk : PK) (o : Many) : List (Sig × Bytes) := (cutAt C o).map fun σ => (σ, ptAt H pk o.1 σ)
section
variable {Z : Type} {V : Z → Type} {g : (z : Z) → V z}
theorem fixed_mapM {α β : Type} {f : α → Prog Z V β} {f' : α → β} (h : ∀ a, fixed g (f a) = .pure (f' a)) (l : List α) :
    fixed g (l.mapM f) = .pure (l.map f') := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, fixed_bind, h, ih, PMF.pure_bind, fixed_pure, List.map_cons]
variable {hash : Bytes → Prog Z V Out} {H : Bytes → Out} (e : ∀ y, fixed g (hash y) = .pure (H y))
include e
theorem fixed_mu (pk m) : fixed g (digest hash pk m) = .pure (muOf H pk m) := by
  simp only [digest, fixed_bind, e, PMF.pure_bind, fixed_pure]; rfl
theorem fixed_recompute (pk m σ) : fixed g (recompute hash pk m σ) = .pure (muOf H pk m, highOf H pk σ, sampleInBall (H σ.ct)) := by
  simp only [recompute, fixed_bind, fixed_mu e, e, PMF.pure_bind, fixed_pure]; rfl
theorem fixed_accepts (pk m σ) : fixed g (KeyOnly.accepts hash 55 pk m σ) = .pure (okAt H pk m σ) := by
  simp only [KeyOnly.accepts, verify, fixed_bind, fixed_recompute e, e, PMF.pure_bind, fixed_pure]; rfl
theorem fixed_outnumber (pk n o) : fixed g (outnumber hash pk n o) =
    .pure (decide ((∀ σ ∈ o.2, okAt H pk o.1 σ) ∧ o.2.Nodup ∧ n (muOf H pk o.1) < o.2.length)) := by
  simp only [outnumber, fixed_bind, fixed_mapM (fixed_accepts e pk o.1), fixed_mu e, PMF.pure_bind, fixed_pure, List.forall_mem_map]
end
theorem fixed_marked (g set pk o) : fixed g (marked C set pk o) = .pure (marksAt C (rd g set) pk o) :=
  fixed_mapM (fun σ => by rw [fixed_map, fixed_recompute (Chain.Dither.fixed_read g set), PMF.pure_map]; rfl) _
/-- All signatures of the cut list verify, and the list with its points meets E. -/
def check (set : Cover) (E : List (Sig × Bytes) → Prop) (pk : PK) (o : Many) : P Bool := do
  let ok ← (o.2.take (C.opens + 1)).mapM (KeyOnly.accepts (Chain.read set) 55 pk o.1)
  let l ← marked C set pk o
  pure (decide ((∀ v ∈ ok, v) ∧ E l))
def Checks (H : Bytes → Out) (E : List (Sig × Bytes) → Prop) (pk : PK) (o : Many) : Prop :=
  (∀ σ ∈ cutAt C o, okAt H pk o.1 σ) ∧ E (marksAt C H pk o)
theorem fixed_check (g set E pk o) : fixed g (check C set E pk o) = .pure (decide (Checks C (rd g set) E pk o)) := by
  simp only [check, fixed_bind, fixed_mapM (fixed_accepts (Chain.Dither.fixed_read g set) pk o.1), fixed_marked, PMF.pure_bind,
    fixed_pure, List.forall_mem_map, Checks, cutAt]
  congr
theorem fixed_someAt (g E o) (s : Chain.State) : fixed g (someAt C E o s) =
    .pure (decide (∃ n ∈ s.named, Checks C (rd g s.set) (∃ x ∈ ·, E x.2) (s.pk n.2) o)) := by
  unfold someAt
  rcases s.named with _ | n
  · simp
  · simp only [Option.elim, fixed_bind, fixed_mapM (fixed_accepts (Chain.Dither.fixed_read g s.set) _ o.1), fixed_marked, PMF.pure_bind,
      fixed_pure, List.forall_mem_map, Checks, cutAt, Option.mem_def, Option.some.injEq, exists_eq_left']
theorem pure_le {a : Bool} {x : ℝ≥0∞} (h : a = true → 1 ≤ x) : PMF.pure a true ≤ x := by
  cases a
  · exact (PMF.pure_apply_of_ne false true (by decide)).trans_le zero_le
  · exact (PMF.coe_le_one _ _).trans (h rfl)
theorem ind_le_of {E : Prop} {x : ℝ≥0∞} (h : E → 1 ≤ x) : ind E ≤ x := by
  by_cases e : E; exacts [(ind_pos e).trans_le (h e), (ind_neg e).trans_le zero_le]
theorem pure_true {E : Prop} [Decidable E] (h : E) : 1 ≤ PMF.pure (decide E) true := by rw [decide_eq_true h, PMF.pure_apply_self]

/-- A point off the list, or two responses at one point. -/
def Off (rel : List Bytes) (l : List (Sig × Bytes)) : Prop := ∃ x ∈ l, x.2 ∉ rel
def Twins (l : List (Sig × Bytes)) : Prop := ∃ x ∈ l, ∃ y ∈ l, x.2 = y.2 ∧ x.1.z ≠ y.1.z
theorem high_eq {H pk m σ σ'} (h : okAt H pk m σ) (h' : okAt H pk m σ') (e : ptAt H pk m σ = ptAt H pk m σ') :
    σ.ct = σ'.ct ∧ w1At pk σ (H σ.ct) = w1At pk σ' (H σ.ct) := by
  have ct : σ.ct = σ'.ct := h.1.2.trans ((congrArg (take 48 <| H ·) e).trans h'.1.2.symm)
  exact ⟨ct, (w1Encode_injective (List.append_cancel_left e)).trans (congrArg (w1At pk σ' <| H ·) ct.symm)⟩
/-- More signatures than released points of their μ: one lies off these points, or two share a point. -/
theorem pigeon {H pk} {o : Many} {rel : List Bytes} (ok : ∀ σ ∈ o.2, okAt H pk o.1 σ) (k : o.2.Nodup) {n : ℕ} (hn : n ≤ C.opens)
    (cnt : rel.countP (·.take 64 = muOf H pk o.1) ≤ n) (more : n < o.2.length) :
    Checks C H (Off rel) pk o ∨ Checks C H Twins pk o := by
  have ok' : ∀ σ ∈ cutAt C o, okAt H pk o.1 σ := fun σ h => ok σ (List.mem_of_mem_take h)
  by_contra c
  simp only [Checks, not_or, not_and, Off, Twins, marksAt, List.mem_map, not_exists, not_not] at c
  have inj : ∀ σ ∈ cutAt C o, ∀ σ' ∈ cutAt C o, ptAt H pk o.1 σ = ptAt H pk o.1 σ' → σ = σ' := fun σ h σ' h' e => by
    have z : σ.z = σ'.z := c.2 ok' _ ⟨σ, h, rfl⟩ _ ⟨σ', h', rfl⟩ e
    obtain ⟨ct, w⟩ := high_eq (ok' σ h) (ok' σ' h') e
    have := hints_eq z w
    cases σ; cases σ'; simp_all
  have sub : (cutAt C o).map (ptAt H pk o.1) ⊆ rel.filter (·.take 64 = muOf H pk o.1) := fun x hx => by
    obtain ⟨σ, h, rfl⟩ := List.mem_map.1 hx
    exact List.mem_filter.2 ⟨c.1 ok' _ ⟨σ, h, rfl⟩, decide_eq_true (List.take_left' (Shared.Gauss.Core.length_muOf ..))⟩
  have := (List.subperm_of_subset ((k.sublist (List.take_sublist ..)).map_on inj) sub).length_le
  rw [List.length_map, ← List.countP_eq_length_filter, cutAt, List.length_take] at this
  omega
end MoulinMajority.Strong
