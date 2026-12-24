import Sylvanite.Spec.Lemmas.Math.Quantum.ChainLinkMore
import Sylvanite.Spec.Lemmas.Math.Quantum.ClosureMore
/-! One superposition query to the proof system's oracle from three to the linked oracle. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite

namespace Quantum.Query
variable {Q : Type} {R : Q → Type} {M : Reg Q} (q : Query R M)

theorem keeps_inv (H w) : q.at' ((q.σ H).symm w) = q.at' w := by
  rw [← q.keeps H, Equiv.apply_symm_apply]

/-- The query on the basis states whose input satisfies `p`, and the identity on the others. -/
def onB (p : Option Q → Bool) (H : ∀ q, R q) : Equiv.Perm M.W where
  toFun w := if p (q.at' w) then q.σ H w else w
  invFun w := if p (q.at' w) then (q.σ H).symm w else w
  left_inv w := by by_cases h : p (q.at' w) <;> simp [h, q.keeps]
  right_inv w := by by_cases h : p (q.at' w) <;> simp [h, q.keeps_inv]

theorem onB_apply (p H w) : q.onB p H w = if p (q.at' w) then q.σ H w else w := rfl

theorem at_onB (p H w) : q.at' (q.onB p H w) = q.at' w := by
  rw [onB_apply]; split_ifs <;> simp [q.keeps]

theorem onB_reads (p) {H H' w} (h : p (q.at' w) → ∀ c, q.at' w = some c → H c = H' c) :
    q.onB p H w = q.onB p H' w := by
  rw [onB_apply, onB_apply]; split_ifs with e
  · exact q.reads _ _ _ (h e)
  · rfl

end Quantum.Query

namespace Nizk
open Quantum
variable {St Msg Leaf X D Lk : Type} [Fintype Lk] [DecidableEq Lk] [Inhabited Lk]
  [DecidableEq (QL St Msg Leaf D Lk)]

/-- The oracle that the linked oracle `H` shows under the link `k`. -/
def under (H : ∀ q, AL St Msg Leaf D X Lk q) (k : Lk) : ∀ q, Ans St Msg Leaf D X q
  | .inl h => H (.inl (h.lift k))
  | .inr x => (H (.inr x)).1

/-- The challenge class whose link an input needs. -/
def needs : Option (Q St Msg Leaf D) → Option (XQ D)
  | some (.inl (.absorb i h _)) => some (.chal i h)
  | _ => none

/-- The oracle that the linked oracle shows. -/
def shown (H : ∀ q, AL St Msg Leaf D X Lk q) (q : Q St Msg Leaf D) : Ans St Msg Leaf D X q :=
  under H ((needs (some q)).elim default fun c => (H (.inr c)).2) q

def isHash : Option (Q St Msg Leaf D) → Bool
  | some (.inl _) => true
  | _ => false

variable (Lk) in
/-- The register with a place for one link. -/
@[reducible] noncomputable def linkReg (M : Reg (Q St Msg Leaf D)) : Reg (QL St Msg Leaf D Lk) where
  W := M.W × Option Lk
  D := M.D.biUnion fun
    | .inl h => Finset.univ.image (fun k => .inl (h.lift k)) ∪
        ((needs (some (.inl h))).map Sum.inr).toFinset
    | .inr x => {.inr x}
  init := ⟨fun b => if b.2 = none then M.init.1 b.1 else 0, by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) M.init.2
    rw [Finset.sum_eq_single none] <;> simp +contextual⟩

variable {M : Reg (Q St Msg Leaf D)} (q : Query (Ans St Msg Leaf D X) M)

/-- Writes or erases the link that the input of the basis state needs. -/
def toggle (H : ∀ q, AL St Msg Leaf D X Lk q) : Equiv.Perm (M.W × Option Lk) :=
  Equiv.prodShear (Equiv.refl _) fun w =>
    (needs (q.at' w)).elim (Equiv.refl _) fun c => Equiv.swap none (some (H (.inr c)).2)

theorem needs_dom {w c} (h : needs (q.at' w) = some c) : Sum.inr c ∈ (linkReg Lk M).D := by
  cases e : q.at' w with
  | none => simp [e, needs] at h
  | some x =>
    refine Finset.mem_biUnion.2 ⟨x, q.dom _ _ e, ?_⟩
    rw [e] at h
    cases x with
    | inl y => simp [h]
    | inr y => simp [needs] at h

/-- Step 3: erase the link. -/
def step₃ : Query (AL St Msg Leaf D X Lk) (linkReg Lk M) where
  at' b := (needs (q.at' b.1)).map .inr
  σ := toggle q
  dom b c h := by obtain ⟨c, h', rfl⟩ := Option.map_eq_some_iff.1 h; exact needs_dom q h'
  reads H H' b h := by
    cases e : needs (q.at' b.1) with
    | none => simp [toggle, e]
    | some c => simp [toggle, e, h (.inr c) (by simp [e])]
  keeps H b := rfl

/-- Step 1: write the link, or answer a stream query. -/
def step₁ : Query (AL St Msg Leaf D X Lk) (linkReg Lk M) where
  at' b := match q.at' b.1 with
    | some (.inr x) => some (.inr x)
    | o => (needs o).map .inr
  σ H := (toggle q H).trans ((q.onB (!isHash ·) (under H default)).prodCongr (Equiv.refl _))
  dom b c h := by
    split at h
    · rename_i x e
      cases h
      exact Finset.mem_biUnion.2 ⟨_, q.dom _ _ e, by simp⟩
    · obtain ⟨c, h', rfl⟩ := Option.map_eq_some_iff.1 h; exact needs_dom q h'
  reads H H' b h := by
    refine Prod.ext (q.onB_reads _ fun hp c (e : q.at' b.1 = _) => ?_) ?_
    · cases c with
      | inl y => simp [e, isHash] at hp
      | inr y => exact congrArg Prod.fst (h (.inr y) (by simp [e]))
    · cases e : needs (q.at' b.1) with
      | none => simp [toggle, e]
      | some c =>
        have : H (.inr c) = H' (.inr c) := h _ (by
          split
          · rename_i e'; simp [e', needs] at e
          · simp [e])
        simp [toggle, e, this]
  keeps H b := by simp [toggle, q.at_onB]

/-- Step 2: answer a hash query under the link. -/
def step₂ : Query (AL St Msg Leaf D X Lk) (linkReg Lk M) where
  at' b := match q.at' b.1 with
    | some (.inl h) => some (.inl (h.lift (b.2.getD default)))
    | _ => none
  σ H := (Equiv.prodComm _ _).trans ((Equiv.prodShear (Equiv.refl _) fun l : Option Lk =>
    q.onB isHash (under H (l.getD default))).trans (Equiv.prodComm _ _))
  dom b c h := by
    split at h
    · rename_i x e
      cases h
      exact Finset.mem_biUnion.2 ⟨_, q.dom _ _ e, by simp⟩
    · cases h
  reads H H' b h := by
    refine Prod.ext (q.onB_reads _ fun hp c (e : q.at' b.1 = _) => ?_) rfl
    cases c with
    | inl y => exact h _ (by simp [e])
    | inr y => simp [e, isHash] at hp
  keeps H b := by simp [q.at_onB]

theorem steps (H : ∀ q, AL St Msg Leaf D X Lk q) (w : M.W) :
    (step₃ q).σ H ((step₂ q).σ H ((step₁ q).σ H (w, none))) = (q.σ (shown H) w, none) := by
  have hr : ∀ k, (∀ c, q.at' w = some c → under H k c = shown H c) →
      q.σ (under H k) w = q.σ (shown H) w := fun k h => q.reads _ _ _ h
  rcases e : q.at' w with _ | (_ | _ | ⟨i, h, m⟩ | _ | _) | x <;>
    simp [step₁, step₂, step₃, toggle, Query.onB_apply, q.keeps, e, needs, isHash] <;>
    (apply hr; simp [e, shown, needs, under, HQ.lift])

theorem val_linkQ (H : ∀ q, AL St Msg Leaf D X Lk q) (c : Q St Msg Leaf D) :
    (linkQ c).eval H = PMF.pure (shown H c) := by
  rcases c with (_ | _ | ⟨i, h, m⟩ | _ | _) | x <;>
    simp [linkQ, Oracle.link, romOracle, shown, needs, under, HQ.lift, PMF.pure_map]

end Nizk
end Sylvanite
