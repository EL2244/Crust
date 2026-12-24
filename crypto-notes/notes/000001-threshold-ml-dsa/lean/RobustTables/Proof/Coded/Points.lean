import RobustTables.Proof.Coded.Plan

/-! # Accounts on finite data: the points of an answer -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal)
open RobustTools (Checks Accounting holding only veil Mask Quad Claim)
open Common.Negacyclic (mul conj)
namespace Coded.Sworn
open Firm Firm.Ledger
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
/-- The masks of a hand, from the pieces under its label. -/
theorem masked_both (K : Y.Streams C) (w : (Y.accounting C).Masks) (j : p.Party) (st : Y.Dg) (S : Y.Statement) (g : p.Party)
    (h : (c : Ring) → X.WireOf c → Y.carrier c) (c : Ring) :
    Accounting.masked w j st S g (withKnown K j st S g h) c = (h c, maskAt (G := Y.accounting C) (holding p.f C)ᶜ (K.1 j st) (S c).small g c +
      maskAt (G := Y.accounting C) (holding p.f C) (w j st) (S c).small g c) := by
  refine Prod.ext rfl (funext fun a => ?_)
  cases a <;> exact congrArg₂ (· + ·) (zero_add _) rfl
theorem mem_labels {s : Brief Y C} {c : Ring} {x} (h : x ∈ s.more c) : (x.2.1, x.2.2.1) ∈ s.labels :=
  List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, by cases c <;> simp, List.mem_map_of_mem h⟩)
theorem sum_carried {α K : Type} [CommRing K] (P : Prop) (z : α) (l : List (K × α)) (g g' : α → K) (h : ∀ x ∈ l, g x.2 = g' x.2) :
    (((if P then [] else [(0, z)]) ++ l).map fun x : K × α => x.1 * g x.2).sum = (l.map fun x => x.1 * g' x.2).sum := by
  have e : (l.map fun x => x.1 * g' x.2) = l.map fun x => x.1 * g x.2 := List.map_congr_left fun x hx => by rw [h x hx]
  rw [e]
  split_ifs <;> simp

theorem points_of (steps : CodedSteps) : Points := by
  intro p X _ Y _ C C' s K W sm w k v h
  funext g c
  have e := h _ List.mem_cons_self
  unfold Summary.points Brief.points
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl) rfl
  · refine ((steps (Y.accounting C).toChecks X.WireOf (fun _ => id) s.claim s.talk
      (Accounting.masked w s.prover s.st s.claim.read g (withKnown K s.prover s.st s.claim.read g (W.hand C' Y.away Y.toWords g)))).1 c).trans ?_
    have b := masked_both K w s.prover s.st s.claim.read g (W.hand C' Y.away Y.toWords g) c
    rw [← e.1, ← e.2] at b
    exact congrArg (delta (G := (Y.accounting C).toChecks) s.claim s.talk c) b
  · refine sum_carried (K := Y.carrier c) s.Plain _ (s.more c)
      (fun x => (Accounting.masked w x.1 x.2.1 (fun c => Ledger.plain c []) g (withKnown K x.1 x.2.1 (fun c => Ledger.plain c []) g 0) c).2 x.2.2)
      (fun x => (maskAt (G := Y.accounting C) (holding p.f C)ᶜ (k (x.1, x.2.1)) 0 g c + maskAt (G := Y.accounting C) (holding p.f C) (v (x.1, x.2.1)) 0 g c) x.2.2)
      fun x hx => ?_
    have e := h _ (mem_labels hx)
    have b := masked_both K w x.2.1 x.2.2.1 (fun c => Ledger.plain c []) g 0 c
    rw [← e.1, ← e.2] at b
    exact congrArg (·.2 x.2.2.2) b
end Coded.Sworn
end RobustTables
