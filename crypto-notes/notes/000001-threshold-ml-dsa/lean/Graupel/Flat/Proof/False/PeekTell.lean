import Graupel.Flat.Proof.False.PeekCode
/-! # Flat Graupel: the value v from the box -/
open Common.Hop
noncomputable section
namespace Graupel.Flat.Signer.Swap
open Classical Function Common Graupel.Proof.Games
open Graupel.Proof.Sign (Caps Held Cover Yields)
open Graupel.Proof.Hops
open scoped ENNReal
attribute [local irreducible] offsetPoint firstGood rankedPoints nonce exponentialNoise maskBits logRatio mask pickOf
variable (C : Caps) (real : Bool) (k : Holder) (g : (z : Inner) → z.Ans)

/-- The data of an attempt with no block and no pick. -/
def blank (d : Try) : Try := { d with block := 0, held := none }
theorem heldBy_eq (d : Try) (no c') (c : Pick) : heldBy k (blank d, no, nonce d.block d.k, c') c
    (modP4 (exponentialNoise d.block d.k), maskBits d.block d.k) = heldOf k d c := by
  unfold heldBy heldOf rejectionTest
  simp only [add_assoc, modP4_add]; rfl
theorem tells_eq {d : Try} {no : ℕ} {c : Option Pick} {w : Below} (h : w.1[no]? = some d.block)
    (ok : (no, d.k) ∉ w.2 ∧ w.2.length < C.tries) (held : d.held = c.map (heldOf k d)) (r : Report) (s)
    {F : Option (Fin P4 × Try) → ℝ≥0∞} {F' : Option (Fin P4 × Seen) × Below → ℝ≥0∞} (h0 : F none = F' (none, w))
    (h1 : ∀ v d' e', Like d' e'.1 → F (some (v, d')) = F' (some (v, e'), w.1, (no, d.k) :: w.2)) :
    avg (fixed g ((peeked C real k).tells d r s)) F =
      avg (under C real g w ((peeking C k).tells (blank d, no, nonce d.block d.k, c) r s)) F' := by
  by_cases n : r.Names d.gk
  · refine (congrArg (fun p => avg (fixed g p) F) (if_pos n)).trans
      (Eq.trans ?_ (congrArg (fun p => avg (under C real g w p) F') (if_pos n)).symm)
    rw [fixed_pure, avg_pure, held]
    cases c with
    | none => exact h0.trans (avg_pure ..).symm
    | some c =>
      refine Eq.trans ?_ (congrArg (avg · F') (under_ask ..)).symm
      rw [Core.avg_map]
      refine Eq.trans ?_ (congrArg (avg · _) (answers_whole C real h ok)).symm
      rw [avg_pure]
      simp only [Option.getD_some, Option.map_some, heldBy_eq]
      exact h1 _ _ _ ⟨rfl, rfl, _, rfl, _, rfl, fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
  · refine (congrArg (fun p => avg (fixed g p) F) (if_neg n)).trans
      (Eq.trans ?_ (congrArg (fun p => avg (under C real g w p) F') (if_neg n)).symm)
    refine Eq.trans ?_ (congrArg (avg · F') (yields_lift C real g w (yields_pick (fixed_read g s.1) _ _ _) _)).symm
    have like (a a' : Held) (e : Seen) (u : e.1 = blank d) :
        Like { d with report := r, held := some a } (e.told r a').2.1 :=
      ⟨rfl, by simp only [Seen.told, u, blank], _, rfl, _, rfl, fun y => (n y).elim⟩
    cases real with
    | true =>
      refine (congrArg (avg · F) (((Yields.each fun _ => fixed_read g s.1 _).bind
        (yields_picked (fixed_read g s.1) k _ _)) _)).trans ?_
      rw [fixed_pure, avg_pure]
      simp only [points, blank]
      cases pickOf (seen g s.1) fun j => seen g s.1 (rankedPoints k.A d.μ (unmasked k.wMatrix d.W r.key) j) with
      | none => exact h0.trans (avg_pure ..).symm
      | some c' =>
        refine Eq.trans ?_ (congrArg (avg · F') (under_ask ..)).symm
        rw [Core.avg_map]
        refine Eq.trans ?_ (congrArg (avg · _) (answers_shifted C true h ok _)).symm
        rw [Core.avg_map, if_pos rfl]
        refine Eq.trans ?_ (avg_pure ..).symm
        have e : modP4 (exponentialNoise d.block d.k + mask (maskBits d.block d.k) +
            (logRatio (nonce d.block d.k) c'.2 k.s k.Γ + 7661000000)) = (rejectionTest d.block d.k c'.2 k.s k.Γ).1 :=
          congrArg modP4 (by ring)
        exact (h1 _ _ _ (like _ _ (blank d, no, nonce d.block d.k, c) rfl)).trans
          (congrArg (fun v => F' (some (Seen.told _ r (c'.1, ⟨0, v, fun _ => false⟩, 0)), _)) e.symm)
    | false =>
      refine (congrArg (avg · F) (yields_pick (fixed_read g s.1) _ _ _ _)).trans ?_
      simp only [blank]
      cases pickOf (seen g s.1) fun j => seen g s.1 (rankedPoints k.A d.μ (unmasked k.wMatrix d.W r.key) j) with
      | none => exact (avg_pure ..).trans (h0.trans (avg_pure ..).symm)
      | some c' =>
        refine Eq.trans ?_ (congrArg (avg · F') (under_ask ..)).symm
        rw [Core.avg_map]
        refine Eq.trans ?_ (congrArg (avg · _) (answers_shifted C false h ok _)).symm
        rw [Core.avg_map, if_neg Bool.false_ne_true]
        exact (Core.avg_map ..).trans (congrArg _ (funext fun v => h1 _ _ _ (like _ _ _ rfl)))
end Graupel.Flat.Signer.Swap
