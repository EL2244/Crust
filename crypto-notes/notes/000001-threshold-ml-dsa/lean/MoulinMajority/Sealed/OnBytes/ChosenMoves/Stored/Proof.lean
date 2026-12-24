import MoulinMajority.LateNames.Stored.Statement
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CoreNumbers
import MoulinMajority.LateNames.Stored.Proof
/-! # Torn shares -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
open Classical Function Common Common.Threshold Common.Hop Shared.Games Moulin Moulin.Proof
open MoulinMajority.Approvals (pubs)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.LateNames (fixed_torn torn_mono tornAt)
variable {G : Setup} {W : Wire G}

/-- Two stored sharings with one number and two public keys are torn. -/
theorem tears (l : Kept G) (A) : ∀ x ∈ l, (∃ y ∈ l, y.2.1.keyNo = x.2.1.keyNo ∧ (y.2.1.rho, y.2.1.t) ≠ (x.2.1.rho, x.2.1.t)) → l.Torn A :=
  fun x mx ⟨y, my, e, n⟩ => ⟨x, mx, fun ⟨_, u⟩ => n (Prod.ext (u y my e).1 ((u y my e).2.2.2.1.symm.trans (u x mx rfl).2.2.2.1))⟩
open Core.Numbers in
/-- The test does not read the numbers. -/
theorem torn_renumbered {K : KeyRel} (F : Fair K) {l l' : Kept G} (h : List.Forall₂ (Sr K) l l') : l.torn = l'.torn := by
  have seeds : l.map (·.2.1.rho) = l'.map (·.2.1.rho) := by
    induction h with
    | nil => rfl
    | cons v _ ih => rw [List.map_cons, List.map_cons, ih, (F.same _ _ v.2.1).2.1]
  have there {x} (m : x ∈ l) : ∃ x' ∈ l', Sr K x x' := by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem m; exact ⟨_, List.getElem_mem (h.length_eq ▸ hn), h.get hn _⟩
  have back {x'} (m : x' ∈ l') : ∃ x ∈ l, Sr K x x' := by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem m; exact ⟨_, List.getElem_mem (h.length_eq.symm ▸ hn), h.get _ hn⟩
  have fits {A k} {y y' : Party G × KeyInfo × Vals} (v : Sr K y y') : l.Fits A y.2.1 k ↔ l'.Fits A y'.2.1 k := by
    obtain ⟨e₀, -, e₂⟩ := F.same _ _ v.2.1
    unfold Kept.Fits; rw [e₀, e₂]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => exists_congr fun c => and_congr_right fun _ =>
      forall₂_congr fun j _ => forall_congr' fun x => imp_congr_left ⟨fun m => ?_, fun m => ?_⟩
    · obtain ⟨⟨j', k', x'⟩, m', a, b, c⟩ := there m
      cases a; cases c; cases (F.iff _ _ _ _ b v.2.1).1.1 rfl; exact m'
    · obtain ⟨⟨j', k', x'⟩, m', a, b, c⟩ := back m
      cases a; cases c; cases (F.iff _ _ _ _ b v.2.1).1.2 rfl; exact m'
  have one {A : Shared.Gauss.Key → Mat} {x x' : Party G × KeyInfo × Vals} (v : Sr K x x') : (∃ k, ∀ y ∈ l, y.2.1.keyNo = x.2.1.keyNo → y.2.1.rho = x.2.1.rho ∧ l.Fits (A x.2.1.rho) y.2.1 k) ↔
      ∃ k, ∀ y ∈ l', y.2.1.keyNo = x'.2.1.keyNo → y.2.1.rho = x'.2.1.rho ∧ l'.Fits (A x'.2.1.rho) y.2.1 k := by
    have e := (F.same _ _ v.2.1).2.1
    have both {k} {y y' : Party G × KeyInfo × Vals} (u : Sr K y y') : (y.2.1.keyNo = x.2.1.keyNo → y.2.1.rho = x.2.1.rho ∧ l.Fits (A x.2.1.rho) y.2.1 k) ↔
        (y'.2.1.keyNo = x'.2.1.keyNo → y'.2.1.rho = x'.2.1.rho ∧ l'.Fits (A x'.2.1.rho) y'.2.1 k) := by
      rw [(F.iff _ _ _ _ u.2.1 v.2.1).2, fits u, e, (F.same _ _ u.2.1).2.1]
    exact exists_congr fun k => ⟨fun a y' m => let ⟨y, my, u⟩ := back m; (both u).1 (a y my), fun a y m => let ⟨y', my, u⟩ := there m; (both u).2 (a y' my)⟩
  have all (A) : l.Torn A ↔ l'.Torn A :=
    ⟨fun ⟨x, m, n⟩ => let ⟨x', m', v⟩ := there m; ⟨x', m', mt (one v).2 n⟩, fun ⟨x', m', n⟩ => let ⟨x, m, v⟩ := back m'; ⟨x, m, mt (one v).1 n⟩⟩
  simp only [Kept.torn, seeds, all]
end MoulinMajority.Sealed.OnBytes.ChosenMoves
