import MoulinMajority.Counted.Proof.Combined.LawChain
import MoulinMajority.Counted.Proof.Coordinator.LawStub
import MoulinMajority.Counted.Proof.Forgery.LawStub
open Common Cost MoulinMajority.Counted.Forgery MoulinMajority.OnBytes MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.Counted.Combined
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Quantum (Same)
open Common (Sends)
open Moulin.Proof.Box (X)
open MoulinMajority.OnBytes (End front)
open MoulinMajority.Counted.Cheaters (NoZ NoV top_inj lost' moves)
variable {G : Setup} (z : ℕ → Search G) (k : Kit G)

section
variable (e : NoZ → ℕ × Val)
theorem kemTop_inj : Injective (Sum.elim e kemAt) := top_inj e kemAt_inj
theorem keyTop_inj : Injective (Sum.elim e Forgery.keyAt) := top_inj e keyAt_inj
theorem sisTop_inj : Injective (Sum.elim e sisAt) := top_inj e sisAt_inj
variable (E : Library) (β π n M : ℕ) [L : Lends E G k β π]
include L
theorem kemTop_law (last : Approvals.LayerOutput G (End G) → State G → X Bool) (m : (u : NoZ ⊕ KemZ) → Val → Two NoV KemV u)
    (hm : ∀ u, m (.inr u) = kemOf u) (u : NoZ ⊕ KemZ) :
    (E.law (Sum.elim e kemAt u).1 (Sum.elim e kemAt u).2).map (m u) = (kemTop z k n M last).ν u := by
  rcases u with ((u | u) | u) | (((u | u) | u) | u) | u
  exacts [u.elim, u.elim, u.elim, u.elim, u.elim, hm _ ▸ Laws.piece_law k E β π u, hm _ ▸ Laws.fun_law k E β π u, u.elim]
theorem keyTop_law (κ : ℕ) (m : (u : NoZ ⊕ UpZ ⊕ Bytes) → Val → Two NoV (Two UpV fun _ => Out) u)
    (hm : ∀ u, m (.inr u) = keyRead u) (u : NoZ ⊕ UpZ ⊕ Bytes) :
    (E.law (Sum.elim e Forgery.keyAt u).1 (Sum.elim e Forgery.keyAt u).2).map (m u) = (keyTop z k n M κ).ν u := by
  rcases u with ((u | u) | u) | u
  exacts [u.elim, u.elim, u.elim, hm u ▸ keyAt_law k E β π (moves M) κ u]
theorem sisTop_law (κ : ℕ) (m : (u : NoZ ⊕ UpZ ⊕ Empty) → Val → Two NoV (Two UpV Nothing) u)
    (hm : ∀ u, m (.inr u) = sisOf u) (u : NoZ ⊕ UpZ ⊕ Empty) :
    (E.law (Sum.elim e sisAt u).1 (Sum.elim e sisAt u).2).map (m u) = (sisTop z k n M κ).ν u := by
  rcases u with ((u | u) | u) | u
  exacts [u.elim, u.elim, u.elim, hm u ▸ sisAt_law k E β π (moves M) κ u]
end

variable {k} (ok : k.Ok) {n M : ℕ} {A : Adversary G} (h : Common.Sends Call.isOra A M)
include ok h
theorem kemTop_same (level : ℕ) (i) (hi : ∀ j, (i j).length ≤ 4096) :
    Same ((ManyKeys.toMany k).run ((safe k false).run ((probed k level).run (OnBytes.front k n (combined z A)))) i)
      ((kemTop z k n M (lost' level)).run A i) := Chain.kem_same z ok h level i hi
theorem keyTop_same (κ : ℕ) (i) : Same ((toMLWE G.caps).run (inner z k n κ A) i) ((keyTop z k n M κ).run A i) :=
  Chain.key_same z ok h κ i
theorem sisTop_same (κ : ℕ) (i) : Same ((toSelfTarget G.caps).run (inner z k n κ A) i) ((sisTop z k n M κ).run A i) :=
  Chain.sis_same z ok h κ i
end MoulinMajority.Counted.Combined
