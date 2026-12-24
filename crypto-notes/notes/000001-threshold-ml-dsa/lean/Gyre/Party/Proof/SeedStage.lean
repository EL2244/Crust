import Gyre.Party.Proof.SeedSwap
import Gyre.Party.Proof.SeedDefs
/-! # The places of a move come in stages -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Drawn
variable {J P V : Type}

/-- The places read three slots: `a`, whose place is fixed, and `b` and `c`, whose places read `a` alone. -/
structure Stages (q : (J → V) → J → Option P) (a b : Bool → J) (c : J) : Prop where
  all : ∀ d d', (∀ u, d (a u) = d' (a u)) → (∀ u, d (b u) = d' (b u)) → d c = d' c → q d = q d'
  first : ∀ d d' u, q d (a u) = q d' (a u)
  second : ∀ d d', (∀ u, d (a u) = d' (a u)) → (∀ u, q d (b u) = q d' (b u)) ∧ q d c = q d' c
def rd (q : (J → V) → J → Option P) (s : P → V) (e d : J → V) : J → V := fun j => (q d j).elim (e j) s
theorem stages_staged {q : (J → V) → J → Option P} {a b : Bool → J} {c : J} (h : Stages q a b c) :
    Staged q fun s e => rd q s e (rd q s e (rd q s e e)) := by
  have ra (s e d d') (u) : rd q s e d (a u) = rd q s e d' (a u) := by simp only [rd, h.first d d']
  have rbc (s e d d') (x : ∀ u, d (a u) = d' (a u)) : (∀ u, rd q s e d (b u) = rd q s e d' (b u)) ∧ rd q s e d c = rd q s e d' c := by
    simp only [rd, (h.second d d' x).1, (h.second d d' x).2, and_self, implies_true]
  refine ⟨fun s e j => ?_, fun s e d d' f f' => ?_⟩
  · have e1 := ra s e (rd q s e e) (rd q s e (rd q s e e))
    have e2 := rbc s e (rd q s e e) (rd q s e (rd q s e e)) (ra s e e (rd q s e e))
    show _ = (q (rd q s e (rd q s e (rd q s e e))) j).elim (e j) s
    rw [← h.all _ _ e1 e2.1 e2.2]; rfl
  · have fa (u) : d (a u) = d' (a u) := by rw [f _, f' _, h.first d d']
    have fb := h.second d d' fa
    have fbc : (∀ u, d (b u) = d' (b u)) ∧ d c = d' c := ⟨fun u => by rw [f _, f' _, fb.1], by rw [f c, f' c, fb.2]⟩
    funext j; rw [f j, f' j, h.all d d' fa fbc.1 fbc.2]
variable {p : Setup} (κ : Fixed) (g : Table) (wide : Bool) (ids links : Fin p.N → Seed)
theorem place_stages (x : Move) (st : Drawn.State p) (gh : Ghost) (v : Seed) :
    Stages (place κ g wide ids links x st gh v) .hedgeSeed .hedge .session := by
  refine ⟨fun d d' ha hb hc => ?_, fun d d' u => ?_, fun d d' ha => ?_⟩
  · funext j; cases x <;> cases j <;> simp only [place, hsd, hdg, ha, hb, hc]
  · cases x <;> simp only [place]
  · cases x <;> simp only [place, hsd, ha, and_self, implies_true]
theorem taken_eq (s : Pt → Bridge.Seed32) (x : Move) (st : Drawn.State p) (gh : Ghost) (v : Seed) (e : Draw p) :
    taken κ g wide ids links s x st gh v e = rd (place κ g wide ids links x st gh v) s e (rd (place κ g wide ids links x st gh v) s e
      (rd (place κ g wide ids links x st gh v) s e e)) := rfl
end Gyre.Party.Seeds
