import LateApproval.Statement.Fine
import LateApproval.Proof.Three.Counts
import LateApproval.Proof.Two.Counts
import LateApproval.Proof.Keys
import MoulinTables.Proof.FineKeys

/-! # The calls of the key-only forger, counted by signing moves -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Function Classical Opens
open MoulinCores (Costs costs_iff)
open MoulinTables (Asks Setup)
open MoulinTables.Fine (charge weighed)

namespace Three
open MoulinTables MoulinTables.Fine
theorem forger_costs {p : Profile} (C C' : Finset p.Party) (Q m : ℕ) {A : Adversary p (Bytes × Sig)} {n : ℕ} (hA : Costs (charge Call.signs 1 544) A n) :
    Asks (forger C C' Q m A) n := fun k => by
  have one : Costs (Sum.elim (fun _ => 1) price) (around C C' Q A) n := by
    refine Counted.serve_kept (I := Counted.Short) ?_ hA _ fun _ _ _ e => nomatch e
    rintro (x | x) B i
    · exact ⟨(Costs.call le_rfl).map, Counted.leaves_map fun _ => i⟩
    · have all : Costs (Sum.elim (fun _ => 1) price) (Book.step C C' Q x B) 544 ∧ Leaves (Counted.Short ·.2) (Book.step C C' Q x B) := by
        unfold Book.step
        split
        · exact Counted.act_kept (j := 1) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
            (fun x => by cases x <;> simp [price]) le_rfl _ x i
        · split
          · split_ifs
            exacts [⟨trivial, i⟩, ⟨(Costs.call (c := Sum.elim (fun _ => 1) price) (x := .inr .key) (Nat.zero_le _)).map, Counted.leaves_map fun _ => i⟩]
          · exact ⟨trivial, i⟩
      refine ⟨?_, all.2⟩
      show Costs _ (Book.step C C' Q x B) (544 * x.signs.toNat)
      cases e : x.signs
      · exact quiet C C' Q (fun y a b => by cases y <;> first | rfl | exact (a _ _ _ rfl).elim | exact (b _ rfl).elim) x e B
      · exact all.1
  have := Costs.serve (costs_host (S := bare p) (start := ({} : Sim p)) (step := simulate) (caps m) rfl k (costs_simulate k)) (one.map (f := Prod.fst))
    (({} : Sim p), [], [], fun _ => none)
  exact costs_iff.1 (this.map (f := Prod.fst))
theorem fineCalls : FineCalls := fun _ C C' Q m _ _ _ a b => forger_costs C C' Q m (weighed a b _)
theorem Wire.fineCalls : Wire.FineCalls := fun _ _ C C' Q m _ _ _ a b => forger_costs C C' Q m (translate_costs C C' Q (weighed a b _))
attribute [local irreducible] Costs Door.shut MoulinTables.Run.Frame.translate MoulinTables.Run.Frame.through in
open MoulinTables.Run.Fine MoulinTables.Run.Frame in
theorem Run.fineCalls : Run.FineCalls := by
  intro p F C C' X N m h s
  have one (P : F.MailPlayer C C' (Bytes × Sig)) (a : P.Calls Sum.isLeft h) (b : P.Calls (Sum.elim (fun _ => false) Turn.signs) s) :
      Costs (charge MoulinTables.Wire.Move.signs 1 1088) (translate X (through X P)) (h + 1088 * s) := runs_costs X (through_costs X (weighed a.law b.law _))
  exact ⟨fun P e => forger_costs C _ N m (translate_costs C _ N (one _ e.1 e.2)), fun P e => forger_costs C _ N m (translate_costs C _ N
    (moving_costs (A := fun w => translate X (through X (Run.door.shut (P w)))) (roundings 17) fun w => one _ (e w).1 (e w).2))⟩
end Three

namespace Two
open MoulinTables.Two MoulinTables.Two.Fine
theorem forger_costs {p : Profile} (C C' : Finset p.Party) (Q m : ℕ) {A : Adversary p (Bytes × Sig)} {n : ℕ} (hA : Costs (charge Call.signs 1 544) A n) :
    Asks (forger C C' Q m A) n := fun k => by
  have one : Costs (Sum.elim (fun _ => 1) price) (around C C' Q A) n := by
    refine MoulinTables.Counted.serve (I := Book.Short) ?_ hA _ nofun
    rintro (x | x) B i
    · exact ⟨(Costs.call le_rfl).map, MoulinTables.Counted.mapped _ fun _ => i⟩
    · have all : Costs (Sum.elim (fun _ => 1) price) (Book.step C C' Q x B) 544 ∧ Leaves (·.2.Short) (Book.step C C' Q x B) := by
        simp only [Book.step]
        split
        · exact costs_act C C' Q (j := 1) (u := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl) le_rfl (fun x _ => by cases x <;> simp [price]) i ..
        · split
          · split
            · exact ⟨trivial, i⟩
            · exact ⟨(Costs.call (c := Sum.elim (fun _ => 1) price) (x := .inr .key) (Nat.zero_le _)).map, MoulinTables.Counted.mapped _ fun _ => i⟩
          · exact ⟨trivial, i⟩
      refine ⟨?_, all.2⟩
      show Costs _ (Book.step C C' Q x B) (544 * x.signs.toNat)
      cases e : x.signs
      · exact quiet C C' Q (fun y a b => by cases y <;> first | rfl | exact (a _ _ _ rfl).elim | exact (b _ rfl).elim) x e B
      · exact all.1
  have := Costs.serve (costs_host (S := bare p) (start := ({} : Sim p)) (step := simulate) (caps m) rfl k (costs_simulate k)) (one.map (f := Prod.fst))
    (({} : Sim p), [], [], fun _ => none)
  exact costs_iff.1 (this.map (f := Prod.fst))
theorem fineCalls : FineCalls := fun _ C C' Q m _ _ _ a b => forger_costs C C' Q m (weighed a b _)
theorem Wire.fineCalls : Wire.FineCalls := fun _ _ C C' Q m _ _ _ a b => forger_costs C C' Q m (translate_costs C C' Q (weighed a b _))
end Two

/-- The gate adds no cost. -/
theorem shut_costs {p : MoulinTables.Profile} {Q α : Type} {R : Q → Type} (d : Door p R) (o : Q → Bool) (w : ℕ) {A : Announcer p R α} {n : ℕ}
    (hA : Costs (charge (Sum.elim o fun _ => false) 1 w) A n) : Costs (charge o 1 w) (d.shut A) n := by
  refine Costs.map (Costs.serve ?_ hA _)
  rintro (z | x | a) G
  · exact (Costs.call le_rfl).map
  · rcases d.step_cases x G with ⟨-, e⟩ | ⟨y, -, -, e⟩ <;> rw [e]
    exacts [(Costs.call le_rfl).map, trivial]
  · trivial

namespace Keys
open MoulinTables.Keys (Short short_start)
theorem whole_fine (key : Key) (s : Setup) (x : Call s) (t : State s) (i : Short s t.2) :
    Costs (fun _ => 1) (whole key s x t) (544 * (Sum.elim s.signs (fun _ => false) x).toNat) := by
  rw [whole_eq]
  rcases x with x | a
  · rcases (door s).step_cases x t.1 with ⟨-, e⟩ | ⟨y, -, -, e⟩ <;> rw [e]
    · rw [serve_map, serve_call]
      exact (MoulinTables.Keys.whole_fine key s x t.2 i).map.map
    · trivial
  · trivial
end Keys
open Keys MoulinTables.Keys in
theorem fineKeyed : FineKeyed := by
  intro G s A m h n a b g
  have one : Costs (charge (Sum.elim (s g).signs fun _ => false) 1 544) (Keys.atKey s g A) (h + 544 * n) := by
    rw [Keys.atKey_eq]
    refine fun key _ => (MoulinTables.Counted.serve_kept (I := Keys.AllShort s) ?_ (weighed a b 544) _ fun g => short_start _).map
    rintro (x | ⟨l, x⟩) st i
    · exact ⟨(Costs.call le_rfl).map, Keys.other_keeps s g key _ _ i⟩
    · refine ⟨?_, Keys.other_keeps s g key _ _ i⟩
      rw [Keys.otherHost]
      split
      · next e => subst e; exact Costs.map (Costs.call le_rfl)
      · refine Costs.map (Costs.via (c := fun _ => 1) ?_ (Keys.whole_fine _ _ x _ (i l)))
        exact fun _ => Costs.call (le_refl 1)
  have two := shut_costs (Keys.door (s g)) _ _ one
  generalize (Keys.door (s g)).shut (Keys.atKey s g A) = B at two
  generalize s g = t at B two
  cases t with
  | three p C C' Q => exact Three.forger_costs C C' Q m two
  | two p C C' Q => exact Two.forger_costs C C' Q m two

end LateApproval
