import Rime.Estimates.Proof.ExpandA.Route
import Rime.Estimates.Proof.ExpandA.RouteCd
import Rime.Estimates.Repair.Proof.ExpandA.Keep
import Rime.Estimates.Repair.Proof.ExpandA.ShapeBase
import Rime.Estimates.Repair.Proof.OverCode
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Wide
open Rime.Estimates.Wide
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Bound
open Rime.Estimates.Repair.Still.Keygen hiding Profiled readsOf toDealt
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
def Slot (z : Ora T ⊕ Cell G) : Prop := ∃ rho, z = .inl (.a rho)
theorem off_base {x : Point G} : Off Slot (base (T := T) (.h x)) := ⟨nofun, fun _ => trivial⟩
theorem off_cell {x : Cell G} : Off Slot (cell (T := T) x) := ⟨nofun, fun _ => trivial⟩
theorem off_image (lv V j x) : Off Slot (readImage (T := T) lv V j x) := by
  unfold readImage; split_ifs
  · exact off_bind off_base fun _ => off_bind off_cell fun _ => trivial
  · exact off_base
theorem off_hid (lv) (s : Box' T) (st : Stem G) (x : List Key) : Off Slot (readHid lv s st x) := by
  unfold readHid; split_ifs
  · exact off_cell
  · cases st <;> exact off_base
theorem off_read (lv) (s : Box' T) (x : Point G) : Off Slot (Still.Keygen.read ld lv s x) := by
  cases x <;> simp only [Still.Keygen.read] <;> first | exact off_base | exact off_hid .. | skip
  case rho V c =>
    split
    · split_ifs
      · refine off_bind (off_each fun j => ?_) fun _ => ?_ <;> split_ifs <;> first | trivial | exact off_base | exact off_cell
      · exact off_cell
      · exact off_base
    · exact off_base
  all_goals (repeat' split) <;> first | exact off_base | exact off_cell | exact off_image .. | trivial
theorem off_answer (d : Data G) (z : Ora T) (h : Plain (.ora z)) : Off (fun y => ∃ z, y = .inr z ∧ Slot z) (answerOf ld d z) := by
  cases z
  case a rho => exact (h rho rfl).elim
  case h x => exact off_via (off_read ..) fun y u => ⟨fun ⟨z, e, v⟩ => u (by cases e; exact v), fun _ => trivial⟩
  all_goals exact ⟨nofun, fun _ => trivial⟩
theorem host_tested (r : ℕ) (rho : Key) (s : Moves.Over G × (Still.Keygen.toDealt T C' ld r).σ) :
    (Keygen.toDealt T C' ld r).host (.ora (.a rho)) s =
    if rho = s.2.2.1.rho₀ then .ret (s.2.2.1.A₀, s) else .ask (.inr (.inr (.inr (.inl (.a rho))))) fun A => .ret (A, s) := by
  have e0 : ∀ t : Moves.Over G, (Moves.toStill T).host (.ora (.a rho)) t = (·, t) <$> Moves.below (.ora (.a rho)) := fun t => by
    unfold Moves.toStill Moves.moves; dsimp only; split <;> rfl
  show (fun r => (r.1.1, r.1.2, r.2)) <$> ((Moves.toStill T).host (.ora (.a rho)) s.1).serve ((Still.Keygen.toDealt T C' ld r).inner _) s.2 = _
  rw [e0]
  show (fun r => (r.1.1, r.1.2, r.2)) <$> (right ((Still.Keygen.toDealt T C' ld r).host (.ora (.a rho)) s.2) >>= fun r => .ret ((r.1, s.1), r.2)) = _
  rw [Keep.host_a rho s.2]
  split <;> rfl
theorem tested_holds (top : Bound.tested.Holds) (shape : Keygen.Profiled) : tested.Holds := by
  refine ⟨top, fun G T C' ld r => ⟨fun rho => .inr (.inr (.inl (.a rho))), fun _ => id, fun _ => id, ⟨fun _ => rfl, ?_, fun _ _ => rfl,
    fun _ => PMF.map_id _⟩, fun i s => Keep.start s.2.2.1 = (i.1, i.2.1), fun i => ?_, fun i x s => ?_, fun i rho s h => ?_⟩,
    fun G T C' ld w r f => ⟨_, (shape G T C' ld w r f).1, fun d z h => ?_, fun Γ _ code _ => ?_⟩⟩
  · rintro (x | e | (x | rho | x | x) | x) _ ⟨⟩
    rfl
  · have k := fun x (s : Last T) => Keep.finish_keeps (C' := C') (ld := ld) (ρ := (i.1, i.2.1)) x s
    show Leaves _ (((Moves.toStill T).comp ((Still.Keygen.upper C' ld T r).comp (bottom T C' ld))).first i)
    exact comp_first (L' := Still.Keygen.toDealt T C' ld r) (P := fun t : (Still.Keygen.toDealt T C' ld r).σ => Keep.start t.2.1 = (i.1, i.2.1))
      (Moves.toStill T) (comp_host (L' := bottom T C' ld) (Still.Keygen.upper C' ld T r) k)
      (comp_first (L' := bottom T C' ld) (Still.Keygen.upper C' ld T r) k (leaves_map _ fun _ => rfl))
  · have k := fun x (s : Last T) => Keep.finish_keeps (C' := C') (ld := ld) (ρ := (i.1, i.2.1)) x s
    intro u
    show Leaves _ (((Moves.toStill T).comp ((Still.Keygen.upper C' ld T r).comp (bottom T C' ld))).host x s)
    exact comp_host (L' := Still.Keygen.toDealt T C' ld r) (P := fun t : (Still.Keygen.toDealt T C' ld r).σ => Keep.start t.2.1 = (i.1, i.2.1))
      (Moves.toStill T) (comp_host (L' := bottom T C' ld) (Still.Keygen.upper C' ld T r) k) x s u
  · rw [← (Prod.mk.inj h).1, ← (Prod.mk.inj h).2]; exact host_tested r rho s
  · show Off _ ((Moves.refused (.ora z)).via (readsBoth (fun d : Data G => Still.Keygen.readsOf (T := T) ld d) d))
    refine off_via (bad := fun x => x ≠ .inl (.ora z)) ⟨fun e => e rfl, fun _ => trivial⟩ fun x u => ?_
    obtain rfl : x = .inl (.ora z) := not_not.1 u
    show Off _ (right (Still.Keygen.readsOf ld d (.ora z)))
    refine off_right (bad := fun y => ∃ z, y = .inr z ∧ Slot z) ?_ ?_
    · rintro (e | (x | rho | x | x) | x) ⟨⟩
      exact ⟨_, rfl, rho, rfl⟩
    · exact off_right (fun _ ⟨_, e, v⟩ => by cases e; exact v) (off_answer d z h)
  · obtain ⟨i, s⟩ := Keygen.Sort.coded' T ld (j := tested.width G) le_rfl Γ code
    exact ⟨Keygen.Sort.sideCode code, fun u => i fun x => u (.ora (.h x)) (Bool.and_eq_true_iff.2 ⟨rfl, decide_eq_true nofun⟩),
      fun t x e => s t x (Bool.and_eq_true_iff.1 e).1⟩
end Rime.Estimates.Repair.Wide
