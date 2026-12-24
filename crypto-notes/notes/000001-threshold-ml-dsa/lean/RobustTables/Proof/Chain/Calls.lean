import RobustTables.Statement.Chain.Translator
import RobustTables.Proof.Batches.Leaves.Calls

/-! # Batches and the run for `u` on messages: the calls of the translator -/
noncomputable section
namespace RobustTables.Chain
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores (Costs costs_iff)
open RobustTools (Extra)
open Firm Firm.Course
open Batch (Yard Rules Copy Own)
open Batch.Leaves (onMove onTurn inRelay costs_aside costs_own free_bind)

namespace Counted
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] (X : Rules F C C') (code : F.Dg → Bytes) {α : Type} (u v w : ℕ)
/-- The weights `u`, `v` and `w` for calls of the hash, calls of the other oracles and moves. -/
def onCall (x : R.Calls C) : ℕ := if x.isLeft then u else if x.Tries then v else w
/-- The price of a move of the adversary. -/
def onAct : Bytes ⊕ Act E R → ℕ
  | .inl _ => u | .inr (.batch x) => onTurn u v w (.inr x) | .inr (.run (.ask _)) => v | _ => 2 * w
/-- The weights on the calls of the translator's code. -/
abbrev weights : R.Calls C ⊕ Own Y E → ℕ := Sum.elim (onCall u v w) fun _ => 0
theorem costs_relay (x : R.Calls C) {n} (h : onCall u v w x ≤ n) : Costs (weights u v w) (relay (E := E) x) n := Costs.call h
theorem costs_passed {x : Batch.Relay Y E α} {n} (h : Costs (inRelay u v w) x n) : Costs (weights u v w) (passed (R := R) x) n := by
  refine Costs.via ?_ h
  rintro ((z | y) | z)
  exacts [costs_relay u v w _ le_rfl, costs_relay u v w _ le_rfl, costs_own ..]
theorem costs_move (x : Act E R) (s) : Costs (weights u v w) (move X code x s) (onAct u v w (.inr x)) := by
  obtain ⟨s, K⟩ := s
  have two : w ≤ 2 * w := by omega
  cases x with
  | batch x =>
    have plain := (costs_passed (R := R) u v w (Batch.Leaves.costs_move X u v w s x)).map (f := fun r => (r.1, r.2, K))
    cases x with
    | cover a => trivial
    | move y =>
      cases y with
      | pass => trivial
      | _ => exact plain
    | _ => exact plain
  | run x =>
    cases x with
    | ask z => exact (costs_relay u v w _ le_rfl).map
    | fix k => exact (costs_relay u v w _ two).map
    | offer b o =>
      refine Costs.map ?_
      split
      · exact (costs_relay u v w (.inr (.inl (.pass ..))) (n := w) le_rfl).bind (fun _ => costs_relay u v w (.inr (.inr (.offer ..))) (n := w) le_rfl) (two_mul w).ge
      · trivial
    | start j b x =>
      exact Costs.ite (free_bind (costs_passed u v w (Batch.Leaves.costs_engine ..)) fun _ => Costs.map (Costs.ite (costs_relay u v w _ two) trivial)) trivial
    | reply j b y => exact Costs.ite (costs_relay u v w _ two).map trivial
    | root j b ρ => exact Costs.map (Costs.ite (costs_relay u v w _ two) trivial)
    | list j b l => exact Costs.ite (costs_relay u v w _ two).map trivial
  | told j c =>
    refine Costs.map (Costs.ite trivial ?_)
    cases c
    exacts [costs_relay u v w _ two, costs_relay u v w _ two]
theorem costs_translate {P : Player E R α} {n} (h : Costs (onAct u v w) P n) : Costs (onCall u v w) (translate X code P) n := by
  refine Costs.map (costs_aside _ (Costs.serve ?_ h _))
  rintro (z | x) s
  exacts [Costs.map (Costs.call le_rfl), costs_move X code u v w x s]
end Counted
open Counted

theorem translatorCalls : TranslatorCalls := fun p F Y C C' E R _ _ X code _ _ _ _ P h h' h'' m b a hP => by
  have k (u v w) : Costs (onCall u v w) (translate X code P) (u * h + v * h' + 2 * w * m + 3 * F.most * w * b + (p.N + 1) * v * a) :=
    costs_translate X code u v w
      (((((((Costs.of_calls hP.1).times u).add ((Costs.of_calls hP.2.1).times v)).add ((Costs.of_calls hP.2.2.2.1).times _)).add
        ((Costs.of_calls hP.2.2.2.2.1).times _)).add ((Costs.of_calls hP.2.2.2.2.2).times _)).mono (by
          rintro (z | x | x | x)
          · simp [onAct]
          · cases x
            case move x =>
              cases e : x.Tries
              · cases x <;> simp_all [onAct, onTurn, Act.Tries]
              · cases x <;> simp_all [onAct, onTurn, Act.Tries, Move.Tries]
            all_goals simp [onAct, onTurn, Act.Tries]
          · cases x <;> simp [onAct, Act.Tries]
          · simp [onAct, Act.Tries]) le_rfl)
  refine ⟨costs_iff.1 ((k 1 0 0).mono ?_ (by simp)), costs_iff.1 ((k 0 1 0).mono ?_ (by simp)), costs_iff.1 ((k 0 0 1).mono ?_ (by simp))⟩
  all_goals
    rintro (z | x)
    · simp [onCall, Calls.Tries]
    · cases e : Calls.Tries (Sum.inr x : R.Calls C) <;> simp [onCall, e]

end RobustTables.Chain
