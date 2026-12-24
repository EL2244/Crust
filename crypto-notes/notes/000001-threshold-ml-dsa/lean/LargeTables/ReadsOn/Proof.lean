import LargeTables.ReadsOn.Statement
import LargeTables.Proof.Many.CountsTurn
import MoulinTables.Proof.Counts
import Fips204.ReadsOn.Proof.Hosted
noncomputable section
namespace LargeTables.ReadsOn
open Common Common.KeyOnly _root_.ReadsOn LargeTables.Setting Run Run.Frame Run.Calls Run.Several Classical
open MoulinCores (Costs costs_iff)
open LargeTables.Signer.Counting (Short)
open MoulinTables.Run.Local (leaves_map leaves_seq leaves_ite)
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F Q A Z β B)

theorem turn_any (dealt M u last ν) (x : F.Turn Z) (s : F.Home) (i : Short s.desk.book) :
    Costs onH (turn C C' N E dealt M u last ν x s) (own 0 0 0 1 (fun _ => 0) x) ∧ Leaves (Short ·.2.desk.book) (turn C C' N E dealt M u last ν x s) := by
  have none := turn_kept C C' N E (c := onH) (j := 1) (w := 0) (fun _ => rfl) (fun _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => port0 _)
    (fun _ _ _ => port0 _) (fun _ _ => port0 _) (fun _ => port0 _) M u last ν x s i
  cases dealt with
  | none => exact none
  | some key =>
    cases x with
    | key => exact ⟨trivial, i⟩
    | share => exact ⟨turn0 C C' N E _ _ _ _ _ _ s nofun, leaves_ite (leaves_seq _ fun _ => i) i⟩
    | start l x =>
      refine ⟨turn0 C C' N E _ _ _ _ _ _ s nofun, ?_⟩
      have one (a) (next : F.Stage) : Leaves (fun r : _ × F.Home => Short r.2.desk.book) (port (E.start l x a) >>= fun b => (pure (b, if b.isSome then
          { s.at l next with runs := put (G := F.setting) s.runs l (s.salts l) (some x.1) } else s) : F.Code Q A _)) :=
        leaves_seq _ fun b => by show Short (Wire.Desk.book (Home.desk (if _ then _ else _))); split_ifs <;> exact i
      simp only [turn]
      split
      exacts [leaves_ite i (leaves_ite (leaves_seq _ fun a => one a _) (one _ _)), i]
    | move y => cases y with
      | late y => cases y <;> exact none
      | _ => exact none
    | _ => exact none
theorem costs_aside {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} {c : Z → Bool} (ν : (z : Z') → PMF (V' z)) {x : Prog (Z ⊕ Z') (Two V V') α} {n}
    (h : Law.Calls (Sum.elim c fun _ => false) x n) : Costs (fun z => (c z).toNat) (aside ν x) n := costs_iff.2 (calls_aside h)

theorem step : Step := fun p F X C C' Q dealer ν P h h' n m c => by
  refine within_hosted _ alone (costs_iff.1 fun key _ => ?_)
  have a : Costs (Sum.elim (fun _ => 1) (own 0 0 0 1 fun _ => 0)) P (h + 544 * m) := ((costs_iff.2 c.1).add ((costs_iff.2 c.2.2.2).times 544)).mono
    (by rintro (z | x); · simp
        cases x <;> (try rename_i y; cases y) <;> simp [own]) le_rfl
  refine Costs.bind (b := 4) (costs_aside _ (calls_aside (costs_iff.1 (Costs.mono (c₂ := onH)
    (MoulinTables.Counted.serve_kept (I := (Short ·.desk.book)) ?_ a _ fun _ _ _ e => nomatch e) ?_ le_rfl)))) (fun r => ?_) le_rfl
  · rintro (z | x) s i
    exacts [⟨Costs.map (.call le_rfl), leaves_map _ fun _ => i⟩, turn_any C C' Q _ _ _ _ _ _ x s i]
  · rintro (((z | z) | z) | z) <;> exact le_rfl
  · dsimp only
    split
    exacts [Costs.bind (b := 0) (.of_calls (Prog.Calls.accepts (k := 1) (fun _ => Prog.Calls.call_one _) ..)) (fun _ => trivial) le_rfl, trivial]
theorem lead_of (l : ToStandard) : Lead := fun p F X d C C' Q dealer P N h h' n m w L a pre S a₁ a₂ a₃ a₄ a₅ a₆ c b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₀ =>
  (step p F X C C' Q dealer _ P h h' n m c).mono
    (add_le_add (l p F X d C C' Q dealer P N h h' n m w L a pre S a₁ a₂ a₃ a₄ a₅ a₆ c b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₀).2 le_rfl)
end LargeTables.ReadsOn
