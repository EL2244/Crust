import Moulin.Proof.Majority.String.RowAfter
import MoulinUnaided.Proof.Shared.Calls
import MoulinUnaided.Proof.Whole.Committees.WorldCount
import MoulinUnaided.Whole.Parts.Family
open MoulinUnaided.Whole.Parts.Shapes MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Committees
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Act)
open MoulinUnaided.Whole.DigestLayer.Lines (Shares on)
open MoulinUnaided.Whole.ProtocolView (host_calls)
open MoulinUnaided.Whole.SeedLayer (place)
open MoulinUnaided.Whole.KeyStore (Covered)
open Common (Nothing)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type}

variable (s : Split G) (k : Kit G) (last : α → State G → X Bool)
variable {s k last} {x : Fin (s.n + 1)} {t : (lines s k last).σ x}
variable (s k last)
theorem ask_calls (z) : Law.Calls (world s k last).B.free (ask k last z) 1 ∧
    Law.Calls (!(world s k last).B.free ·) (ask k last z) 0 := by
  rcases z with z | p | b
  · exact ⟨⟨le_rfl, fun | (none, _) => fun _ _ => trivial | (some _, _) => trivial⟩,
      le_rfl, fun | (none, _) => fun _ _ => trivial | (some _, _) => trivial⟩
  · exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  · exact ⟨⟨le_rfl, fun | (none, _) => fun _ _ => trivial | (some _, _) => trivial⟩,
      le_rfl, fun | (none, _) => fun _ _ => trivial | (some _, _) => trivial⟩
theorem line_calls (x q t) (hq : ¬ (world s k last).B.free q) : Law.Calls (fun _ => true) ((lines s k last).host x q t) 2048 := by
  have S := CheckKeys.small (G := G) (last := fun (_ : α) _ => pure false) (fun _ _ => trivial) true
  refine Law.calls_mono (host_calls (V := bound true last) (w := 1024) (o := Join.Ask.isOra) (fun y t => ?_)
    (fun u y v => cnt_on (fun _ _ => rfl) (fun v x => ?_) _ _ (gate_text (fun _ _ => le_rfl) _) y
      (fun _ _ => le_rfl) v) hq t) (by decide)
  · cases y
    exacts [S.calls (.base _) t, S.calls (.draw ..) t, S.calls (.enter ..) t]
  · rcases x with _ | _
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases v
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
theorem world_counts (h : Counts) : (world s k last).Counts 2048 :=
  let ⟨a, b, c⟩ := h G α ∅ last k.pk
  ⟨a, b, c, line_calls s k last, ask_calls s k last⟩
end MoulinUnaided.Whole.Committees
