import MoulinUnaided.Proof.Shared.QuMore
import MoulinUnaided.Whole.Game
/-! # The premises of the figures can be met -/
open Moulin.Engine Moulin.Proof Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Parts.Sizes MoulinUnaided.Whole.Setting
noncomputable section
namespace MoulinUnaided.Whole.Real.BothHops
open Classical Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join MoulinUnaided.Whole.Draws
open Moulin.Engine (Task)
open MoulinUnaided.Whole.Marking (onClaim onLeak)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type} (l : Places) (k : Kit G) (last : α → State G → X Bool)
  (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)) (name : (ℕ → ℕ) → α → α) (e : ℝ)
def Figure (P : Player l k last → (Fin 128 → ℝ) → Prop) : Prop :=
  ∀ (S : Draws.Hops (game l k last) (mark l k last)) F T, S.Capped F → P (S.behind F) T →
    S.Under F ((l.val + 1) * (0.83 / 2 ^ 64)) ((l.val + 1) * e + priced idle name (S.behind F) + ∑ x ∈ Lines.lines l, T x)
def Quits (P : Player l k last → (Fin 128 → ℝ) → Prop) (T : Fin 128 → ℝ) : Prop :=
  Committees.Idle (game l k last) (mark l k last) l.val (P · T)
    fun A => (l.val + 1) * e + priced idle name A + ∑ x ∈ Lines.lines l, T x
variable {l k last}
def Forged (out : α → Sim G → Box.Boxed Output) (A : Player l k last) (T : Fin 128 → ℝ) : Prop :=
  ∃ Y : Fin 128 → ℝ, (∀ x ∈ Lines.lines l, ∀ r < G.R, learned idle name A out x r + targeted idle name A out x r ≤ Y x) ∧
    T = fun x => Part.signing G (Y x)
def Learned (out : α → Sim G → Box.Boxed Output) (A : Player l k last) (T : Fin 128 → ℝ) : Prop :=
  ∃ Y : Fin 128 → ℝ, (∀ x ∈ Lines.lines l, ∀ r < G.R, learned idle name A out x r ≤ Y x) ∧ T = fun x => Part.signing G (Y x)
def Sourced : Prop := Each fun G l k idle => Sized G k →
  Figure l k (Box.verdict Unmet) idle onClaim 0 (Forged idle onClaim forged) ∧
  Figure l k (Box.verdict Unsigned) idle onClaim (1 / 2 ^ 111) (Forged idle onClaim forged) ∧
  Figure l k leaked idle onLeak 0 (Learned idle onLeak Sim.leak)
def Met : Prop := Each fun G l k idle => Sized G k → Mild k →
  let S (_ : Fin 128) := Part.signing G 0
  Quits l k (Box.verdict Unmet) idle onClaim 0 (Forged idle onClaim forged) S ∧
  Quits l k (Box.verdict Unsigned) idle onClaim (1 / 2 ^ 111) (Forged idle onClaim forged) S ∧
  Quits l k leaked idle onLeak 0 (Learned idle onLeak Sim.leak) S
def Roomy : Prop := ∃ (G : Box.Setup) (k : Kit G) (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)), G.Ok ∧ k.Ok ∧
  (∀ l, ∀ x ∈ Lines.lines l, Lines.Idle x (idle x)) ∧ Sized G k ∧ Mild k ∧
  Filled k.base ∧ Committees.Opens k.base ∧ ∀ w, Leaves (fun y => y.1.length = k.width ∧ k.K.key y.1) (k.K.gen w)
def Numbers : Prop := ∀ l : Places, ((l.val + 1) * (0.83 / 2 ^ 64) : ℝ) < 0.83 / 2 ^ 57 ∧ ((l.val + 1) * (1 / 2 ^ 111) : ℝ) < 1 / 2 ^ 104
end MoulinUnaided.Whole.Real.BothHops
