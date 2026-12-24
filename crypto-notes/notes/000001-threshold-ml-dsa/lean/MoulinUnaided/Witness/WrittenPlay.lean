import MoulinUnaided.Active.Played
import MoulinUnaided.Active.Reshared
import MoulinUnaided.Witness.InUse
import MoulinUnaided.Proof.Active.WrittenFigure
/-! # The game on inputs in the shape of the specification is played -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Written.Played
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Active
open OneKey (Tools AtCaps)
open OneKey.Played (G₃ trio caps limits Codes forger)
open Crossed.Witness (fourSlots)

def hosts : Fin fourSlots.U → Fin trio.n := Fin.castSucc
/-- **The premises of `Figure` that speak of no advantage can be met** by the forger of `ActivePlay`, with party 2 corrupt, and it wins with a positive
chance when the keys come from any function on these inputs. It asks no host for a half, and the KEM of this witness hides nothing. -/
def Meets : Prop := trio.Ok {2} ∧ AtCaps caps trio limits 4 8 256 512 512 ∧ Injective hosts ∧ (∀ u, trio.card (hosts u) ∉ ({2} : Finset ℕ)) ∧
  InUse.Laid fourSlots 2 ∧ ∃ (T : Tools G₃) (num : _) (Ψ : MadeKeys.Storing T) (κ : Capsule (Octets 32)), Codes T num ∧ κ.failure ≤ 1 / 2 ^ 174 ∧
    Crossed.Spread κ (1 / 2 ^ 240) ∧ ∀ [AddCommGroup (Octets 32)] (Dg : Type) (hash : Job trio {2} 256 → Dg) G msg,
    let φ := format T hash numbers; let A := Active.Played.handing (X := Sender φ κ) (σ := fourSlots) (1 : Fin 4) (0 : Fin 4) (forger T num msg)
    (∀ t, Injective (φ.number t)) ∧ Active.Bounded A 8 32 256 512 512 2 ∧ InUse.Uses (game ((board caps T limits 4).unanswered 4) A) 2 ∧
      0 < Active.forgery hosts (onInput φ hosts G) Ψ A
open Active.Reshared in
/-- **A resharing passes on these inputs**, as in `ActiveReshare`, where the new honest party has the number `128 + 2`. It passes under any
numbers, so it tests none. -/
def Reshares : Prop := ∀ (T : Tools G₅) old sid (K₀ Dg : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 5) (hash : Job quad {2} 256 → Dg) (G : K₀ → Input (format T hash numbers) κ → Octets 32) Ψ a, Names T old sid → Laid party a → κ.failure < 1 / 6 →
  numbers (moved old) 4 = 128 + 2 ∧
    0 < chance party (onInput (format T hash numbers) party G) Ψ (fun r _ => pure r) (moving old sid (exchanges old sid a))

attribute [local irreducible] game Active.chance in
theorem reshares : Reshares := fun T old sid _ _ κ σ _ _ _ party _ _ Ψ a n l f =>
  ⟨(by decide +kernel : 128 + rank (Active.Reshared.quad.com 1).parties 3 = 128 + 2), active_reshares T old sid _ _ κ σ party _ Ψ a n l f⟩
attribute [local irreducible] game Active.forgery in
theorem meets : Meets := by
  obtain ⟨ok, -, -, at', ⟨T, num, c, ⟨Ψ⟩⟩, ⟨κ, -, -, -, -, -, -, -, -, f, γ⟩, b⟩ := active_meets
  refine ⟨ok, at', by decide, by decide, InUse.Witness.meets.1, T, num, Ψ, κ, c, f, γ, fun Dg hash G msg => ⟨Active.numbered _ _ _ ok, b .., ?_, ?_⟩⟩
  · have u (x) := InUse.Witness.meets.2.2.2 T num msg _ (Sender (format T hash numbers) κ) κ fourSlots (1 : Fin 4) (0 : Fin 4) x
    exact ⟨game_further _ _ fun x => (u x).1, game_further _ _ fun x => (u x).2⟩
  · exact (active_passes T num msg _ _ κ fourSlots hosts _ Ψ (1 : Fin 4) (0 : Fin 4) c rfl rfl (f.trans_lt (by norm_num))).2
end MoulinUnaided.Written.Played
