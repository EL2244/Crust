import Refine.MoulinBlock.Active.Statement
import Block.Active.Free.Witness
/-! # The game with no command to take up a block, with the code's messages after the final check

This is the game of Block/Active/Free on the machines of Active/Statement, with the limits of both files. The screen, the test of the store at the first
honest signer of a block and the other refusals are the model's. The win has no clause on lost runs, commands to reshare, lines or thresholds. -/
noncomputable section
namespace Refine.MoulinBlock.Active.Free
open Common Common.Threshold Common.Channels _root_.Moulin _root_.Block _root_.Block.Joined _root_.MoulinBlock.Active Classical Function
open _root_.MoulinUnaided (Octets)
open _root_.MoulinBlock.EngineWire (Limits)
open _root_.MoulinBlock.Active.Keyed (Known Moved Moved.Ans screen screened Few)
open _root_.MoulinBlock.Active.Free (Heard Barred cited opened taken)
open Refine.MoulinUnaided (Setup)
open MoulinTracked.Signer (toLattices toForgery)
open IdealSigner (Oracle)
variable [Grade] (S : Setup) {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α K₀ X : Type}
  {κ : Capsule K₀} {σ : Slots} (party : Fin σ.U → Fin Z.n)

abbrev Parties (Q : Caps) (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) := Config (machines S Q T L n).scheme
/-- The definitions onward, testing, readers, game and chance of the model, on these machines. -/
def onward (y : Moved Q T L n κ σ X) (u : ℕ) (w : Known T σ) (g : Parties S Q T L n) : Heard T κ σ X (y.Ans × ℕ × Known T σ × Parties S Q T L n) :=
  (fun r => (r.1.1, u, r.1.2, r.2)) <$> ((screen party y w).via fun
    | .inl x => (up x).via fun y => .ask (.inl y) .ret
    | .inr y => .ask (.inr y) .ret).serve ((machines S Q T L n).reading (capped _ Q)) g
def testing : (y : Moved Q T L n κ σ X) → ℕ × Known T σ × Parties S Q T L n → Heard T κ σ X (y.Ans × ℕ × Known T σ × Parties S Q T L n)
  | .inl (.step i k x), z => if Barred k x then pure (none, z) else onward S party (.inl (.step i k x)) z.1 z.2.1 z.2.2
  | .inl (.ideal e (.inl (.engine (.inl (.start j t))))), z => match cited j t with
    | none => onward S party (.inl (.ideal e (.inl (.engine (.inl (.start j t)))))) z.1 z.2.1 z.2.2
    | some old => if z.1 < Q.blocks then
        if ((z.2.2.state (Z.card j)).1.1.1.stored old).isSome then onward S party (.inl (.ideal e (.inl (.engine (.inl (.start j t)))))) (z.1 + 1) z.2.1 z.2.2
        else pure (some (some false), z.1 + 1, z.2)
      else pure (some (some false), z)
  | .inl (.ideal e (.inl (.engine (.inl (.reply c r h x t))))), z => if c < z.2.1.runs.length then
      onward S party (.inl (.ideal e (.inl (.engine (.inl (.reply c r h x t)))))) z.1 z.2.1 z.2.2 else pure (some (some none), z)
  | .inl (.ideal e (.inl (.engine (.inl (.pass c v t))))), z => onward S party (.inl (.ideal e (.inl (.engine (.inl (.pass c (c, v.2) t)))))) z.1 z.2.1 z.2.2
  | y, z => onward S party y z.1 z.2.1 z.2.2
def readers (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : Heard T κ σ X Prop := do
  let (pub, state, shared) ← (heard Q T L n).setup.via fun y => .ask (.inl (.inl y)) .ret
  let (a, z) ← (A (pub, fun i => if i ∈ C then some (state i, .init _) else none)).serve (testing S party)
    (0, ⟨fun _ => none, [], fun _ => none, ∅, ∅⟩,
      ⟨⟨pub, C.toList.map .corrupt⟩, fun i => (machines S Q T L n).first i (state i, .init _), opened shared, .init _, ()⟩)
  (logged win a ((machines S Q T L n).plain z.2.2.log)).via fun y => .ask (.inl (.inl y)) .ret
def game (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) :
    _root_.MoulinUnaided.Crossed.Reader (plan T) κ σ Oracle Oracle.Answer X (Octets 32) Stream :=
  (readers S party win A).via fun
    | .inl (.inl (.inl z)) => .ask (.inl (.inl z)) .ret
    | .inl (.inl (.inr (.inl (.inl _)))) => pure ()
    | .inl (.inl (.inr (.inl (.inr _)))) => pure False
    | .inl (.inl (.inr (.inr (i, x)))) => .ask (.inr (i = some x.handle.2.2, .inl x)) fun r => .ret r.1
    | .inl (.inr y) => .ask (.inl (.inr y)) .ret
    | .inr (i, h, x) => .ask (.inr (second T i h, .inr x)) fun r => .ret r.2
variable [AddCommGroup (Octets 32)] (F₀ : K₀ → Half κ σ (_root_.MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : Storing T)
def chance (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) : ℝ :=
  (Env.random Oracle.law).Pr (_root_.MoulinUnaided.Crossed.unvoided party F₀ Ψ.prf (flat T) (game S party win A))
end Refine.MoulinBlock.Active.Free

namespace Refine.MoulinBlock.Active.Free
open Common Common.Threshold Common.Channels _root_.Moulin _root_.Block _root_.Block.Joined _root_.MoulinBlock.Active Function
open _root_.MoulinUnaided (Octets)
open _root_.MoulinBlock.Active.Keyed (screened Few)
open _root_.MoulinBlock.Active.Free (taken)
open Refine.MoulinUnaided (Setup)
open MoulinTracked.Signer (toLattices toForgery)
/-- **The game on the code has the value of the model's game**, for each goal on the log, if the set-up is lenient. -/
def SameGame : Prop := ∀ [Grade] (S : Setup) Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (α K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  [AddCommGroup (Octets 32)] party F₀ Ψ win (A : Player Q T L n κ σ X α), S.lenient →
  chance S party F₀ Ψ win A = _root_.MoulinBlock.Active.Free.chance party F₀ Ψ win A
/-- The figure of MoulinBlock.Active.Free.InNumbers, at its caps and premises. -/
def InNumbers [Grade] (c e : ℝ) : Prop := ∀ (S : Setup) Q (Z : Members) C R (T : Tools (Z.setup C R)) L n (K₀ X : Type) (κ : Capsule K₀) (σ : Slots)
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n) F₀ Ψ (A : Player Q T L n κ σ X (Forgery τ)) k s h m w q d ε ε' r μ,
  let B := screened party (taken A)
  S.lenient → Few A k s h m w q d → Z.Ok C → Injective party → AtCaps Q L n k (s + Q.blocks) h m (w + q) → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 →
  _root_.MoulinUnaided.Crossed.Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' → _root_.MoulinUnaided.Crossed.Hard party F₀ Ψ.prf (flat T)
    (_root_.MoulinBlock.Active.game ((board Q T L n).bearing.unanswered 4) B) (.random IdealSigner.Oracle.law) ε ε' → Hard party F₀ B r μ →
  let D := reduction Q C (reduced party F₀ B)
  ∀ Y ∈ [toLattices Q.signer D + 1 / 2 ^ 4000, toForgery Q.signer D + 1 / 2 ^ 300], chance S party F₀ Ψ (Plain.early _) A ≤
    c * Y ^ e + 2 ^ 38 * (ε + 3 * ε') + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * μ + collisions party F₀ B + 0.7 / 2 ^ 66
/-- **In numbers**, at both parameter sets. -/
def Figured : Prop := @InNumbers ⟨.small⟩ 1.062 0.9991 ∧ @InNumbers ⟨.large⟩ 1.092 0.999
open Block.Active.Played (caps limits Codes handing) in
open _root_.MoulinBlock.Active.Free (relay forger signed) in
/-- The relay of Block/Active/Free/Witness reaches a valid signature with a corrupt signer in the block, and its forger wins. -/
def Plays [Grade] : Prop := ∀ (S : Setup) T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (_root_.MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b, S.lenient → Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  0 < chance S party F₀ Ψ (Q := caps) (L := limits) (n := 4) (signed _) (handing a b (relay T num msg)) ∧
    0 < chance S party F₀ Ψ (Q := caps) (L := limits) (n := 4) (Plain.early _) (handing a b (forger T num msg))
/-- **The game can be played and won**, in a lenient set-up, with a positive chance along the model's path. The claim does not show that the code, and
not the model's step in its place, formed the messages. -/
def Playable : Prop := @Plays ⟨.small⟩ ∧ @Plays ⟨.large⟩
end Refine.MoulinBlock.Active.Free
