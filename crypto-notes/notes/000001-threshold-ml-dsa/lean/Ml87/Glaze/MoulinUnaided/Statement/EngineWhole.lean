import Ml87.Glaze.MoulinUnaided.Statement.EngineOuter
import Ml87.Glaze.MoulinUnaided.Statement.EngineParts
-- A copy of `MoulinUnaided.Statement.EngineWhole`, cut to what is used here, with no constant changed. `FewPads` is that of `MoulinUnaided.Statement.EngineOuter`, for the layer of this file.
/-! # Real pads and calls of `G` for one part, together

The network of `EngineWire` with both additions: the pad of the key step is a zero-share as in `EngineOuter`, and the tables of `G` are
kept part by part as in `EngineParts`. The network is written once, over the later game and with the streams of honest pairs left
open. What is ideal or left out is as those files list it, and openings go bare.

This file holds the network, its host over the later game and the adversary that draws the streams of pads itself. It holds no game, and its one claim
counts streams of pads. `paddedGame` in `Game/Statement/EngineParts` is the game, and `RealPads` there is the claim on it.

*Keys.* The term for the PRF is one advantage under all keys in use, and no claim counts these keys. Each batch number names another key for a pair, and so
does each key generation, so each run may open a new key with each peer. At 25 parties and `2⁶⁴` runs this is up to `24 * 2⁶⁴` keys, about `2^68.6`, where
proofs/glaze.md counts one key of channels for each pair of `N - T + 1` honest parties, 36 at 17 of 25. A hybrid to one key would cost that factor, and no step
to one key for each pair exists at this set.
*Pads.* One pad has `16384 * 118` bits, about `2^20.9`, more than the `2¹⁷` and `2¹⁹` bits that `OneDraw` and `FewDraws` call light. At 25 parties `drawingParts` draws
or computes up to 24 pads for each reply to round 1 that passes, about `2^89.5` bits at `2⁶⁴` runs. This is small beside the tosses, of about `2³³` entries each.
No claim counts these bits.
*Bounds.* No theorem states a bound on the padded game. `RealPads` and `ToCoins` give one together. The joined bounds carry over by reading alone, since `RealPads`
keeps the counts that they ask for. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ)

/-- The answers to moves and to calls for one part. -/
abbrev Asking (F : Face G) (Γ : Suite G) := Two (Move.Reply (F := F) (Γ := Γ)) (Small.Ans (Γ := Γ))
/-- The layer of `EngineOuter`, which passes calls for one part on. -/
def paddingParts : (x : Move F Γ ⊕ Small Γ) → Book Γ →
    Prog ((Move F Γ ⊕ Small Γ) ⊕ Handle G × PadInput G) (Two (Asking F Γ) fun _ => Pad) (Asking F Γ x × Book Γ)
  | .inl x, b => (padding Φ x b).via fun | .inl y => .ask (.inl (.inl y)) .ret | .inr y => .ask (.inr y) .ret
  | .inr y, b => .ask (.inl (.inr y)) fun r => .ret (r, b)
/-- No run, and no key named yet. -/
def Book.init : Book Γ := ⟨[], [], fun _ _ _ => default⟩
/-- The adversary of `EngineParts` that draws the streams of pads itself. -/
def drawingParts (A : Asker F Γ α) : Asker F Γ α := fun x =>
  aside (fun _ => unif Pad) (Prod.fst <$> (A x).serve (paddingParts Φ) .init)

/-! ## The network -/
/-- Programs over the later game that leave all streams of honest pairs open, on hashed inputs. -/
abbrev Lines (F : Face G) (Γ : Suite G) :=
  Prog (Top F ⊕ Handle G × (Input G Piece Piece ⊕ PadInput G)) (Two (Top.Reply F) fun _ => (Γ.Tag × Dealt) × Pad)
/-- The parties, the named keys with the commitments, and the parts of tosses and seeds that are known. -/
abbrev Held (Γ : Suite G) := Parties G × (Named Γ × Tosses.State Γ.plan) × Parts.Known Γ.tables
variable (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)
/-- The parties and the primitives answer as in `belowParts`, with the tables by parts in the state and the later game left as calls. -/
def ground : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → Held Γ → Lines F Γ (Asked F Γ x × Held Γ)
  | .inl (.inl x), z => (fun r => (r.1, r.2, z.2)) <$> (ofCoins (parties ρ s x z.1)).via fun y => .ask (.inl y) .ret
  | .inl (.inr (.toss x)), z => (fun r => (r.1.1, z.1, (z.2.1.1, r.1.2), r.2)) <$>
      (Tosses.steps _ _ true x z.2.1.2).serve (fun c t => sample (Parts.byParts c t)) z.2.2
  | .inl (.inr x), z => (fun r => (r.1, z.1, r.2, z.2.2)) <$>
      (primitives x z.2.1).via fun y => .ask (.inr (y.1, .inl (Γ.hashed y.2))) fun r => .ret r.1
  | .inr y, z => (fun r => (r.1, z.1, z.2.1, r.2)) <$> sample (Parts.byParts (.part y.1 y.2) z.2.2)
/-- A move runs the channel code over `ground`, and a pad reads its stream. -/
def carried : (x : (Move F Γ ⊕ Small Γ) ⊕ Handle G × PadInput G) → Desk G × Held Γ →
    Lines F Γ (Two (Asking F Γ) (fun _ => Pad) x × Desk G × Held Γ)
  | .inl x, z => (fun r => (r.1.1, r.1.2, r.2)) <$> (wiring L s.W x z.1).serve (ground ρ s) z.2
  | .inr y, z => .ask (.inr (y.1, .inr y.2)) fun r => .ret (r.2, z)
/-- The state of the network: the book of the layer, the desk of the channel code, and what `ground` holds. -/
abbrev Whole (Γ : Suite G) := Book Γ × Desk G × Held Γ
/-- The empty state. No batch starts under its desk, and `paddedGame` replaces this desk by one that serves batches. -/
def Whole.init : Whole Γ := (.init, ⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩, ⟨[], [], 0⟩,
  (fun _ _ _ => default, .init _), fun _ _ => none)
/-- **The network answers one move.** -/
def lines (x : Move F Γ ⊕ Small Γ) (w : Whole Γ) : Lines F Γ (Asking F Γ x × Whole Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (paddingParts Φ x w.1).serve (carried ρ L s) w.2

/-! ## The host over the later game -/
/-- The later game answers its calls, and the streams stay open. -/
def atop : (x : Top F ⊕ Handle G × (Input G Piece Piece ⊕ PadInput G)) → K.σ →
    Wide K Γ (Two (Top.Reply F) (fun _ => (Γ.Tag × Dealt) × Pad) x × K.σ)
  | .inl x, k => (K.around x k).via fun y => .ask (.inl y) .ret
  | .inr y, k => .ask (.inr y) fun r => .ret (r, k)

/-! ## The claim -/
/-- **Few pads.** The layer reads at most 255 streams for each list of nonces, however many replies the tests refuse. -/
def FewPads : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (Γ : Suite G) (Φ : Wider Γ) (A : Asker F Γ α) b x,
  (A x).Calls (· matches .inl (.begin ..)) b → ((A x).serve (paddingParts Φ) .init).Calls Sum.isRight (255 * b)
end MoulinUnaided.EngineWire
