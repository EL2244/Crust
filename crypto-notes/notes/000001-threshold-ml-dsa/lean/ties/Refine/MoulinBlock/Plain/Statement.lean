import Refine.MoulinBlock.Statement.Joint
import Refine.MoulinBlock.Statement.Sign
import Refine.MoulinBlock.Statement.EngineText
import Refine.MoulinBlock.Statement.Blocking
import Refine.MoulinUnaided.Spent.Statement
import Block.Plain.Statement
/-! # The whole bound on the code, and attempts of a block that meet one request

The first claim puts the bound of Block/Plain on the game of Statement/Joint, with all limits of that game. That game leaves the spent
attempts to the model. The second claim follows the code's own record, as Refine.MoulinUnaided.Spent does for a batch, whose claim Once
on the specification serves blocks as it stands. A copy of a block is outside.
The other claims are on streams, which the model takes as independent draws. They part the public signs from the engine's projections, each dither
from the other dithers and from the pads, and the entries of the zero-share from each other. No claim parts other pairs of uses or gives the streams a distribution. -/
noncomputable section
namespace Refine.MoulinBlock.Plain
section
open Common Common.Threshold _root_.Moulin
open Refine.MoulinUnaided.Wire (Wide)
open _root_.Block (Caps reduction)
open _root_.Block.Joined
open MoulinTracked.Signer (toLattices toForgery)
/-- The bound of Block.Plain.Whole, where the code gives a block's layout, its opened forms, its refusals and the later messages. -/
def Whole [Grade] (κ e : ℝ) : Prop := ∀ σ T Q Z C R n (A : Attacker Q Z C R) k M (r m : ℝ), Joint.Counted σ Q A (238 * 2 ^ 52) k M →
  Z.n ≤ 2 ^ 29 → n ≤ 2 ^ 64 → Q.resharings ≤ 2 ^ 22 → k + M ≤ 2 ^ 200 → 0 ≤ r → 0 ≤ m →
  Block.Sizes.Hard (Refused.drawn Q false Z C R) (rules n) (admitted A) r m → let B := reduction Q C (reduce Q n A)
  ∀ Y ∈ [toLattices Q.signer B + 1 / 2 ^ 4000, toForgery Q.signer B + 1 / 2 ^ 300],
    Joint.chance σ T Q (Block.Plain.early _) n A ≤ κ * Y ^ e + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * m + 1.04 / 2 ^ 66
/-- **The public signs read streams of their own.** Beside any projections that the streams of toss 1 give, they can give all signs. -/
def Apart : Prop := ∀ G (D : _root_.MoulinBlock.Engine.Scene G) f y, ∃ f', Engine.coin1 D f' = ((Engine.coin1 D f).1, y)
/-- **The whole bound carries over**, at both parameter sets. -/
def Priced : Prop := Wide → @Whole ⟨.small⟩ 1.062 0.9991 ∧ @Whole ⟨.large⟩ 1.092 0.999
end
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical
open Refine.MoulinUnaided (Reads)
open Refine.MoulinUnaided.Wire hiding PreparedIs SigningIs
/-- **Each of the two calls on a block** gives the specification's session and block, and it empties just the places that this session took. -/
def Once : Prop := ∀ [Ext], Wide → ∀ H, Reads H → ∀ p b, PreparedIs p b →
  let Spent (c : Start) (r : core.result.Result _ Abort × sign.Prepared) := let z := b.call calls c; ∃ ns, Took b z.2 z.1 ns ∧
    Ends (fun (x : _ × alloc.vec.Vec U8) z => PartyIs (·.channel) (SigningIs H b.fixed b.ch) x.1 (some z.1) ∧ bytes x.2.val = z.2) r.1 z.1 ∧
    PreparedIs r.2 z.2 ∧ ∀ n, (r.2.attempts.val.getD n none).isSome ↔ (p.attempts.val.getD n none).isSome ∧ n ∉ ns
  (∀ s y m : Slice U8, sign.Prepared.sign p s y m ⦃ Spent (.sign (bytes s.val) (bytes y.val) (bytes m.val)) ⦄) ∧
  ∀ mark (y : Slice U8), sign.Prepared.sign_key_file p mark y ⦃ Spent (.keyFile (bytes mark.bytes.val) (bytes y.val)) ⦄
/-- **Each dither reads streams of its own.** The streams under the purpose of draws can give each part of each attempt any four streams,
and four streams can give each term of each value any 16 bytes. -/
def Dithered : Prop := (∀ [set : Grade] (ε ω : Type) (O : Calls) ch (s : Blocking ε ω) kept (g : Fin 238 → Bool → ℕ → Stream),
    s.coins.key .dither ≠ none → ∃ O' : Calls, O'.hash = O.hash ∧ (∀ k p, p ≠ purpose "draw" → O'.prf k p = O.prf k p) ∧
      ∃ x, s.loadedShares O' ch kept = .ok x ∧ ∀ a, x.dithers a =
        (fun i : Fin _ => wideDraw (rowOf set.size).d₁ (g a false) i, fun i : Fin _ => wideDraw (rowOf set.size).d₂ (g a true) i)) ∧
  ∀ d (u : ℕ → ℕ → Stream), ∃ f, ∀ i, wideDraw d f i =
    ∑ t : Fin (Sampler.weights d.1 d.2).length, (Sampler.weights d.1 d.2)[t] * tableDraw (u i t) 0
/-- **Each entry of the zero-share pads one coordinate of one nonce.** -/
def Sliced : Prop := ∀ [Grade] (ε ω : Type) O ch (s : Blocking ε ω) kept x, s.loadedShares O ch kept = .ok x → kept.2.Nodup →
  let z := List.ofFn (ch.zero O "nonce-pad" [ch.dg, ch.parties.lw O] P (2816 * kept.2.length))
  ∀ k : Fin kept.2.length, (∀ c, (x.pads.1 kept.2[k]).1 c = z.getD (2816 * k + c) 0) ∧
    ∀ c, (x.pads.1 kept.2[k]).2 c = z.getD (2816 * k + 1280 + c) 0
end Refine.MoulinBlock.Plain
