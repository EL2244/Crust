import Rust.MoulinBlock.Funs
import Refine.MoulinUnaided.Statement.Boxes
import Block.Joined.Layout.Rounds
/-! # The two linear maps of the nonce

src/maps.rs holds the sums along lines under the public signs of toss 1, and the mixer. A program calls each map on a party's
shares, and calls its transpose on the weights of the final check. The claims say that the first call computes the model's map
and that the second computes its adjoint, on any values that are reduced modulo P. -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Refine.MoulinUnaided.Wire (Calls calls coinOf Wide)
open _root_.Block.Joined (Coord)
open _root_.Block.Joined.Layout (signsOf)
open MoulinTracked.Lines (p18)

/-- The streams 64 to 81 of a toss, which hold the public signs. -/
def signsIn (O : Calls) (t : MoulinUnaided.Wire.Coin) : _root_.MoulinBlock.Engine.Signs := fun a j => t.stream O (64 + a) 0 j
section
variable {S : Type} [AddCommGroup S] [Module Fp S]
/-- The code lists the values on points, and then those of the first and of the second own signs. -/
def onPoint (e : Fin 4953953 → S) (p : p18.Point) : S := e (.ofNat _ (193 ^ 2 * p.1 + 193 * p.2.1 + p.2.2))
def onOwn (e : Fin 4953953 → S) (x : Fin 2 × p18.Line) : S := e (.ofNat _ (3613153 + 670400 * x.1 + x.2))
/-- The first sums of all lines, and then the second sums. -/
def sums (A : p18.Public) (e : Fin 4953953 → S) : Fin (670400 + 670400) → S :=
  Fin.append (Block.Joined.Box.short A (onPoint e) (onOwn e)) (Block.Joined.Box.long A (onPoint e) (onOwn e))
end
/-- The value m computes φ, and its transpose gives the weights t of the inputs under which each input has the weighted sum
of its outputs. -/
def Computes {L : Type} (I : program.outside.Linear L) (m : L) {a b : ℕ} (φ : (Fin a → Fp) → Fin b → Fp) : Prop :=
  (∀ (x : Slice U64) e, Below P x.val e → I.apply m x ⦃ r => Below P r.val (φ e) ⦄) ∧
  ∀ (y : Slice U64) w, Below P y.val w → I.transpose m y ⦃ r => ∃ t : Fin a → Fp, Below P r.val t ∧
    ∀ e, ∑ j, t j * e j = ∑ i, w i * φ e i ⦄

variable [X : moulin_unaided.Ext]
/-- **The sums along lines**, under the signs of any toss. -/
def Sums : Prop := ∀ toss, maps.Lines.new moulin_lines.profile.D18 toss ⦃ m =>
  Computes maps.Lines.Insts.Moulin_mpcProgramOutsideLinear m (sums (signsOf (signsIn calls (coinOf toss)))) ⦄
omit X in
/-- The value m is the model's mixer, at the places that a block keeps. -/
def IsMixer (m : maps.Mixer) : Prop := Computes maps.Mixer.Insts.Moulin_mpcProgramOutsideLinear m
  (a := 670400) (b := 670208) Block.Joined.Box.mixed
omit X in
/-- **The mixer**, on a machine with words of 64 bits. -/
def Mixes : Prop := Wide → maps.Mixer.new moulin_lines.profile.D18 ⦃ IsMixer ⦄
end Refine.MoulinBlock
