import Sylvanite.Spec.Code.Pw.Joined
import Sylvanite.Spec.Code.Pw.Suites
import Sylvanite.Spec.Passwords.ArgonFixed
import Sylvanite.Spec.Lemmas.Math.Protocol.ConcreteSmall
/-!
Definitions for `Raid.Stretched` on the code, where the host's Argon2id is a uniform function into `digestBytes` bytes
that the adversary may call: `CodeGame.exposed` lets the adversary call it, `Setting.argon` puts `F` in its place at
the `dear` costs, and `RaidPlay.winsBoth` averages the win over Argon2id and the hash function.
-/
open ENNReal
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Final.Model Code
variable {G α : Type} {RG : G → Type}

/-- The adversary may also call the host's Argon2id. Each such call counts one; hash queries count nothing. -/
noncomputable def CodeGame.exposed {η K St SK} (ans : ∀ q : Call K St SK, η → q.Ans × η) (g : CodeGame η G RG α) :
    CodeGame η (G ⊕ Arg) (SumR RG fun _ => Bytes) α where
  σ := g.σ
  init := g.init
  step
    | .inl q, s => g.step q s
    | .inr a, s => .pure ((·, g.tick 1 s) <$> (fun h => some (ans (.hard a.1 a.2.1 a.2.2) h) : Run η Bytes))
  tick _ s := s
  judge := g.judge
  small := Sum.elim g.small fun _ => True
  refuse
    | .inl q => g.refuse q
    | .inr _ => []

variable (X : Setting)
/-- The setting with `F` for Argon2id at `dear` costs. -/
def Setting.argon (dear : Stretch → Bool) (F : ∀ a, HardOut a) : Setting :=
  { X with
    hard := fun c => if dear c then hardOf F c else X.hard c
    short := fun c s y => by split_ifs; exacts [(List.Vector.toList_length _).trans_lt (by decide), X.short c s y] }

/-- The probability that the game says yes, on average over Argon2id and the hash function. -/
noncomputable def RaidPlay.winsBoth {M : Model Bytes H} (N : M.Slices)
    (c : (∀ a, HardOut a) → (Bytes → Block) → CodeGame (Bytes × List (Option Bool)) G RG α)
    (A : Adv M (Option Bool) G RG α) : ℝ≥0∞ := mean (R := HardOut) fun F => wins N (c F) A

end Sylvanite.Impl.Pw
