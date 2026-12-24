import Block.Refused.Joined.Statement
import Block.Refused.Late.Statement
/-! # The joined bounds at the sizes of the note

`proofs/block-sessions.md` reads its bound at `2^52` blocks, `2^64` runs and `2^22` resharings, and the running example is 17 of 25 with 16
corrupt parties. These claims put the bounds on the lattice engine at these sizes, for the win that no command to reshare voids, which is
at least the win of `Block.Joined` and of `Block.Late.Joined`. `Priced` counts the engine's advantages. It bounds none of them. -/
noncomputable section
namespace Block.Sizes
open Common Common.Threshold Moulin Finset Classical
open MoulinBlock.Engine (After Face Rules Crs forCk forRk forUk forSk)
open Moulin.Engine (learning Q Q0)
open MoulinTracked.Signer (toLattices toForgery)
open Block.Joined

/-- Two committees of 25 parties at `T = 17`: the parties 0 to 24, and 9 to 33. -/
def twice : Members := ⟨50, fun j => j / 25, fun j => j % 25 + 9 * (j / 25), fun _ => 17⟩
/-- **The premise on committees holds at 17 of 25** with the 16 corrupt parties 9 to 24, which sit in both committees. It fails with one more. -/
def Fits : Prop := ∀ [Params], twice.Ok (Icc 9 24) ∧ ¬ twice.Ok (Icc 8 24) ∧
  ∀ ρ < 2, #(twice.com ρ).parties = 25 ∧ #{i ∈ (twice.com ρ).parties | i ∈ Icc 9 24} = 16
/-- **The figures at `2^64` runs for blocks that hold `2^60` attempts**, counted from round 1 and from round 4. -/
def AtCaps : Prop :=
  (@Joined.Refused.InNumbers .small (2 ^ 60) 1.06 0.9991 64 1.0012 66 ∧ @Joined.Refused.InNumbers .large (2 ^ 60) 1.09 0.999 64 1.0012 66) ∧
  Late.Joined.Refused.InNumbers .five (2 ^ 60) 2.71 0.9991 64 1.0012 66 ∧ Late.Joined.Refused.InNumbers .six (2 ^ 60) 2.41 0.999 64 1.0012 66
/-- Each solver of the engine around `A` has an advantage of at most `r` on ring-LWE and `m` on module-LWE. -/
def Hard {G : Engine.Setup} {F : Face G} {α : Type} (K : After F α) (ρ : Rules G)
    (A : F.I × Crs G → Prog (MoulinBlock.Engine.Move F) MoulinBlock.Engine.Move.Reply α) (r m : ℝ) : Prop :=
  (∀ n < 32 * G.n, learning 16 Q0 6 6 ((K.forTrapdoor ρ n).run A) ≤ m) ∧ ∀ i < ρ.nb, ∀ back,
    (∀ j ∉ G.C, learning 16 Q0 6 38 ((K.solving ρ i back (forRk j)).run A) ≤ m) ∧ learning 1 Q 1 3 ((K.solving ρ i back forCk).run A) ≤ r ∧
    learning 1 Q 1 1 ((K.solving ρ i back forUk).run A) ≤ r ∧ learning 1 Q 1 657 ((K.solving ρ i back forSk).run A) ≤ r
/-- The whole bound at these sizes, with up to `2^29` memberships, which `2^22` committees of 128 fill, and up to `2^200` calls and moves. -/
def Whole [Params] (κ e : ℝ) : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) k M (r m : ℝ), Z.Ok C →
  Z.n ≤ 2 ^ 29 → n ≤ 2 ^ 64 → Q.resharings ≤ 2 ^ 22 → Q.blocks ≤ 2 ^ 52 → Q.attempts ≤ 2 ^ 60 → Q.names = 1 →
  (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M → k + M ≤ 2 ^ 200 → 0 ≤ r → 0 ≤ m →
  Hard (Joined.Refused.drawn Q false Z C R) (rules n) (admitted A) r m → let B := reduction Q C (reduce Q n A)
  ∀ Y ∈ [toLattices Q.signer B + 1 / 2 ^ 4000, toForgery Q.signer B + 1 / 2 ^ 300],
    Joined.Refused.forgery Q n A ≤ κ * Y ^ e + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * m + 1.04 / 2 ^ 66
/-- **Ring-LWE enters with a factor under `2^66.6` and module-LWE with one under `2^94.01`**, and the rest is under `2^-65.9`. -/
def Priced : Prop := @Whole .small 1.062 0.9991 ∧ @Whole .large 1.092 0.999
end Block.Sizes
