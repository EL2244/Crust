import MoulinUnaided.Whole.Coins.Counts
import MoulinUnaided.Whole.Coins.FromG
/-! # Keyed draws from G and their bounds

This module defines a setting that marks the draws of a game. A setting fixes the cells of G under a key and a reading
of those cells. It also defines the adversary of a setting and the program that runs this adversary in the game whose
keyed draws are fresh. Finally, it defines the caps on the adversary and the bound on its chance in the game whose
keyed draws come from G. -/
noncomputable section
namespace MoulinUnaided.Whole.Draws
open Classical Common Shared.Gauss
variable {I Q α : Type} {R : Q → Type}
/-- A setting for the game `Γ` marks the game's draws with the marking `m` over names `ι` and labels `L`. It fixes a
number `K` and a finite nonempty set `B` of cells. It also gives a reading `read` that maps a label and a distribution
on naturals to an optional map from a cell to the drawn number, with an error bound `δ`. -/
structure Setting (Γ : Game I R α) where
  (ι L B : Type) [names : Fintype ι] [cells : Fintype B] [cell : Nonempty B] (m : Marking ι L Γ) (K : ℕ)
  (read : L → PMF ℕ → Option (B → ℕ)) (δ : ℝ)
attribute [instance] Setting.names Setting.cells Setting.cell
variable {Γ : Game I R α} (S : Setting Γ)
/-- The adversary of a setting is a quantum adversary whose queries are indexed by `Q` or by a key. Its answers have the
types `With S.B S.K R`. -/
abbrev Setting.Machine := Quantum.Attacker I (Q ⊕ Key) (With S.B S.K R) α
/-- This runs the shadow of the adversary `F` through `apartG`, which gives a program for each index in `I`. The result is
the adversary in the game whose keyed draws are fresh. -/
def Setting.behind (F : S.Machine) : I → Prog Q R α := (apartG I α S.B R S.K).run F.shadow
/-- The error δ is nonnegative, and the readings satisfy Reads within δ. The setting has at most 2^100 names. There are
caps n, d and h such that F meets F.Caps under the marking marked o, with the fixed argument 1 and these caps. The
shadow of F sends at most 2^76 messages, as Sends counts them under marked o. The caps n, d and h satisfy Tabled. -/
def Setting.Capped (o : Q → Bool) (F : S.Machine) : Prop := 0 ≤ S.δ ∧ Reads S.read S.δ ∧ Fintype.card S.ι ≤ 2 ^ 100 ∧
  ∃ n d h M, F.Caps (marked o) 1 n d h ∧ Sends (marked o) F.shadow M ∧ M ≤ 2 ^ 76 ∧ Tabled n d h
def Setting.Under (F : S.Machine) (c y : ℝ) : Prop :=
  (S.m.hashed S.K S.read).chance F.shadow ≤ c + 1.002 * (y + Fintype.card S.ι * S.K * S.δ)
end MoulinUnaided.Whole.Draws
