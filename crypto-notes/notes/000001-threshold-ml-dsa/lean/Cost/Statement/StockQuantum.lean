import Cost.Statement.Stock
import Cost.Statement.QuantumUsual
import Quantum.Lift.Statement.Gains
/-! # Stock ML-DSA-65 against quantum forgers, with counted reductions

This joins `StockFromLattices`, the quantum row and the rules on oracles in one claim, at the counts that the notes take for
quantum figures. The premises of `Cost.Statement.Circuit` on gates and on memory that is read in superposition stay outside. -/
noncomputable section
namespace Cost.Ladder
open Classical Common Common.Ladder Superposed
open Data (code)

/-- A quantum forger that is given all of `t` and asks for signatures by classical messages. -/
abbrev Oracles.Forger (O : Oracles) := Quantum.Attacker Instance O.Call O.Reply (Bytes × Sig)
/-- Around `A` the program takes at most `T` steps of its own. On each input it is a quantum program with the queries and layers of `A`,
whose live states meet `Programs`, and in the usual model it makes twice as many. -/
def Oracles.Carries (O : Oracles) (I' α' : Type) [Data I'] [Data α'] [Nonempty α'] (M : Reduction) (A : O.Forger) (n T q d h : ℕ) : Prop :=
  O.RunsProgrammed I' α' M A.shadow n T ∧ ∀ i : I', Lifted α' O.R O.library M Sum.isLeft A i (fun _ => true) 1 1 q d ∧
    Lives α' O.R O.library O.ρ (fun _ => true) M Sum.isLeft A i (O.Programs M n) (T / O.g + h) ∧
    Unrolls α' O.R O.library O.ρ Sum.isLeft M Sum.isLeft A i (2 * 1 * q) (2 * 1 * d) (T / O.g + h)
/-- **ML-DSA-65 on ideal draws, at `2^128` queries in `2^64` layers,** with `2^128` classical calls, `2^64` requests of up to `2^20` bits and 1,000 passes. -/
def StockQuantum : Prop := ∃ M₁ M₂ M₃ : Reduction, M₁.size ≤ 2 ^ 17 ∧ M₂.size ≤ 2 ^ 17 ∧ M₃.size ≤ 2 ^ 17 ∧
  ∀ (O : Oracles) (ν : (z : O.Z) → PMF (O.V z)) (A : O.Forger), O.ρ = 2050 → 0 < O.g → O.g ≤ 2 ^ 20 →
    A.Caps Sum.isLeft 1 (2 ^ 128) (2 ^ 64) (2 ^ 128) → Sends Sum.isLeft A.shadow (2 ^ 64) → O.Short A.shadow (2 ^ 20) →
    let W := World.romWith ν; let T := O.steps 1000 (2 ^ 64) (2 ^ 20)
    let e := W.mlwe65 (fun a t => O.runProgrammed _ Prop M₁ A.shadow (a, t)) + W.stmsis65 fun a t => O.runProgrammed _ _ M₂ A.shadow (a, t)
    let m := W.msis65 (O.runProgrammed _ _ M₃ A.shadow)
    T ≤ 2 ^ 104 ∧ O.Carries Instance Prop M₁ A (2 ^ 64) T (2 ^ 128) (2 ^ 64) (2 ^ 128) ∧
    O.Carries Instance World.Target M₂ A (2 ^ 64) T (2 ^ 128) (2 ^ 64) (2 ^ 128) ∧
    O.Carries (Rho × Mat) (Vec 5 Fq × Vec 6 Fq) M₃ A (2 ^ 64) T (2 ^ 128) (2 ^ 64) (2 ^ 128) ∧
    W.euf65 true 1000 A.shadow ≤ (1 + 1 / 2 ^ 100) * max 0 e + 1 / 2 ^ 185 ∧
    W.suf65 true 1000 A.shadow ≤ (1 + 1 / 2 ^ 100) * max 0 (e + m) + 1 / 2 ^ 185
/-- One slot over two inputs, with answers in the group of 256 bytes. -/
abbrev twoPoints : Quantum.Regs := { X := Fin 2, V := Out, W := Unit, K := 1 }
/-- A forger that asks for one signature and then queries the hash at two strings in one layer. -/
def probing (O : Oracles) : O.Forger :=
  ⟨twoPoints, fun z => if z = (0, 0, ()) then 1 else 0, fun _ => .ask (.inr [7]) fun _ =>
    .layer {0} (fun x => .ask (.inl (.inl [x.castLE (by decide)])) .ret) (.ret ([], ⟨[], 0, fun _ => false⟩))⟩
/-- It meets the premises, and needs its query. -/
def QuantumMet : Prop := ∀ O : Oracles, (probing O).Caps Sum.isLeft 1 (2 ^ 128) (2 ^ 64) (2 ^ 128) ∧ Sends Sum.isLeft (probing O).shadow (2 ^ 64) ∧
  O.Short (probing O).shadow (2 ^ 20) ∧ ¬ (probing O).Caps Sum.isLeft 1 0 (2 ^ 64) (2 ^ 128)
end Cost.Ladder
