import MoulinUnaided.Requests.Plain.Statement
import MoulinUnaided.JoinedQuantumWire.Deep.Statement
import Moulin.IdealSigner.Statement.Stock
/-! # The figures of unaided Moulin, carried to EUF-CMA of the stock signer

The bounds named `AtStock` in Statement/Quantum, JoinedQuantum and JoinedQuantumWire cover classical forgers, but their term for two messages with one `μ` is
cubic in classical calls too, and `Passes` gives the counts from which it is above 1. The level of a stock key lies higher, near `2^186` classical calls by
the estimates of security/margins.md. Here the classical figure of Requests/Plain and the figure of JoinedQuantumWire/Deep end at the stock signer. The games, wins, caps, premises, other
terms and limits are those of the two figures. The step to the stock signer is `IdealSigner.ToStock` at `2^38` signatures, on drawn keys, nonces and matrix. Its calls
and the time of `S` are not counted here. By estimate the forgers' advantages are near 1 below both caps: from about `2^186` classical calls, and once quantum calls times layers near `2^225`. -/
noncomputable section
namespace MoulinUnaided.AtStock
open Common Common.Threshold Common.Channels Common.LowBits Moulin Classical Function MoulinUnaided.Joined
open IdealSigner (Oracle)

/-- The advantages of the two forgers of `IdealSigner.toStock`, each with `2^38` signatures of a stock signer that makes at most `L` passes. -/
def forgers (C : IdealSigner.Caps) (D : IdealSigner.Adversary) (pre : Bytes) (S : Solver) (L : ℕ) : ℝ :=
  World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38) (silent .rom ((IdealSigner.forger C).run D))) +
  World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38) (silent .rom (KeyOnly.signWith .rom pre (2 ^ 17) ((IdealSigner.finder C).run D))))
open Requests.Tries in
open OneKey (AtCaps) in
/-- **The classical figure at `2^190` calls**, for the win and under the premises of `Requests.Tries.Plain.Figure`. -/
def Classical : Prop := Always fun G Q Z C _ T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ ε ε' pre S passes, let B := screened party A
  Z.Ok C → Injective party → AtCaps Q Z L n 0 m w 0 → k ≤ 2 ^ 190 → p ≤ 2 ^ 200 → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) →
  0 ≤ ε → 0 ≤ ε' → Crossed.Hard party F₀ Ψ.prf (Requests.flat T) (game ((board G Q T L n).bearing.unanswered 4) B) (.random Oracle.law) ε ε' →
  814 ≤ passes → passes ≤ 2 ^ 64 →
  let D g := reduction Q C (atKey g C (Lists.Keys.unlist C (Requests.Tries.reduce G party F₀ B)))
  let rest := 2 ^ 38 * (ε + 3 * ε') + lattices G party F₀ B + collisions G party F₀ B + 1 / 2 ^ 68 + G / 2 ^ 71
  chance (G := G) party F₀ Ψ Plain.won A ≤ rest + 1.03 * ∑ g ∈ Finset.range G, (forgers Q.signer (D g) pre S passes + 1 / 2 ^ 170) ^ (0.9978 : ℝ)
open Joined.QuantumWire in
/-- **The quantum figure that counts layers**, at the caps of `Joined.QuantumWire.Deep.Figure`. -/
def Layers : Prop := ∀ f Q Z C R n (𝒜 : Forger f Q Z C R n) s q d h M pre S passes, Z.Ok C → Deep.Sized Q s q d h M → Counts 𝒜 s q d h M →
  814 ≤ passes → passes ≤ 2 ^ 64 →
  let x := Joined.Refused.total Q n (inEngine 𝒜.shadow) (1.02 * (forgers Q.signer (caller 𝒜.shadow) pre S passes + 1 / 2 ^ 147) ^ (0.9978 : ℝ) + 1 / 2 ^ 71)
  Joined.Refused.wireForgery f 𝒜.shadow - Joined.QuantumWire.Refused.solved 𝒜.shadow ≤ x + √x / 2 ^ 42 + 1 / 2 ^ 85
/-- The term `added` of the quantum bounds is above 1 from `2^169` classical calls on real messages, and from `2^170` over the board. -/
def Passes : Prop := ∀ Q q d h M, (2 ^ 169 ≤ h → 1 < MoulinUnaided.QuantumWire.added Q q d h M) ∧ (2 ^ 170 ≤ h → 1 < MoulinUnaided.Quantum.added Q q d h M)
end MoulinUnaided.AtStock
