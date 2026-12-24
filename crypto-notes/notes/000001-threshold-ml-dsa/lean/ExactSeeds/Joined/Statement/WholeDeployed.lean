import ExactSeeds.Joined.Statement.WholeCalls
import ExactSeeds.Joined.Statement.Deployed
/-! # The whole protocol: the figure at the design

The bound of `WholeAsWritten` with the numbers of `Statement.AtDesign`. The terms for the KEM, for the set-up and for `F` stay as named terms with no
figure. They hold advantages of written solvers, failures of the KEM, guesses and repeats in the set-up, and prices of reading. With
streams from AES they are the largest terms, `2⁻³⁶` to `2⁻³³` by `proofs/yedoma.md`. The caps admit `r + 1 = 2⁶⁴`, where the figure is no better
than `2⁻⁵⁶`. The forger of the standard runs the conditional draw of `rule`. The premises and limits in the headers of `Statement.Whole`,
`Statement.Keys` and `Statement.Claims` stand. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Common.Regularity
open Shares (Engine)
open SeedEngine.Setup.Setting (Serves Wire above wiredBound wiredSimulator setTerms)
open Suite
open scoped BigOperators

/-- The terms for keys: KEM and set-up with `F` under pair keys, `F` under hidden seeds and keys for covers, and the price of reading in
key generation. -/
def Suite.forKeys {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) {P : SeedEngine.Setup.Setting}
    (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool)
    (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (pairs : ℕ) (δ : ℝ) (apart : ℕ) : ℝ :=
  let A := whole Y W H C cap strong B
  wiredBound (above T S.X F A) pairs + |setTerms T S.X F Wire.opens (wiredSimulator W) {S.E.plus} A| +
    S.E.readCost m (m.steps + m.tests) δ apart

open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **The whole protocol at the design.** Key generation costs `2⁻¹²⁰` once. Each of the `r + 1` inputs for key generation multiplies the
machinery under a key, the guess of a seed, the price `η` of reading under a key, and the bracket of `AtDesign`. -/
def WholeAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (h : ∀ A, (S.J A).D.Sound) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring) (C : Finset G.H)
    (strong : Bool) (Q l l' r pairs apart : ℕ) (δ η : ℝ) (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts)
    (pre : Bytes) (solver : LowBits.Solver), P.Ok → S.Fits (matrixOf X.G .least) C (q ^ 11) → (∀ A, (S.J A).Fits A C (q ^ 11)) →
    G.Fits C (q ^ 11) → Y.Reads δ apart → B.Keeps m n pairs → m.names ≤ r + 1 → (∀ A, reading (S.J A) n δ apart ≤ η) →
    S.E.Paired l → S.E.Rings l S.X.used → m.Capped S.X → Sized S.J l' n → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
  let V := plain X .least
  let U := Γ.setting
  let B' := toOnline S.J h V C Q (toOne Y T F W X.out C r B)
  let D : Fixed.Forger := toReal X .least (LowBits.reduce V pre solver (2 ^ 38) (Online.toStock V U 813 B'))
  let hard : ℝ := Fixed.chance X .least strong false D - advantage X .least strong false D (Q + 2 ^ 38) + runsOut X .least strong false D
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical V pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm U 813 else U.term) (matrixOf X.G .least rho))
  wholeGame Y T F W X.out C Q strong B ≤ forKeys Y T F W X.out C Q strong B m pairs δ apart + 1 / 2 ^ 120 +
    (r + 1) * (1 / 2 ^ 120 + 1 / 2 ^ 127 + η + 1.07 * (hard + premises + 1 / 2 ^ 123))
end ExactSeeds.Joined
