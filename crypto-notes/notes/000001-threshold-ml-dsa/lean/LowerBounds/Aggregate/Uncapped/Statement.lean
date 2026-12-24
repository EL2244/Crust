import LowerBounds.Aggregate.Statement.MLDSA
/-! # The size bound for a signer that goes on past a cap

FIPS 204 advises against a cap on attempts (Appendix C). Here each signer makes its first `L ≤ 13107` attempts as in `Size65`,
and if all of them fail it goes on by any rule `more`. The rule may read all coins: the oracle, the tables of the seed hash
and of ExpandMask, the values `rnd` and the further coins of the scheme. Nothing is assumed of it. The claim is the bound of
`Size65`, with `p` lowered by `N (81/82)^L`. This is the chance that some signer fails `L` times at the pass rate of 1/82 that
`Passes65` shows. It is `N 2^-14.4` at `L = 814` and `N 2^-232` at `L = 13107`.

Two signers of the standard are such rules. One has no cap. Its counter has two bytes, and the table of ExpandMask holds the
counters 0 to 65,534, so the table for 65,535 lies among the further coins, where set-up and verifier may read it for free.
After 65,536 attempts this signer repeats itself and never returns, and the value `none` stands for that. `Standard.lean` writes
the rule out. The other stops at a cap and is asked again with a fresh `rnd`, which then lies among the further coins too.

`SucceedsOn` and `FramedOn` are the honest run and the framing party of `Scheme`, with the signatures given as arguments, so
that the signer may be any. With the capped signer's signatures they are `Succeeds` and `Framed`. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function

namespace Scheme
variable {K P Y W C S M D F : Type} {N L : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)

/-- `Succeeds`, when the signers hand in the signatures `σ`. -/
def SucceedsOn (T Q QV len : ℕ) (σ : Fin N → Option S) (z : Coins A.Ω (D × W) C A.R Y F N L) : Prop :=
  ((∀ j ∈ A.named (A.st z) (A.out z σ), (σ j).isSome) ∧ (A.ver (A.st z) (A.out z σ)).run z.H = true) ∧
    (A.trace z σ).length ≤ Q ∧ (A.vq z σ).length ≤ QV ∧ (A.out z σ).length ≤ len ∧
    T ≤ (A.named (A.st z) (A.out z σ)).card

/-- `Framed`, when signer `j` hands `s₀` to the framing party and the other signers hand in `σ`. -/
def FramedOn (j : Fin N) (s₀ : Option S) (σ : Fin N → Option S) (z : Coins A.Ω (D × W) C A.R Y F N L) : Prop :=
  ∃ s, s₀ = some s ∧ pick z.f ≠ A.msg z.ω j ∧
    let H' := update z.H (A.mu z.ω j, G.point (G.pub (A.key z.ω j)) s) (G.hash s)
    let a := (A.agg (A.shown (A.st z)) z.r (update σ j (some s))).run H'
    (A.ver (A.st z) a).run z.H = true ∧ j ∈ A.named (A.st z) a
end Scheme

namespace Hedged
variable {K P Y W C S M D F Ks Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Ks] [Fintype Rn] [Fintype B]
  [Nonempty Y] [Nonempty B] (G : Signer K P Y W C S) (A : Hedged K Y W C S M D Ks Rn B N L) (pick : F → M)

/-- Signer `j` signs the digest `d` by its first `L` attempts, on the nonces that it derived in `z`, and, if all of them fail, by
the rule `more`, which sees the coins `z` and the values `rnd`. -/
def signU (more : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → (Fin N → Rn) → Fin N → D → Option S)
    (z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) (rnd : Fin N → Rn) (j : Fin N) (d : D) : Option S :=
  (A.scheme.sigOn G z j d).or (more z rnd j d)

variable [Fintype W] [Fintype C] [Fintype F]
/-- The two games of `Hedged.Sound`, played with signers that go on by the rule `more`. Signer `i` signs the digest `d i`: its listed
one, or, for signer `j` in the framing game, the digest of the party's message. -/
structure SoundUncapped (more : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → (Fin N → Rn) → Fin N → D → Option S)
    (T Q QV len : ℕ) (δ ε : ℝ) : Prop where
  complete : 1 - δ ≤ Pr fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) =>
    let d := A.scheme.mu p.1.ω
    let z := A.derive p.1 p.2 d
    A.scheme.SucceedsOn T Q QV len (fun i => A.signU G more z p.2 i (d i)) z
  unframed : ∀ j, (Pr fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) =>
    let picked := A.digest p.1.ω.1 j (pick p.1.f)
    let d := update (A.scheme.mu p.1.ω) j picked
    let z := A.derive p.1 p.2 d
    A.scheme.FramedOn G pick j (A.signU G more z p.2 j picked) (fun i => A.signU G more z p.2 i (d i)) z) ≤ ε
end Hedged

namespace MLDSA
open Common
/-- **Size of an aggregate of ML-DSA-65 signatures, past a cap.** As `Size65`, for signers that make `L ≤ 13107` attempts and then
go on by any rule `more`. Let `p = 1 - δ - N (81/82)^L - N(ε + 2^-54) - N(N + 3)(N + Q + R) 2^-255` be positive. Then `QV ≥ T`, and
each of `T` named signers costs `6140 - log₂(QV/T)` bits. If `p ≥ 1/8`, that is 767 bytes a signer at `QV = T`, and 759 with
`QV ≤ 2^64 T`. -/
def Size65Uncapped : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] [Fintype Ω₀] {N L : ℕ} (A : Design M N L) (e : A.Ω ≃ World N M × Ω₀) (pick : Rho → M)
    (more : Coins A.scheme.Ω (Dig × W1) Seed A.scheme.R Nonce Rho N L → (Fin N → Rho) → Fin N → Dig → Option Signature)
    (T Q QV R len : ℕ) (δ ε : ℝ), 0 < T → L ≤ 13107 → Injective pick → Stock A e →
    A.Reads R → A.SoundUncapped signer pick more T Q QV len δ ε →
    let p := 1 - δ - N * (81 / 82) ^ L - N * (ε + 1 / 2 ^ 54) - N * (N + 3) * (N + Q + R) / 2 ^ 255
    0 < p → Long T QV len 6140 p ∧
      (1 / 8 ≤ p → (QV = T → 8 * 767 * T ≤ len) ∧ (QV ≤ 2 ^ 64 * T → 8 * 759 * T ≤ len))

/-- The term for the cap: below `2^-14` at 814 attempts, the least cap that FIPS 204 allows, and below `2^-232` at 13,107. -/
def CapTerm : Prop := ((81 : ℝ) / 82) ^ 814 ≤ 1 / 2 ^ 14 ∧ ((81 : ℝ) / 82) ^ 13107 ≤ 1 / 2 ^ 232
end MLDSA
end LowerBounds.Aggregate
