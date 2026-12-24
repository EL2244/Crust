import LowerBounds.Aggregate.Seeded.Witness
import LowerBounds.Aggregate.Uncapped.Standard
/-! # The signer of FIPS 204 with its key from a seed and no cap

With the rule `wrapsS` each signer of `Size65SeededUncapped` derives its key from its seed and runs the loop of the standard
over one full period of the counter. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Common
set_option synthInstance.maxSize 2000
variable {N : ℕ} {M : Type} (A : SeededDesign M N 13107) (extra : A.Ω → Extra) (p : A.Game Rho × (Fin N → Rho))

/-- The nonce seed `ρ'' = H(K, rnd, μ)` of signer `j` on the digest `d`, where `K` comes from its key seed. -/
def nonceSeed (j : Fin N) (d : Dig) : Dig :=
  (p.1.ω.2.1 (.inr ((p.1.ω.2.1 (.inl (p.2 j))).1.2, A.rnd (A.keyed p.1 p.2).ω.1 j, d))).2

/-- **The rule of FIPS 204** for keys from seeds. -/
def wrapsS (j : Fin N) (d : Dig) : Option Signature :=
  rest (A.key (A.keyed p.1 p.2).ω.1 j) (fun w => p.1.H (d, w)) p.1.ω.2.2 (extra p.1.ω.1.2) (nonceSeed A p j d)

theorem wrapsS_eq (d : Fin N → Dig) (j : Fin N) :
    (A.scheme.sigOn signer (A.derive (A.keyed p.1 p.2) p.2 d) j (d j)).or (wrapsS A extra p j (d j)) =
      signer.sign (A.key (A.keyed p.1 p.2).ω.1 j) (fun w => p.1.H (d j, w))
        fun i : Fin 65536 => nonceAt p.1.ω.2.2 (extra p.1.ω.1.2) (nonceSeed A p j (d j)) i :=
  loop_eq ..

/-- **Witness.** Deterministic signers of the standard, with keys from seeds and no cap, meet the premises. -/
theorem pointsS_meets_standard [Fintype M] (msg : Fin N → M) (hN : N ≤ 2 ^ 20) {pick : Rho → M} (hp : Injective pick) :
    (pointsS msg Extra 13107).SoundUncapped signer pick (wrapsS _ Prod.snd) N N N (6144 * N + 384) (N / 2 ^ 53)
      (N / 2 ^ 53) := (pointsS_meets msg Extra hN hp).2.2.2.1 _
end LowerBounds.Aggregate.MLDSA
