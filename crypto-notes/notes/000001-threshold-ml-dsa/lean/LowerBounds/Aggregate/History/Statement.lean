import LowerBounds.Aggregate.Statement.MLDSA
/-! # The size bound for messages that a history picks

In `Size65` the list of messages is fixed before keys and hashes are drawn. Votes on a chain are not so: a block holds
earlier certificates, and so depends on earlier signatures and on answers of the hash. Here the list is any function of
the state that set-up leaves. Set-up holds all keys and calls all hashes, so it can play the whole history: earlier
signatures under the same keys, earlier aggregates, and a leader that picks the block from them. The signers then sign
the list on fresh coins. So a message may depend on all that came before, and not on the signatures of the aggregate.

The bound is that of `Size65`, with two changes. The calls of the history count among `Q` and `R`, at a larger factor.
The chance `κ` that two listed digests agree is a premise, since set-up reads the table of `μ` at no cost: for SHAKE256 it
needs two equal keys or a collision on 64 bytes. The field `msg` of a scheme plays no part.

The signers are hedged, with a cap and a matrix each, and all calls are classical. A deterministic key with earlier
signatures is not covered. A win of the framing party is a
forgery only if the listed message is new to its signer, as for votes that name height and round. The verifier's state
is fixed before the signers sign, so a verifier that holds later blocks or a checkpoint is outside, and so is one
aggregate over heights that build on each other. The limit `R` binds each run, so the history has a bounded length. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function

namespace Scheme
variable {K P Y W C S M D F : Type} {N : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)
  (list : A.St → Fin N → M)

/-- The same scheme on the messages `m`. -/
abbrev listed (m : Fin N → M) : Scheme K W C S M D N := { A with msg := fun _ => m }

variable [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F]
/-- The two games of `Sound`, each played on the list that the state after set-up gives. -/
structure SoundAfter (L T Q QV len : ℕ) (δ ε : ℝ) : Prop where
  complete : 1 - δ ≤ Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => (A.listed (list (A.st z))).Succeeds G T Q QV len z
  unframed : ∀ j, (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => (A.listed (list (A.st z))).Framed G pick j z) ≤ ε
/-- Two digests of that list agree with probability at most `κ`, over the world and the oracle. -/
def DistinctAfter (κ : ℝ) : Prop :=
  (Pr fun p : A.Ω × (D × W → C) => ¬ Injective fun j => A.digest p.1 j (list ((A.setup p.1).run p.2) j)) ≤ κ
/-- No guess made from the world hits the digest of the framing party's message with probability above `ν`. -/
def Fresh (ν : ℝ) : Prop :=
  ∀ j (guess : A.Ω → D), (Pr fun p : A.Ω × F => A.digest p.1 j (pick p.2) = guess p.1) ≤ ν
end Scheme

/-- **Size of an aggregate after a history.** The claim of `SizeReturned` for a list that set-up picks. The term
`ζ = N (Lβ + LQm)` pays for a call of set-up at a value that a signer draws later. -/
def SizeAfter : Prop :=
  ∀ {K P Y W C S M D F : Type} [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F]
    [Nonempty Y] [Nonempty C] [Nonempty F] {N : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)
    (list : A.St → Fin N → M) (L T Q QV len : ℕ) (δ ε κ ν m β b β' : ℝ), 0 < T → 0 ≤ m → 0 < b →
    A.SoundAfter G pick list L T Q QV len δ ε → A.DistinctAfter list κ → A.Fresh pick ν → A.Spread G m β →
    A.Returns G L b β' →
    let ζ := N * (L * β + L * Q * m)
    let p := 1 - (δ + ζ) - κ - N * (ε + ζ + (L * β + β' + L * Q * m + (Q + N) * ν))
    0 < p → Long T QV len (Real.logb 2 (1 / b)) p

namespace Hedged
variable {K P Y W C S M D F Ks Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Ks] [Fintype Rn] [Fintype B]
  [Nonempty Y] [Nonempty B] (G : Signer K P Y W C S) (A : Hedged K Y W C S M D Ks Rn B N L) (pick : F → M)
  (list : A.St → Fin N → M)

/-- The list in a run: set-up calls all three oracles, and its state gives the messages. -/
def after (z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) : Fin N → M := list (A.scheme.st z).1

variable [Fintype W] [Fintype C] [Fintype F]
/-- The two games of `Hedged.Sound` on that list, with fresh uniform values `rnd`. -/
structure SoundAfter (T Q QV len : ℕ) (δ ε : ℝ) : Prop where
  complete : 1 - δ ≤ Pr fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) =>
    (A.scheme.listed (A.after list p.1)).Succeeds G T Q QV len
      (A.derive p.1 p.2 fun j => A.digest p.1.ω.1 j (A.after list p.1 j))
  unframed : ∀ j, (Pr fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) =>
    (A.scheme.listed (A.after list p.1)).Framed G pick j
      (A.derive p.1 p.2 (update (fun l => A.digest p.1.ω.1 l (A.after list p.1 l)) j
        (A.digest p.1.ω.1 j (pick p.1.f))))) ≤ ε
end Hedged

namespace MLDSA
open Common
/-- **Size of an aggregate of ML-DSA-65 signatures after a history.** Let set-up pick the messages, let two listed digests
agree with chance at most `κ`, and let `p = 1 - δ - κ - N(ε + 2^-54) - N(2N + 4)(N + Q + R) 2^-255` be positive. Then the
conclusion of `Size65` holds: 767 bytes a named signer at one call each and `p ≥ 1/8`. -/
def Size65After : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] [Fintype Ω₀] {N L : ℕ} (A : Design M N L) (e : A.Ω ≃ World N M × Ω₀) (pick : Rho → M)
    (list : A.St → Fin N → M) (T Q QV R len : ℕ) (δ ε κ : ℝ), 0 < T → L ≤ 13107 → Injective pick → Stock A e →
    A.Reads R → A.SoundAfter signer pick list T Q QV len δ ε → A.scheme.DistinctAfter (fun st => list st.1) κ →
    let p := 1 - δ - κ - N * (ε + 1 / 2 ^ 54) - N * (2 * N + 4) * (N + Q + R) / 2 ^ 255
    0 < p → Long T QV len 6140 p ∧
      (1 / 8 ≤ p → (QV = T → 8 * 767 * T ≤ len) ∧ (QV ≤ 2 ^ 64 * T → 8 * 759 * T ≤ len))
end MLDSA
end LowerBounds.Aggregate
