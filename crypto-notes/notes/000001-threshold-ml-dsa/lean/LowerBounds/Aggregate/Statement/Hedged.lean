import LowerBounds.Aggregate.Statement
/-! # The hedged signer has private nonces

FIPS 204 does not draw nonces. Its hedged signer hashes a stored seed, 32 fresh random bytes `rnd` and the digest `μ` to
a nonce seed `ρ''`, and expands the nonce of each attempt from `ρ''` and a counter. This file gives both hashes to all
parties as random oracles, with counted calls. The claim is that a scheme which is sound for this signer is sound for
the signer with private nonces, up to the chance of guessing `rnd` or `ρ''`. The stored seed need not be secret. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

/-- A deterministic program with three oracles: the challenge hash `X → C`, the seed hash `U → B` and the expansion of
nonces `V → Y`. -/
inductive Alg3 (X C U B V Y O : Type)
  | ret (o : O)
  | hash (x : X) (k : C → Alg3 X C U B V Y O)
  | seed (u : U) (k : B → Alg3 X C U B V Y O)
  | mask (v : V) (k : Y → Alg3 X C U B V Y O)

namespace Alg3
variable {X C U B V Y O O' : Type}
/-- The program with its second and third oracle answered from the tables `tb`, and `g` applied to its result. -/
def fix (tb : (U → B) × (V → Y)) (g : O → O') : Alg3 X C U B V Y O → Alg X C O'
  | ret o => .ret (g o)
  | hash x k => .ask () x fun c => (k c).fix tb g
  | seed u k => (k (tb.1 u)).fix tb g
  | mask v k => (k (tb.2 v)).fix tb g
/-- The result of the program on three fixed oracles. -/
def eval (H : X → C) (tb : (U → B) × (V → Y)) : Alg3 X C U B V Y O → O
  | ret o => o
  | hash x k => (k (H x)).eval H tb
  | seed u k => (k (tb.1 u)).eval H tb
  | mask v k => (k (tb.2 v)).eval H tb
/-- The points at which the program calls its second and third oracle. -/
def reads (H : X → C) (tb : (U → B) × (V → Y)) : Alg3 X C U B V Y O → List (U ⊕ V)
  | ret _ => []
  | hash x k => (k (H x)).reads H tb
  | seed u k => .inl u :: (k (tb.1 u)).reads H tb
  | mask v k => .inr v :: (k (tb.2 v)).reads H tb
end Alg3

/-- An aggregation scheme for hedged signers with at most `L` attempts. Stored seeds lie in `Ks`, the values `rnd` in `Rn`
and nonce seeds in `B`. The other fields are those of `Scheme`. -/
structure Hedged (K Y W C S M D Ks Rn B : Type) (N L : ℕ) where
  (Ω St Pub R : Type)
  [finΩ : Fintype Ω] [neΩ : Nonempty Ω] [finR : Fintype R] [neR : Nonempty R]
  key : Ω → Fin N → K
  stored : Ω → Fin N → Ks
  digest : Ω → Fin N → M → D
  msg : Ω → Fin N → M
  setup : Ω → Alg3 (D × W) C (Ks × Rn × D) B (B × Fin L) Y St
  shown : St → Pub
  agg : Pub → R → (Fin N → Option S) → Alg3 (D × W) C (Ks × Rn × D) B (B × Fin L) Y (List Bool)
  ver : St → List Bool → Alg3 (D × W) C (Ks × Rn × D) B (B × Fin L) Y Bool
  named : St → List Bool → Finset (Fin N)

attribute [instance] Hedged.finΩ Hedged.neΩ Hedged.finR Hedged.neR

namespace Hedged
variable {K P Y W C S M D F Ks Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Ks] [Fintype Rn] [Fintype B]
  [Nonempty Y] [Nonempty B] (G : Signer K P Y W C S) (A : Hedged K Y W C S M D Ks Rn B N L) (pick : F → M)

/-- The same scheme with the tables of the two further oracles among its coins. -/
def scheme : Scheme K W C S M D N where
  Ω := A.Ω × (Ks × Rn × D → B) × (B × Fin L → Y)
  St := A.St × (Ks × Rn × D → B) × (B × Fin L → Y)
  Pub := A.Pub × (Ks × Rn × D → B) × (B × Fin L → Y)
  R := A.R
  key ω := A.key ω.1
  digest ω := A.digest ω.1
  msg ω := A.msg ω.1
  setup ω := (A.setup ω.1).fix ω.2 (·, ω.2)
  shown st := (A.shown st.1, st.2)
  agg p r σ := (A.agg p.1 r σ).fix p.2 id
  ver st a := (A.ver st.1 a).fix st.2 id
  named st a := A.named st.1 a

/-- The coins in which signer `j` derives its nonces by hashing, from `rnd j` and the digest `d j` that it signs. -/
def derive (z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) (rnd : Fin N → Rn) (d : Fin N → D) :
    Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L :=
  { z with ys := fun j i => z.ω.2.2 (z.ω.2.1 (A.stored z.ω.1 j, rnd j, d j), i) }

/-- All calls to the two further oracles when the aggregator gets `σ` and sees the challenge oracle `H'`. -/
def allReads (ω : A.Ω) (tb : (Ks × Rn × D → B) × (B × Fin L → Y)) (H H' : D × W → C) (r : A.R)
    (σ : Fin N → Option S) : List (Ks × Rn × D ⊕ B × Fin L) :=
  let st := (A.setup ω).eval H tb
  (A.setup ω).reads H tb ++ (A.agg (A.shown st) r σ).reads H' tb ++ (A.ver st ((A.agg (A.shown st) r σ).eval H' tb)).reads H tb
/-- After a true set-up, and for any signatures and answers that the aggregator gets, set-up, aggregator and verifier
make at most `R` calls to the two further oracles. -/
def Reads (R : ℕ) : Prop := ∀ ω tb H H' r σ, (A.allReads ω tb H H' r σ).length ≤ R

variable [Fintype W] [Fintype C] [Fintype F]
/-- The two games of `Scheme.Sound`, played with hedged signers on fresh uniform values `rnd`. -/
structure Sound (T Q QV len : ℕ) (δ ε : ℝ) : Prop where
  complete : 1 - δ ≤ Pr fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) =>
    A.scheme.Succeeds G T Q QV len (A.derive p.1 p.2 (A.scheme.mu p.1.ω))
  unframed : ∀ j, (Pr fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) =>
    A.scheme.Framed G pick j (A.derive p.1 p.2 (update (A.scheme.mu p.1.ω) j (A.digest p.1.ω.1 j (pick p.1.f))))) ≤ ε
end Hedged

/-- **Hedged nonces are private.** With `R` calls to the seed hash and the expansion in all, both errors grow by at most
`ζ = N (N + R) (1/|Rn| + 1/|B|)` when the hedged signer is replaced by the signer with private nonces. -/
def Hedging : Prop :=
  ∀ {K P Y W C S M D F Ks Rn B : Type} [Fintype Y] [Fintype D] [Fintype Ks] [Fintype Rn] [Fintype B] [Fintype W]
    [Fintype C] [Fintype F] [Nonempty Y] [Nonempty B] [Nonempty Rn] [Nonempty C] [Nonempty F] {N L : ℕ}
    (G : Signer K P Y W C S) (A : Hedged K Y W C S M D Ks Rn B N L) (pick : F → M) (R T Q QV len : ℕ) (δ ε : ℝ),
    A.Reads R → A.Sound G pick T Q QV len δ ε →
    let ζ : ℝ := N * (N + R) * (1 / Fintype.card Rn + 1 / Fintype.card B)
    A.scheme.Sound G pick L T Q QV len (δ + ζ) (ε + ζ)
end LowerBounds.Aggregate
