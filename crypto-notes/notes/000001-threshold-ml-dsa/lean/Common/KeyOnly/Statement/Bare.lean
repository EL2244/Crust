import Common.KeyOnly.Statement
/-! # A forger on a bare `μ` gives a forger on messages

With a random oracle, key-only forgery at any message representative `μ` is no easier than on messages of a fixed format. The
reduction reads a point `α ‖ r` of 64 + 768 bytes at `π(α) ‖ r`, where `π(α)` is the `μ` of the message that holds `α`. It moves the
other inputs out of the way, and needs no private oracle.

This is the last hop for a group that signs a `μ` from outside. The game of such a signer, whose forger must name an unsigned
`μ`, is not stated in these files. The matrix is uniform here and has any distribution in `Together`. `Quantum/Lift/Statement/Bare`
lifts the reduction to a quantum forger. -/
noncomputable section
namespace Common.KeyOnly
open Classical
/-- Verify_internal on a given `μ`, with the limit of 55 hints. -/
def acceptsAt {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (k : PK) (mu : Bytes) (s : Sig) : M Prop := do
  let c := sampleInBall (← hash s.ct)
  let w : High := fun i => useHint (s.h i) ((k.A.app s.z - scale c fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
  pure ((size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 (← hash (mu ++ w1Encode w))) ∧ weight s.h ≤ 55)
/-- Key-only forgery at a `μ` of the forger's choice. -/
def atMu (χ : PMF Pair) (B : Public → P (Dig × Sig)) : P Prop := do
  let k ← sample (ideal χ); let a ← B k.pub
  acceptsAt call k.pub.pk (List.ofFn a.1) a.2
/-- A one-to-one map of strings that frees the lengths `n` and 832. -/
def move (n : ℕ) (x : Bytes) : Bytes := if x.length = n ∨ x.length = 832 ∨ 2000 ≤ x.length then x ++ List.replicate 2000 0 else x
/-- The hash as the forger sees it. -/
def bend (pre tr x : Bytes) : P Out := if x.length = 832 then do
    let y ← call (tr ++ (pre ++ x.take 64)); call (take 64 y ++ x.drop 64)
  else call (move (128 + pre.length) x)
/-- The forger on messages that begin with `pre`, such as the context field of FIPS 204. -/
def toMessage (pre : Bytes) (B : Public → P (Dig × Sig)) (k : Public) : P (Bytes × Sig) := do
  let o ← call k.pk.encode; let a ← (B k).via (bend pre (take 64 o))
  pure (pre ++ List.ofFn a.1, a.2)
/-- The gain `factor` pays for a collision of `π`. It does not read the depth of quantum queries. -/
def Bare : Prop := ∀ (χ : PMF Pair) (pre : Bytes) (B : Public → P (Dig × Sig)) (v : Gains), pre.length < 704 →
  v.Bounds (fun _ => true) B → Pr (atMu χ B) ≤ World.rom.nma true χ 55 (toMessage pre B) + v.factor 1 2 (2 ^ 512)
/-- The stock verifier is `acceptsAt` at the digest of the message, and the reduction makes two calls for each call of the forger, and one more. -/
def BareCosts : Prop :=
  (∀ k msg s, (accepts call 55 k msg s : P Prop) = digest call k msg >>= fun mu => acceptsAt call k mu s) ∧
  ∀ pre (B : Public → P (Dig × Sig)) q, (∀ k, (B k).Calls (fun _ => true) q) →
    ∀ k, (toMessage pre B k).Calls (fun _ => true) (2 * q + 1)
end Common.KeyOnly
