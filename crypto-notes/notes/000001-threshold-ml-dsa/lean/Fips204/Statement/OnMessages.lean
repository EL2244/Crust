import Fips204.Statement.External
/-! # The external functions on messages
In `External` a pre-hashed message is its identifier and digest. Algorithms 4 and 5 take the message and compute the digest. Here
the forger names messages, and PH n is any fixed function, the pre-hash function whose identifier ends in n. A forgery on messages
is a forgery on digests, or the forged message and a requested one collide under PH n. The chance of that collision is the chance
of an event in the forger's own run. No bound on it is claimed: it is an assumption on PH. The signer is hedged, loops are bounded
and forgers are classical, as in `External`. With a random H, PH does not depend on H, so it is not SHAKE256 there. Calls of
PH are not counted. `ExternalAgree` ties the steps from identifier and digest to the standard, at its cases of PH. -/
noncomputable section
namespace Fips204
open Common MeasureTheory Classical
variable {Q : Type} {V : Q → Type} (PH : Fin 256 → Bytes → Bytes)

/-- The step of Algorithms 4 and 5 from a message to its digest. Algorithms 2 and 3 have no such step. -/
def Outer.digest : Outer → Outer
  | (ctx, .inl M) => (ctx, .inl M)
  | (ctx, .inr (n, M)) => (ctx, .inr (n, PH n M))
/-- Two messages under one context and one pre-hash function differ and have one digest. -/
def Collide (x x' : Outer) : Prop :=
  ∃ ctx n M M', x = (ctx, .inr (n, M)) ∧ x' = (ctx, .inr (n, M')) ∧ M ≠ M' ∧ PH n M = PH n M'
/-- The signer of `outerHost` on the digest. The log holds the message. -/
def messageHost (X : Xof) (b : Bound) (sk : Bytes) : (c : Q ⊕ Outer) → List (Outer × Option Bytes) →
    Prog Q V (Two V (fun _ => Option Bytes) c × List (Outer × Option Bytes))
  | .inl y, log => (·, log) <$> call y
  | .inr x, log => (fun r => (r.1, (x, r.1) :: log)) <$> outerHost X b sk (.inr (x.digest PH)) []
/-- The end of a run: the public key, the forgery and the log. -/
abbrev Ending := Bytes × (Outer × Bytes) × List (Outer × Option Bytes)
/-- A run of the forger against the signer on messages. -/
def messageRun (X : Xof) (b : Bound) (keygen : Prog Q V ((Bytes × Vector R 6) × Bytes)) (B : OuterForger V) :
    Prog Q V Ending := do
  let k ← keygen
  let r ← (B k.1).serve (messageHost PH X b k.2) []
  pure (k.1.1, r)
/-- The run ends in a forgery on messages, existential or strong. -/
def Forged (strong : Bool) (X : Xof) (b : Bound) : Ending → Prop
  | (pk, (x, s), log) => (x.digest PH).Verifies X b pk s ∧ if strong then (x, some s) ∉ log else x ∉ log.map Prod.fst
/-- The forged message collides with a requested one. -/
def Collided : Ending → Prop
  | (_, (x, _), log) => ∃ e ∈ log, Collide PH x e.1
/-- The chance of an event of the run when H is a uniformly random function, and when H and G are fixed. -/
def messageChance (full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (B : OuterForger fun _ : Bytes => Long)
    (W : Xof → Ending → Prop) : ℝ :=
  (∫⁻ T, ENNReal.ofReal ((Env.fixed T).Pr
    (W (xofOf T G) <$> messageRun PH (xofOf T G) b (standard full G b T).keygen B)) ∂tables).toReal
def messageFixed (X : Xof) (b : Bound) (full : Bool) (B : OuterForger fun _ : Empty => Unit) (W : Ending → Prop) : ℝ :=
  Env.closed.Pr (W <$> messageRun PH X b (Fixed.standardAt X b full).keygen B)
/-- The forger on digests. It computes PH for each request and for the forgery. -/
def hashing (B : OuterForger V) : OuterForger V := fun pk =>
  (fun r => (r.1.digest PH, r.2)) <$> (B pk).via fun
    | .inl y => call (Sum.inl y)
    | .inr x => call (Sum.inr (x.digest PH))
/-- **Algorithms 2 to 5 on messages.** The chance of a forgery on messages lies between the chance of `inward (hashing B)` against
the internal functions and that chance plus the chance of a collision, with a random H and with fixed functions. The counts of calls
and requests do not grow. -/
def OnMessages : Prop := ∀ PH strong full b,
  (∀ G B, let m := messageChance PH full G b B (Forged PH strong · b); let i := realChance strong full G b (inward (hashing PH B))
    i ≤ m ∧ m ≤ i + messageChance PH full G b B fun _ => Collided PH) ∧
  (∀ X B, let m := messageFixed PH X b full B (Forged PH strong X b); let i := Fixed.chance X b strong full (inward (hashing PH B))
    i ≤ m ∧ m ≤ i + messageFixed PH X b full B (Collided PH)) ∧
  ∀ (Q : Type) (V : Q → Type) (o : Bool) n (B : OuterForger V), (∀ k, (B k).Calls (·.isLeft = o) n) →
    ∀ k, (inward (hashing PH B) k).Calls (·.isLeft = o) n
/-- The forger that asks for a signature on x' and hands it in for x. -/
def reuse (x x' : Outer) : OuterForger V := fun _ => (fun s : Option Bytes => (x, s.getD [])) <$> call (Sum.inr x')
/-- Control: the term for collisions is needed. On two messages that collide, `reuse` never wins against the internal functions.
At SHAKE256, SHAKE128 and the least bounds, with the first 32 bytes as the digest, it forges on messages with positive chance. -/
def CollisionForges : Prop :=
  (∀ PH x x' X b strong full, Collide PH x x' → Fixed.chance X b strong full (inward (hashing PH (reuse x x'))) = 0) ∧
  let PH : Fin 256 → Bytes → Bytes := fun _ M => M.take 32
  ∃ x x', Collide PH x x' ∧ ∀ strong, 0 < messageFixed PH real .least false (reuse x x') (Forged PH strong real .least)
end Fips204
