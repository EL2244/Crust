import MoulinMajority.Sealed.OnBytes.Moves.Vetted.Statement
/-! # What a valid key file shows

The adversary names a stored sharing, a report, its hash and a signature on 255 and this hash under the public key of the sharing. P is any property of a report at the end of the run, such as `Reports`, and the adversary also names the hashes of committees that P reads.
It wins if the signature is valid and the report fails P, although a signing set of this key has approved the string only if a second report meets P and has the same hash. Approvals hold no report, so the adversary names the second one.
Such a file is a forgery under the key's own approvals or a collision of the hash of reports. The step keeps the counts and the gains of the adversary, so the bounds of `Moves/Statement` and `Vetted/Statement` on these forgeries apply,
with their premises and limits. The stored sharing stands for the key that the operators know. No machine reads a key file, and `Filed/CallerStatement` has a caller that does. No claim of this folder reads the byte after confirm. `Reports` holds after one store, for old sharings and for each version and old name, so a file shows no whole sharing and gives nothing for erasure.
The bounds in superposition apply in their forms by gains, for which this folder names no circuit. `ties/Refine/MoulinSealedBound/Moves/Filed/Quantum` names them for the adversary that halts behind the caller on the code alone. The collision term is about 2^-257 at 2^128 classical calls, 2^-221 at 2^128 calls in depth 2^32 and 2^59 messages, 2^-191 behind the caller, and about 2^-122 at 2^128 calls of each kind (by hand). `Witness/LastStatement` has a path that meets the goal. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Common Common.Threshold Shared.Games Moulin.Proof
variable {G : Setup} {T : Site} {K : MoulinMajority.Kem}

/-- The file, the second report, and the hashes of committees against which P reads reports. -/
structure Filing where (key : KeyInfo) (report other : Bytes) (mark : Dig) (sig : Sig) (cx : ℕ → Bytes)
def Filing.claim (a : Filing) : Claim := (a.key, 255 :: List.ofFn a.mark, a.sig)
/-- The report holds the hash of the committee, the name and the public key of a share that an honest party stored. -/
def Reports (cx : ℕ → Bytes) (g : Config (onBytes T K G)) (report : Bytes) : Prop := ∃ i run x y notes, .step i run x y notes ∈ g.log.events ∧ ∃ key ∈ y.stored, ∃ version old,
  report = encode [cx key.committee, y.name, List.ofFn key.rho, pack [(true, 1536)] (ofQ (Moulin.Engine.nth key.t)), version, old]
/-- A valid file whose report fails P, within the budget and cap. -/
def falseFile (P : (ℕ → Bytes) → Config (onBytes T K G) → Bytes → Prop) (cap : Log (layered (wire G)) → Prop) : Goal (onBytes T K G) Filing := fun a g => do
  let w := (RealKem.plain (asRead g)).log; let m := a.claim.2.1
  let u : Dig ← fn (hashIn "holds" [a.report]); let u' : Dig ← fn (hashIn "holds" [a.other])
  pure ((← (onBytes T K G).verify g.log.pub (a.key.rho, high a.key.t) m a.sig) ∧ u = a.mark ∧ Brief [a.report, a.other] ∧ Stored w a.key ∧ ¬ P a.cx g a.report ∧
    (ExcusedHere w a.key m → P a.cx g a.other ∧ u' = a.mark) ∧ Budget w ∧ cap w)
/-- The adversary, which gives its file as a forgery. -/
def claiming (A : Threshold.Adversary (onBytes T K G) Filing) : Threshold.Adversary (onBytes T K G) Claim := fun y => Filing.claim <$> A y
namespace Filed
/-- The goal, one ciphertext with two secrets, or two values under one name. -/
def orParts {α : Type} (win : Goal (onBytes T K G) α) : Goal (onBytes T K G) α := fun a g => (· ∨ RealKem.Twice K (wire G) (asRead g) ∨ Split g) <$> win a g
/-- In both games, for each adversary with gains v and at most M messages. The two events count as wins on both sides. -/
def Binds : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) P (v : Gains) M A, v.Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M →
  (Model.static fun c => c.T - 1 : Model (onBytes T K G)).adv (.random (Octet.law G)) G.corrupt (orParts (falseFile P Capped)) A ≤ reach T K forgedHere (claiming A) + v.collide 1 (M + 4) (1 / 2 ^ 512) ∧
  (vetting T K G).adv (.random (Octet.law G)) G.corrupt (orParts (falseFile P Caps)) A ≤ attain T K forgedHereFree (claiming A) + v.collide 1 (M + 4) (1 / 2 ^ 512)
/-- The step keeps calls, messages, starts and gains. -/
def Keeps : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (A : Threshold.Adversary (onBytes T K G) Filing) n M S (v : Gains),
  ((∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle (claiming A i) n) ∧ (Paced A M S → Paced (claiming A) M S ∧
    (v.Bounds Threshold.Move.isOracle A → v.Bounds Threshold.Move.isOracle (claiming A)) ∧ (v.Back Threshold.Move.isOracle A → v.Back Threshold.Move.isOracle (claiming A)))
end Filed
end MoulinMajority.Sealed.OnBytes.Moves.Making
