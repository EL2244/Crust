import MoulinHelped.Sealed.OnBytes.ChosenMoves.Vetted.Statement
/-! # Helped Moulin: what a valid key file shows, with the description of the committee

A key file holds the bytes of a committee, a report whose first part is their hash, and a signature on 255 and the hash of the report. The adversary names a stored sharing and such a file under its public key. P is any property
of the bytes and the report at the end of the run, such as `Reports`. The adversary wins if the file is valid and fails P, although the honest parties among T members of a committee that stores this key have approved the string only if a second pair of bytes and report meets P
and has the same hash. Approvals hold no report, so the adversary names the second pair. At f = T - 1 this is one honest approval, which needs no step in a batch, so the trust in a file rests on one honest approver. Such a file is a forgery or a collision of the hashes of reports or of committees. The step keeps the counts and the gains of the adversary, so the bounds of
`ChosenMoves/Statement` and `Vetted/Statement` on these forgeries apply, with their premises and limits. The stored sharing stands for the key that the operators know. No machine reads a key file, and
`Filed/CallerStatement` has a caller that does. No claim of this folder reads the byte after confirm. `Reports` holds after one store, for old sharings and for each version and old name, so no claim says that a file shows a whole sharing or that max(T, 2 f + 1) members stored, and a file gives nothing for erasure. Machines sign key files in four rounds alone, where the specification also allows six. The stored bytes are ones that the network chose, order number included.
The bounds in superposition apply in their forms by gains, for which this folder names no circuit (`Filed/Quantum` of the tie does). The collision term is about 2^-257 at 2^128 classical calls, 2^-221 at 2^128 calls in depth 2^32 and 2^59 messages, 2^-191 behind the caller, and about 2^-122 at 2^128 calls of each kind (by hand). The terms that come with chosen keys exceed it (`Filed/CallerStatement`). `Witness/FalseStatement` has one path that meets the goal. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority Classical Common Common.Threshold Shared.Games Moulin.Proof
variable {G : Setup} {K : MoulinHelped.Kem}

/-- The known key, the bytes and the report of the file, those of an approval, the hash of the report and the signature. -/
structure Filing where (key : KeyInfo) (about report about' other : Bytes) (mark : Dig) (sig : Sig)
def Filing.claim (a : Filing) : Claim := (a.key, 255 :: List.ofFn a.mark, a.sig)
/-- The first part of a report. -/
def cohortIn (report : Bytes) : Bytes := ((decodeParts report).getD []).headD []
/-- The report holds the name and the public key of a share that an honest party stored, in the committee with these bytes. -/
def Reports (g : Config (onBytes K G)) (about report : Bytes) : Prop := ∃ i run x y notes, .step i run x y notes ∈ g.log.events ∧ y.about = about ∧ ∃ key ∈ y.stored, ∃ cohort version old,
  report = encode [cohort, y.name, List.ofFn key.rho, pack [(true, 1536)] (ofQ (Moulin.Engine.nth key.t)), version, old]
/-- A valid file that fails P, within the budget and cap. -/
def falseFile (P : Config (onBytes K G) → Bytes → Bytes → Prop) (cap : Log (layered (wire K G)) → Prop) : Goal (onBytes K G) Filing := fun a g => do
  let w := (RealKem.plain (asRead g)).log; let m := a.claim.2.1
  let u : Dig ← fn (hashIn "holds" [a.report]); let u' : Dig ← fn (hashIn "holds" [a.other])
  let c : Dig ← fn (hashIn "cohort" [a.about]); let c' : Dig ← fn (hashIn "cohort" [a.about'])
  pure ((← (onBytes K G).verify g.log.pub (a.key.rho, high a.key.t) m a.sig) ∧ (u = a.mark ∧ cohortIn a.report = List.ofFn c) ∧ Brief [a.report, a.other, a.about, a.about'] ∧ Stored w a.key ∧
    ¬ P g a.about a.report ∧ (Excused w a.key m → P g a.about' a.other ∧ u' = a.mark ∧ cohortIn a.other = List.ofFn c') ∧ Budget w ∧ cap w)
/-- The adversary, which gives its file as a forgery. -/
def claiming (A : Threshold.Adversary (onBytes K G) Filing) : Threshold.Adversary (onBytes K G) Claim := fun y => Filing.claim <$> A y
namespace Filed
/-- The goal, one ciphertext with two secrets, or two values under one name. -/
def orParts {α : Type} (win : Goal (onBytes K G) α) : Goal (onBytes K G) α := fun a g => (· ∨ RealKem.Twice K (wire K G) (asRead g) ∨ Split g) <$> win a g
/-- In both games, for each adversary with gains v and at most M messages. The two events count as wins on both sides. -/
def Binds : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) P (v : Gains) M A, v.Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M →
  (Model.static fun c => c.T - 1 : Model (onBytes K G)).adv (.random (Octet.law G)) G.corrupt (orParts (falseFile P Capped)) A ≤ reach K forged (claiming A) + v.collide 1 (7 * M + 8) (1 / 2 ^ 512) ∧
  (vetting K G).adv (.random (Octet.law G)) G.corrupt (orParts (falseFile P Caps)) A ≤ attain K forgedFree (claiming A) + v.collide 1 (7 * M + 8) (1 / 2 ^ 512)
/-- The step keeps calls, messages, starts and gains. -/
def Keeps : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (A : Threshold.Adversary (onBytes K G) Filing) n M S (v : Gains),
  ((∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle (claiming A i) n) ∧ (Paced A M S → Paced (claiming A) M S ∧
    (v.Bounds Threshold.Move.isOracle A → v.Bounds Threshold.Move.isOracle (claiming A)) ∧ (v.Back Threshold.Move.isOracle A → v.Back Threshold.Move.isOracle (claiming A)))
end Filed
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
