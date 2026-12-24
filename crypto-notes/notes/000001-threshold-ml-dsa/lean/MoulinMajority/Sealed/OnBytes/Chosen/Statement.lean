import MoulinMajority.Sealed.OnBytes.Chosen.Relay
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.OwnKey.Statement
import Common.Hops.Statement.Back
/-! # The sealed game on bytes with chosen keys: the claims

The game is in `Chosen/Game`. The claims, their premises, counts, terms, figures and limits are those of `OnBytes/Keys/Statement`, for the relay of `Chosen/Relay` and the reduction and solvers of
`Chosen/RealKem/Reduction`, which read no seed of a corrupt machine but to hand it over. Size, failure rate and spread of the KEM are read at honest keys alone. The term for collisions covers the hash of the
committee too. The forger and the solvers run the test of keys and encapsulation on strings of the adversary at no counted cost, so the terms are to be read for a KEM that is cheap on all strings and
shows no honest secret there. One ciphertext with two secrets wins only toward an honest member.

*Witnesses.* `Chosen/Witness` meets the premises among 128 members with threshold 86 and 42 corrupt. The runs to stored shares, to a signature and to a win have no corrupt machine. `Witness/BesideStatement` stores beside
one corrupt member with a chosen key, on a path that tests no pair key, and no run signs beside one. These runs meet `Fits` at no count that the bounds ask, those that store read no word that a machine sends, and none separates the two goals on forgery. `Chosen/Forks` and
`Chosen/Algorithm` replace the files of these names. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Common Common.Threshold Finset
open RealKem (Sized kemTerm rootTerm' addedTerm' exposed)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

/-- The starts of key generation. -/
def keyStart : Threshold.Move (onBytes T K G) → Bool
  | .step _ _ (.inr (.open _ task ..)) => ((decodeParts task).getD []).getD 1 [] = [1]
  | _ => false
/-- At most M steps, reads of the directory and requests to corrupt together, of which at most S ask to start a key generation, refused ones included. -/
def Paced (A : Threshold.Adversary (onBytes T K G) α) (M S : ℕ) : Prop := Sends Threshold.Move.isOracle A M ∧ ∀ i, Law.Calls keyStart (A i) S
abbrev Attacker (T : Site) (K : MoulinMajority.Kem) (G : Setup) (α : Type) := Quantum.Attacker (Start T K G) (Threshold.Move (onBytes T K G)) Threshold.Move.Reply α

/-- Forgery against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S A, Sized K → Fits G (n + 4 * M) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run A
  reach T K forged A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (T.wire K)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    addedTerm' (.counted (n + 4 * M)) G (own G m) m + kemTerm K (T.wire K) forged m S B + 1 / 2 ^ 1900
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Attacker T K G Claim), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach T K forged A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (T.wire K)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (T.wire K) forged m S B + 1 / 2 ^ 1900)
/-- Forgery where an approval excuses a message under its own public key alone. -/
def UnforgeableHere : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S A, Sized K → Fits G (n + 4 * M) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run A
  reach T K forgedHere A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (T.wire K)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + addedTerm' (.counted (n + 4 * M)) G (own G m) m + kemTerm K (T.wire K) forgedHere m S B + 1 / 2 ^ 1900
def UnforgeableHereQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Attacker T K G Claim), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach T K forgedHere A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (T.wire K)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (T.wire K) forgedHere m S B + 1 / 2 ^ 1900)
/-- Keys and shares, against a classical adversary. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S pre A, Sized K → Fits G (n + 4 * M) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 4 * M + own G m; let B := (relay T K G _).run A
  reach T K (exposed (T.wire K)) A ≤ loss G (fun κ => resigned G ((RealKem.exposing K (T.wire K)).run B) pre κ + fixedPoint c (moves m)) +
    addedTerm' (.counted (n + 4 * M)) G (own G m) m + kemTerm K (T.wire K) (exposed (T.wire K)) m S B + 1 / 2 ^ 1900
/-- Keys and shares, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S pre (A : Attacker T K G (Guess G)), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach T K (exposed (T.wire K)) A.shadow) (loss G fun κ => resigned G ((RealKem.exposing K (T.wire K)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (T.wire K) (exposed (T.wire K)) m S B + 1 / 2 ^ 1900)
/-- The quantum claims for each program that these gains bound in both directions. -/
def UnforgeableBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Threshold.Adversary (onBytes T K G) Claim), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach T K forged A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (T.wire K)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (T.wire K) forged m S B + 1 / 2 ^ 1900)
/-- The same under the key's own approvals. -/
def UnforgeableHereBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Threshold.Adversary (onBytes T K G) Claim), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach T K forgedHere A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (T.wire K)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (T.wire K) forgedHere m S B + 1 / 2 ^ 1900)
/-- The same on keys and shares. -/
def SecretBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S pre (A : Threshold.Adversary (onBytes T K G) (Guess G)), Sized K →
  Fits G (2 * (n + d + h) + 4 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 1) (4 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach T K (exposed (T.wire K)) A) (loss G fun κ => resigned G ((RealKem.exposing K (T.wire K)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (T.wire K) (exposed (T.wire K)) m S B + 1 / 2 ^ 1900)
/-- The relay answers a call by one call below and one private call at most, with no draw and no change of state, and keeps the counts. -/
def Relays : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Threshold.Move.isOracle fun _ => true) 2 (relay T K G α).host ∧
  (relay T K G α).Profile Threshold.Move.isOracle Threshold.Move.isOracle (· + 1) ∧
  ∀ n M S A, Paced A M S → (relay T K G α).Own Threshold.Move.isOracle (onBelow Threshold.Move.isOracle) A (4 * M) ∧
    RealKem.Paced ((relay T K G α).run A) (M + G.n) S ∧
    ((∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle ((relay T K G α).run A i) (n + 4 * M))
/-- What is won on bytes is won by the relay. -/
def ToProcess : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem), G.Ok →
  (∀ A, reach T K forged A ≤ RealKem.forgery K (T.wire K) ((relay T K G _).run A) + 1 / 2 ^ 1900) ∧
  (∀ A, reach T K forgedHere A ≤ RealKem.forgeryHere K (T.wire K) ((relay T K G _).run A) + 1 / 2 ^ 1900) ∧
  ∀ A, reach T K (exposed (T.wire K)) A ≤ RealKem.exposure K (T.wire K) ((relay T K G _).run A) + 1 / 2 ^ 1900
end MoulinMajority.Sealed.OnBytes.Chosen.Making
