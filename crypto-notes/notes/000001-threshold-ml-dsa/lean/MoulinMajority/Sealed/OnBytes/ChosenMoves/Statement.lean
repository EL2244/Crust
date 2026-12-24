import MoulinMajority.Sealed.OnBytes.ChosenMoves.Relay
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.OwnKey.Statement
import Common.Hops.Statement.Back
/-! # The sealed game on bytes with chosen keys and resharing: the claims

The game is in `ChosenMoves/Game`. The claims, their premises, counts, terms, figures and limits are those of `OnBytes/Moves/Statement`, the figures at the work
of the solvers among them (they take indexed tables, a form that is not written, and the rounded figures in six layers for each layer stand for the eight here), for the relay of
`ChosenMoves/Relay` and the reduction and solvers of `ChosenMoves/RealKem/Reduction`, but for these points. The relay adds at most five calls for each step and none for each machine. It makes three private calls
for each call, so each call counts four times in the quantum bounds, and the term for key-only forgery is to be read at eight calls of H in eight layers for each call in superposition. The rule for lattice attacks leads at 2^23 keys, with the figures of that file. A generic search alone gives about 2^-33.8 for this term over 2^23 keys at 2^128 calls in depth 2^32, void once calls times layers reach about 2^193.9. It pays for two masks, and no term for two
committees with one hash is left. The masks cost about 2^-106 at 2^128 calls in superposition and are void from about 2^163. The term for collisions of hashes covers those of committees and is taken on 496 bits, so
in the quantum bounds it is at least 2^-103 at 2^128 classical calls, more than the masks, and void from about 2^162. Against a classical adversary these terms cost about 2^-239 at 2^128 calls and are void from about 2^247 (all by hand). The relay needs that bytes list one
committee alone (`OneCommittee`). This rests on the honest majority of each committee, and the term for two machines with one key pays for it.

Size, failure rate and spread of the KEM are read at honest keys alone. The forger and the solvers run the test of keys and encapsulation on strings of the adversary at no counted cost, so the terms are to be read for
a KEM that is cheap on all strings and shows no honest secret there. One ciphertext with two secrets wins only toward an honest party. The files `Witness`, `Forks`, `Vetted`, `Gate`, `Filed` and `Algorithm` of this folder replace those of `OnBytes/Moves`.

*Witnesses.* `ChosenMoves/Witness` shows that the premises can be met by three committees of 128 with 42 corrupt members in each, that each party of a resharing takes bytes with chosen keys, one of them the key of an honest
member of a third committee, and that false keys and hashes are refused. `Witness/StoresStatement` and `Witness/SignsStatement` have runs of six honest machines that make, move and use a key, `Witness/KeepsStatement` one that moves a key other than 0, and
`Witness/FileStatement` and `Witness/LastStatement` paths for key files and for the byte after the last reply.
`Witness/BesideStatement` has one run that moves a key to a committee with a corrupt member and a chosen key, on a path that tests no pair key. It reads no share and signs nothing. No run makes a key, signs or deals beside a corrupt member, reads kept bytes with a chosen key, moves a key twice or has a copied key.
`Witness/StartsStatement` has the starts of key generation on chosen keys, the test of keys by members and by new parties, and what a copied key bars. `Witness/PartnerStatement` has the steps toward a corrupt partner. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Common Common.Threshold Finset
open RealKem (Sized kemTerm rootTerm' addedTerm' exposed)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem}

/-- The bytes that the proof gives to committees with members differ. -/
def Site.Codes (T : Site) (G : Setup) : Prop := Set.InjOn T.index {ρ | (G.members ρ).Nonempty}
/-- Public keys have 1,568 bytes. -/
def Even (K : MoulinMajority.Kem) : Prop := ∀ x, (K.gen x).1.length = 1568
/-- The chance that two seeds give one public key. -/
def sameKey (K : MoulinMajority.Kem) : ℝ := ((unif (Dig × Dig)).toOuterMeasure {x | (K.gen x.1).1 = (K.gen x.2).1}).toReal
/-- The terms of the step to bytes, for an adversary with the gains v and M steps. -/
def byteTerm (K : MoulinMajority.Kem) (G : Setup) (v : Gains) (M : ℕ) : ℝ := 2 * v.factor 1 (8 * M) (2 ^ 496) + G.n ^ 2 * sameKey K + 1 / 2 ^ 1900
/-- The starts of key generation and resharing. -/
def keyStart : Threshold.Move (onBytes K G) → Bool
  | .step _ _ (.inr (.open _ task ..)) => ((decodeParts task).getD []).getD 1 [] ∈ [[1], [3]]
  | _ => false
/-- At most M steps, reads of the directory and requests to corrupt together, of which at most S ask to start a key run, refused ones included. -/
def Paced (A : Threshold.Adversary (onBytes K G) α) (M S : ℕ) : Prop := Sends Threshold.Move.isOracle A M ∧ ∀ i, Law.Calls keyStart (A i) S
abbrev Attacker (K : MoulinMajority.Kem) (G : Setup) (α : Type) := Quantum.Attacker (Start K G) (Threshold.Move (onBytes K G)) Threshold.Move.Reply α

/-- Forgery against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S A, Sized K → Even K → T.Codes G → Fits G (n + 5 * M) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run A
  reach K forged A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    addedTerm' (.counted (n + 5 * M)) G (own G m) m + kemTerm K (wire K G) forged m S B + byteTerm K G (.counted n) M
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Attacker K G Claim), Sized K → Even K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach K forged A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire K G) forged m S B + byteTerm K G (.quantum n d h) M)
/-- Forgery where an approval excuses a message under its own public key alone. -/
def UnforgeableHere : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S A, Sized K → Even K → T.Codes G → Fits G (n + 5 * M) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run A
  reach K forgedHere A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + addedTerm' (.counted (n + 5 * M)) G (own G m) m + kemTerm K (wire K G) forgedHere m S B + byteTerm K G (.counted n) M
def UnforgeableHereQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Attacker K G Claim), Sized K → Even K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach K forgedHere A.shadow) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire K G) forgedHere m S B + byteTerm K G (.quantum n d h) M)
/-- Keys and shares, against a classical adversary. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n M S pre A, Sized K → Even K → T.Codes G → Fits G (n + 5 * M) (M + G.n) →
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Paced A M S → let m := M + G.n; let c := n + 5 * M + own G m; let B := (relay T K G _).run A
  reach K (exposed (wire K G)) A ≤ loss G (fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + fixedPoint c (moves m)) +
    addedTerm' (.counted (n + 5 * M)) G (own G m) m + kemTerm K (wire K G) (exposed (wire K G)) m S B + byteTerm K G (.counted n) M
/-- Keys and shares, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S pre (A : Attacker K G (Guess G)), Sized K → Even K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A.shadow
  Near (reach K (exposed (wire K G)) A.shadow) (loss G fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire K G) (exposed (wire K G)) m S B + byteTerm K G (.quantum n d h) M)
/-- The quantum claims for each program that these gains bound in both directions. -/
def UnforgeableBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Threshold.Adversary (onBytes K G) Claim), Sized K → Even K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach K forged A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire K G) forged m S B + byteTerm K G (.quantum n d h) M)
/-- The same under the key's own approvals. -/
def UnforgeableHereBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S (A : Threshold.Adversary (onBytes K G) Claim), Sized K → Even K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach K forgedHere A) (loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire K G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146)) (rootTerm' v G c m)
    (addedTerm' v G c m + kemTerm K (wire K G) forgedHere m S B + byteTerm K G (.quantum n d h) M)
/-- The same on keys and shares. -/
def SecretBy : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) n d h M S pre (A : Threshold.Adversary (onBytes K G) (Guess G)), Sized K → Even K → T.Codes G →
  Fits G (4 * (n + d + h) + 5 * M) (M + G.n) → (Gains.quantum n d h).Bounds Threshold.Move.isOracle A → (Gains.quantum n d h).Back Threshold.Move.isOracle A → Paced A M S →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 3) (5 * M); let c := own G m; let B := (relay T K G _).run A
  Near (reach K (exposed (wire K G)) A) (loss G fun κ => resigned G ((RealKem.exposing K (wire K G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c m) (addedTerm' v G c m + kemTerm K (wire K G) (exposed (wire K G)) m S B + byteTerm K G (.quantum n d h) M)
/-- The relay answers a call by one call below and three private calls at most, with no draw and no change of state, and keeps the counts. -/
def Relays : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (α : Type),
  Law.Pointwise Threshold.Move.isOracle (Sum.elim Threshold.Move.isOracle fun _ => true) 4 (relay T K G α).host ∧
  (relay T K G α).Profile Threshold.Move.isOracle Threshold.Move.isOracle (· + 3) ∧
  ∀ n M S A, Paced A M S → (relay T K G α).Own Threshold.Move.isOracle (onBelow Threshold.Move.isOracle) A (5 * M) ∧
    RealKem.Paced ((relay T K G α).run A) (M + G.n) S ∧
    ((∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → ∀ i, Law.Calls Threshold.Move.isOracle ((relay T K G α).run A i) (n + 5 * M))
/-- Where the keys of honest machines differ, bytes list one committee at most. -/
def OneCommittee : Prop := ∀ (G : Setup) (pk : Party G → Bytes) y ρ ρ', G.Ok → Set.InjOn pk {j | j ∉ G.corrupt} → Lists pk y ρ → Lists pk y ρ' → ρ = ρ'
/-- What is won on bytes is won by the relay. -/
def ToProcess : Prop := ∀ (G : Setup) (T : Site) (K : MoulinMajority.Kem) (v : Gains) M, G.Ok → Even K → T.Codes G →
  (∀ A, v.Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M →
    reach K forged A ≤ RealKem.forgery K (wire K G) ((relay T K G _).run A) + byteTerm K G v M ∧
    reach K forgedHere A ≤ RealKem.forgeryHere K (wire K G) ((relay T K G _).run A) + byteTerm K G v M) ∧
  ∀ A, v.Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M →
    reach K (exposed (wire K G)) A ≤ RealKem.exposure K (wire K G) ((relay T K G _).run A) + byteTerm K G v M
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
