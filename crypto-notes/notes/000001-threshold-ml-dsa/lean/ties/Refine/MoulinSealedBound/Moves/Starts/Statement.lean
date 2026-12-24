import Refine.MoulinSealedBound.Moves.Fresh.Statement
import MoulinMajority.Sealed.OnBytes.Moves.Starts.Counts
/-! # The sealed game on the code with resharing, with no copy and no repeated draw, counted in starts

The bounds of `Moves/Fresh/Statement`, with the counts of `Keys/Starts/Statement` in place of the cap of 2^59 steps: at most U starts over all machines, and at most V at the least honest signer (the one with the lowest index)
of the batch that the start names, refused starts included. The caps must leave room for U + 1 batches and for the attempts of V + 1 batches, so they allow U = 2^64 - 1, V = 2^59 - 1, summed over all committees, and
just under 2^78 steps. The solvers against the KEM test the goal of `Moves/Statement` with these counts of identifiers added.

Limits. Those of `Moves/Fresh/Statement` but for the cap on steps, and those of `Keys/Starts/Statement` on starts, terms and work. So 2^23 starts of key runs or about 2^59 starts of batches at one honest machine leave the premises,
and the code counts no starts. With the reduction as written the key-only term is void from about 2^53 steps over 2^23 starts of key runs and from about 2^59 over the 17 starts of one key at 17 of 25, so above 2^59 steps and at the counts of `Roomy` the claims have
content only for a reduction with indexed tables, which is not written. The counts of steps take no call. At 2^128 calls the scans of its lists alone void the sum from
about 2^25 steps and the terms of those 17 starts from about 2^44 (2^7 and 2^26 at the quantum price, for calls in superposition), with private oracles free. With no step
the relay voids the sum from about 2^110 calls on whole streams, or 2^92 in superposition. No run within these premises is shown, `Roomy` gives no figure, and its KEM
hides nothing. -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves.Starts
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sessions (types)
open Refine.Moulin (part)
open MoulinMajority.Sealed.OnBytes.Ids (Least)
open MoulinMajority.Sealed.OnBytes.Moves.Starts (few Suffices)
open Refine.MoulinSealedBound.Moves.Fresh (Sparing forgedFree)
variable {G : Setup} {α : Type}

/-- The call asks for a start. -/
def opens : Call G → Bool | .step _ _ (.inr (.open ..)) => true | _ => false
/-- The call asks for a start at the least honest signer of a batch that its bytes name. -/
def leads : Call G → Bool
  | .step i _ (.inr (.open _ task ..)) => decide (∃ ρ ρ' t y, shape (G := G) ((decodeParts task).getD []) ρ ρ' = some (t, y) ∧ Least i t) | _ => false
/-- At most U starts in all and V at a least honest signer. -/
def Few (A : Adversary G α) (U V : ℕ) : Prop := ∀ i, Law.Calls opens (A i) U ∧ Law.Calls leads (A i) V
/-- Forgery, against a classical attacker with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (T : Site) K r n M S U V A, Suits T G K → T.Codes G → Suffices G U V (n + 4 * M + G.n) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S → Sparing A S → Few A U V →
  let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run ((lift T K G _).run ((Careful.guard G _).run A))
  Careful.chance T K r forgedFree A ≤ loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) + fixedPoint c (moves m)) + collision c (moves m) +
    (checkError G + G.maxKeys / 2 ^ 146) + RealKem.addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + RealKem.kemTerm K (wire G) (few U V forgedHere) m S B + byteTerm K G (.counted n) M +
    (Gains.counted (n + 4 * M + G.n)).collide 1 (own G m) (1 / 2 ^ 512)
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S U V (A : Quantum.Attacker _ (Call G) Call.Reply Claim), Suits T G K → T.Codes G →
  Suffices G U V (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S → Sparing A.shadow S → Few A.shadow U V →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run ((Careful.guard G _).run A.shadow))
  Careful.chance T K r forgedFree A.shadow ≤ (√(loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((RealKem.unlayer K (wire G)).run B)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512) + (checkError G + G.maxKeys / 2 ^ 146) +
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire G) (few U V forgedHere) m S B)) + RealKem.rootTerm' v G c m) ^ 2 + v.collide 1 c (1 / 2 ^ 512) + byteTerm K G (.quantum n d h) M
/-- Keys and shares. -/
def Secret : Prop := ∀ (G : Setup) (T : Site) K r n M S U V pre A, Suits T G K → T.Codes G → Suffices G U V (n + 4 * M + G.n) (M + G.n) → (∀ i, Law.Calls Call.isOra (A i) n) → Paced A M S → Sparing A S → Few A U V →
  let m := M + G.n; let c := n + 4 * M + G.n + own G m; let B := (relay T K G _).run ((lift T K G _).run ((Careful.guard G _).run A))
  Careful.chance T K r found A ≤ loss G (fun κ => resigned G ((RealKem.exposing K (wire G)).run B) pre κ + fixedPoint c (moves m)) +
    RealKem.addedTerm' (.counted (n + 4 * M + G.n)) G (own G m) m + RealKem.kemTerm K (wire G) (few U V (RealKem.exposed (wire G))) m S B + byteTerm K G (.counted n) M +
    (Gains.counted (n + 4 * M + G.n)).collide 1 (own G m) (1 / 2 ^ 512)
/-- Keys and shares, against calls in superposition. -/
def SecretQuantum : Prop := ∀ (G : Setup) (T : Site) K r n d h M S U V pre (A : Quantum.Attacker _ (Call G) Call.Reply (Guess G)), Suits T G K → T.Codes G →
  Suffices G U V (3 * (n + d + h) + 4 * M + G.n) (M + G.n) → A.Caps Call.isOra 1 n d h → Paced A.shadow M S → Sparing A.shadow S → Few A.shadow U V →
  let m := M + G.n; let N := moves m + 2; let v := (Gains.quantum n d h).under (· + 2) (4 * M + G.n); let c := own G m
  let B := (relay T K G _).run ((lift T K G _).run ((Careful.guard G _).run A.shadow))
  Careful.chance T K r found A.shadow ≤ (√((loss G fun κ => resigned G ((RealKem.exposing K (wire G)).run B) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) +
    (RealKem.addedTerm' v G c m + RealKem.kemTerm K (wire G) (few U V (RealKem.exposed (wire G))) m S B)) + RealKem.rootTerm' v G c m) ^ 2 + v.collide 1 c (1 / 2 ^ 512) + byteTerm K G (.quantum n d h) M
/-- The premises on the setup and the KEM hold for two committees of 25 with threshold 17 and 8 corrupt members each, 2^23 starts of key runs, 2^64 - 1 starts in all, 2^59 - 1 at a least honest signer, 2^72 steps,
2^128 calls in superposition in 2^32 layers and 2^64 classical calls. -/
def Roomy : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (T : Site) (K : MoulinMajority.Kem), Suits T G K ∧ T.Codes G ∧
  (∀ ρ ≤ 1, #(G.members ρ) = 25 ∧ G.threshold ρ = 17 ∧ #(G.members ρ ∩ G.corrupt) = 8) ∧ G.maxKeys = 2 ^ 23 ∧ G.maxReshares = 2 ^ 64 ∧
  Suffices G (2 ^ 64 - 1) (2 ^ 59 - 1) (3 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 4 * 2 ^ 72 + G.n) (2 ^ 72 + G.n)
end Refine.MoulinSealedBound.Moves.Starts
