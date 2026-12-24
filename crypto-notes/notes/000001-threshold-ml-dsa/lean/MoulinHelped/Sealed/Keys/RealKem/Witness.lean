import MoulinHelped.Sealed.Keys.RealKem.Statement
import MoulinHelped.Sealed.Keys.Witness
import MoulinHelped.StandardKem.Statement
/-! # Witnesses, figures and controls for key runs of helped Moulin with a KEM that all can run

The figures put values on the terms beside the two advantages, for 256 machines only. The values 2^-174 and 2^-255 are premises that stand for ML-KEM-1024, read as its internal
functions for keys, encapsulation and decapsulation, and no claim derives them. The first is the heuristic failure rate of FIPS 203, and the second is a
premise on its hashes, which all but a share 2^-182 of the functions PRF meet (Corollary 7 of proofs/varve-padding.md, and `StandardKem/Statement`). The spread is at most 2^-256 plus the chance that the coins are not
recovered from the ciphertext, which is not the failure rate of this folder. With 2^-174 for that chance
the two figures become about 2^-54 and 2^-31 (by hand). The premise on the spread is stronger than the premise of proofs/moulin-majority.md, 2^-255 for two
equal ciphertexts, which leaves room for a
spread near 2^-127.5 and so gives no useful value here. The term for the spread is cubic in the number of machines: about 2^-100 at 2^20 machines, 2^54 steps and 2^39 ciphertexts (by hand).
The value 2^-119 for the added term is loose, and the term for runs, at least 2^-107 at these caps, stands beside it. At an advantage of ε for one key and one challenge, each many-key advantage is at most 2^47 ε and a term for early
decapsulations, at 2^39 ciphertexts among 256 machines. `RealKem/More` bounds the calls of such a solver, about 2^66 there, so that term is about 2^-142 (by hand). On this road
the term of the KEM stays under 2^-100 only for ε below about 2^-148, which a search for coins passes at about 2^108 steps of classical work (by hand). The factor 2 m n is 2^48, 2^71 and 2^76 at S = 2^31, 2^54 and 2^59, so a
quantum search on one ciphertext, 2^-94 at 2^128 steps in depth 2^32, gives 2^-46, 2^-23 and 2^-18 on this road (by hand).

Limits. The run is that of `Keys/Witness`, with its limits: all parties are honest, the oracles are chosen, the coins, the matrix, the key and all pair keys are 0 whatever decapsulation
gives, and all ciphertexts are equal. Its KEM is a stand-in whose ciphertexts show their secrets, so it meets the premises and gives no security. So the signature needs no signer, the run would pass whatever decapsulation gives, and it rests on its condition that each signer has sent its last message, which asks nothing of the helper. No run shows signing under keys
from decapsulation. No run has a corrupt
machine, so none hands a challenge on. The set-up of this run meets the premises of the bounds for one step at most. `WinsWithin` has a chance above 0 under these premises, in a run with no approval and no signing, which tests nothing of the KEM. The bound is not shown to lie below 1 there. The control on keys is a fact on single steps. No control shows a forgery or a found key under a broken KEM, and no claim bounds an
advantage of a solver from below. The search for coins leaves out the lattice problem of ML-KEM-1024, which leads against classical work. With one advantage for
each challenge to one key, each classical figure of the search loses 11.7 bits at the estimate of 262.3 bits in gates, with a call or block as 2^18 gates, and
each such void comes as many bits sooner (3.4 bits at the core-SVP estimate of 252.6 bits, with a call or block as one unit, and 14.2 bits at the 241.8 bits of
the estimator's rough setting). In depth 2^32 the search still leads, by 2.5 bits at the estimate of 245.5 bits for a quantum sieve, with a query or block as
2^21 gates. All keys together take up to 2^8 times more challenges, which costs up to 8 further bits and can put the lattice problem ahead there too (by hand,
from security/margins.md). -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.RealKem
open Classical Finset Function Common Common.Threshold
open MoulinMajority
open MoulinHelped.Sessions (types holding)
variable {G : Setup} {α : Type}

/-- The terms for failures and repeats, for n machines, M steps and S starts of key runs. -/
def slips (G : Setup) (M S : ℕ) (fail spread : ℝ) : ℝ := (2 ^ 8 * S : ℕ) * G.n * (2 * fail + 3 * secrets G M * spread)
/-- Among 256 machines at 2^54 steps, for a failure rate of 2^-174 and a spread of 2^-255: with 2^39 ciphertexts, with a start at each step, and the same at 2^59 steps. The root term
and the added term at 2^128 calls in superposition in 2^32 layers and 2^64 classical calls. -/
def Figures : Prop := ∃ G : Setup, G.n = 256 ∧ 0 < G.maxKeys ∧ Fits G (2 ^ 128 + 2 ^ 32 + 2 ^ 64) (2 ^ 54) ∧ let v := Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)
  (1 / 2 ^ 126 ≤ slips G (2 ^ 54) (2 ^ 31) (1 / 2 ^ 174) (1 / 2 ^ 255) ∧ slips G (2 ^ 54) (2 ^ 31) (1 / 2 ^ 174) (1 / 2 ^ 255) ≤ 1.01 / 2 ^ 126) ∧
  (1 / 2 ^ 103 ≤ slips G (2 ^ 54) (2 ^ 54) (1 / 2 ^ 174) (1 / 2 ^ 255) ∧ slips G (2 ^ 54) (2 ^ 54) (1 / 2 ^ 174) (1 / 2 ^ 255) ≤ 1.01 / 2 ^ 103) ∧
  (1 / 2 ^ 98 ≤ slips G (2 ^ 59) (2 ^ 59) (1 / 2 ^ 174) (1 / 2 ^ 255) ∧ slips G (2 ^ 59) (2 ^ 59) (1 / 2 ^ 174) (1 / 2 ^ 255) ≤ 1.1 / 2 ^ 98) ∧
  (1 / 2 ^ 46 ≤ rootTerm' v G (own G (2 ^ 54)) (2 ^ 54) ∧ rootTerm' v G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 45 : ℝ)) ∧
  addedTerm' v G (own G (2 ^ 54)) (2 ^ 54) ≤ (1 / 2 ^ 119 : ℝ)
/-- The term of the KEM is the two advantages and these terms. -/
def Parts : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) (α : Type) (win : Goal (layered W) α) M S A,
  kemTerm K W win M S A = advantage K W false win (2 ^ 8 * S) A + advantage K W true win (2 ^ 8 * S) A + slips G M S K.fail (spread K)
/-- The many-key advantage is at most a sum of advantages for one key and one challenge. -/
def Summed : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) (α : Type) named (win : Goal (layered W) α) m A,
  advantage K W named win m A ≤ ∑ c ∈ range m, ∑ j : Party G, K.cca ((toKem (kit K G m) c j).run ((solver K named W win).run A))
/-- The same down to the usual game of IND-CCA2 with one key, for solvers with at most e calls and an advantage of at most ε. -/
def ToStandard : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) (α : Type) named (win : Goal (layered W) α) m A (e : ℕ) (ε : ℝ),
  (∀ c < m, ∀ j, let D := (toKem (kit K G m) c j).run ((solver K named W win).run A)
    Sends (fun _ => false) D e ∧ StandardKem.standard K (StandardKem.toStandard.run D) ≤ ε) → advantage K W named win m A ≤ m * G.n * (ε + e * spread K)

/-- A network of Keys/Witness, in the scheme with the KEM. -/
def carried {K : MoulinHelped.Kem} {W : Wire G} : (x : Threshold.Move (layered W)) → Prog (Threshold.Move (real K W)) Threshold.Move.Reply x.Reply
  | .oracle z => .ask (.oracle z) .ret
  | .step i run x => .ask (.step i run x) .ret
  | .corrupt _ => pure none
  | .ideal .. => pure none
/-- All coins of encapsulations are 0. -/
def NoCoins (o : (z : Oracle G) → Oracle.Ans G z) : Prop := ∀ sv t i j, o (.inr (.coins sv t i j)) = 0
/-- Under a KEM that never fails and has the least spread, the network of Keys/Witness makes a key and ends with a valid signature on the approved
message, in a batch with a helper, where each signer has sent its fourth message, at each table with coins 0 that is akin to the chosen one. The same signature on a
message that nobody approved wins the game with a chance above 0, and the guess of the key 0 is right. -/
def Signs : Prop := ∃ (K : MoulinHelped.Kem) (G : Setup) (W : Wire G) (dec : _) (o : (z : Oracle G) → Oracle.Ans G z) (key : KeyInfo) (size : Size) (N N' : ℕ) (extra : _)
  (j : Party G) (p : ReadyBatch) (r : Request (types G Unit)), let t : Task G := .batch univ key size
  Sized K ∧ K.fail = 0 ∧ spread K = 1 / 2 ^ 256 ∧ G.Ok ∧ G.corrupt = ∅ ∧ W.Undoes dec ∧ (t.holders \ t.signers).Nonempty ∧ r.signers = t.signers ∧
  r.share = holding G Unit (formOf W).level [key] key ∧ NoCoins o ∧ ∀ o', Akin o o' → NoCoins o' → let q := (whole W dec key size N N' extra j p r).via (carried (K := K))
  ∃ y ∈ (fixed o' ((Model.static fun c => c.T - 1 : Model (real K W)).play G.corrupt fun _ => q)).support, ∃ σ ∈ y.1,
    let g := plain y.2
    Budget g.log ∧ Capped g.log ∧ Stored g.log key ∧ Excused g.log key r.msg ∧ (∀ i, (y.2.state i).2.made ≠ []) ∧
    (∀ i ∈ t.signers, ∃ a ∈ (g.state i).2.procs 1, ∃ b ∈ a.proc.memory.phases 1, b.log.length = 4) ∧
    fixed o' ((real K W).verify g.log.pub r.share.key r.msg σ) = .pure True ∧ fixed o' (exposed W (.key key 0) g) = .pure True ∧
    ∃ msg, fixed o' (forged (key, msg, σ) g) = .pure True ∧ 0 < forgery K W fun _ => (fun _ => (key, msg, σ)) <$> q
/-- In some set-up, under a KEM that never fails and has the least spread, and within the premises of `Unforgeable`, an adversary that runs the network of `Hands` in Keys/Witness and then names the moved sharing with a fixed message and
signature has a chance of a forgery above 0. -/
def WinsWithin : Prop := ∃ (K : MoulinHelped.Kem) (G : Setup) (W : Wire G) (dec : _) (N : ℕ) (old : _) (a : Claim) (n M S : ℕ),
  let A : Threshold.Adversary (real K W) Claim := fun _ => (fun _ => a) <$> (moving W dec N old).via (carried (K := K))
  Sized K ∧ K.fail = 0 ∧ spread K = 1 / 2 ^ 256 ∧ Fits G n M ∧ (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) ∧ Paced A M S ∧ G.corrupt = ∅ ∧ a.1.committee = 1 ∧ 0 < forgery K W A

/-- The key that machine i forms toward j under the name h, at the table o. -/
def formedKey (K : MoulinHelped.Kem) (o : (z : Oracle G) → Oracle.Ans G z) (i j : Party G) (h : Handle G) (b : Purse G) : PMF Dig :=
  fixed o (Prod.fst <$> (keyOf i 0 j (some h)).serve (Purse.use K i) b)
/-- Let each of two machines hold the secret of its ciphertext in the name h. If both ciphertexts decapsulate to these secrets, both ends form one key, the sum of
the two halves under the secrets. If exactly one does not, the keys differ at some table. -/
def KeysMatch : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (i j : Party G) (h : Handle G) (b b' : Purse G) (k k' : Short), i ≠ j →
  b.made.lookup (j, h.from i j) = some k → b'.made.lookup (i, h.from j i) = some k' → decaps K b.seed (h.from j i) = k' →
  (decaps K b'.seed (h.from i j) = k → ∀ o, formedKey K o i j h b = .pure (fun n => o (.inr (.half k i j h)) n ^^^ o (.inr (.half k' j i h)) n) ∧
    formedKey K o j i h b' = formedKey K o i j h b) ∧
  (decaps K b'.seed (h.from i j) ≠ k → ∃ o, formedKey K o j i h b' ≠ formedKey K o i j h b)
end MoulinHelped.Sealed.Keys.RealKem
