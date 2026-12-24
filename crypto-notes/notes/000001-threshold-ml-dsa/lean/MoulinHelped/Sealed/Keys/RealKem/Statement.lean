import MoulinHelped.Sealed.Keys.RealKem.Reduction
/-! # Helped Moulin, key runs under the sealed layer with a KEM that all can run: the claims

The scheme is in `RealKem/Layer`, and the reduction and the solvers are in `RealKem/Reduction`. The premises, the budget, the caps and the first terms are
those of `Keys/Claims` and `Keys/Secret`, whose limits hold here but for those on the KEM. While each session has a good party and the caps hold, a forgery, a
key or a stored share costs a key-only forgery of stock ML-DSA-65, the terms of the layer and the terms of the KEM. A committee of N ≤ 128 parties bears f corrupt
parties with f < T and 2 f < N, at the small parameter set. A run costs 2^-169, at least 2^-102 in all at 2^59 steps and 256 machines, and guessed verdicts cost 2 M / 2^183.

*The terms of the KEM.* With S starts of key runs, honest parties make at most m = 2^8 S ciphertexts. The bound holds two advantages in IND-CCA2 for
all keys and m challenges, where the proof of Theorem B in proofs/resets-moulin-majority.md has one. It holds twice the failure rate, times m and the number n
of all machines. It holds the spread, the largest
chance of one ciphertext, times 3 m n (n^2 + 2^9 n + 2^11)(M + 1), for ciphertexts that come twice or early, where that proof has a rate of equal ciphertexts. The
search for the secret of a ciphertext is paid twice. No claim computes the failure rate, the spread or an advantage for ML-KEM, and the spread is at least 2^-256
(`MoulinHelped/StandardKem`). Coins have 32 bytes, so a search for coins gives an advantage near w c / 2^256 at classical work w for c ciphertexts to one key, and near
4 D Q c / 2^256 at Q quantum steps in depth D (by hand). One start makes at most one ciphertext to a key, so c is at most S (`PerKey` in `RealKem/OneKey`). At 2^128 steps in depth 2^32 this is 2^-63 for S = 2^31 and 2^-40 for S = 2^54 (the game of the solvers has no cap for each key and allows 2^8 times more, and the circuits' counts cost the quantum prices up to a further factor 4; all these prices take the solvers' private oracles as free), so these terms lead the terms of the layer at the budget of the figures below. No cap
of 2^39 ciphertexts is asked: S is a premise on the adversary, since a start needs no approval here and no party counts starts. With a start at each of 2^59 steps, which needs
no premise, the search costs about 2^-35 at that budget and 2^-69 at 2^128 classical steps, for each advantage (by hand). Failures and repeats then cost 2^-98 among 256 machines at the
rates 2^-174 and 2^-255, which leads the search below about 2^99 steps of classical work, and the lattice estimate below about 2^87 (2^79 over all challenges). By reading, the game meets these figures in the least committee, where the coins of
one ciphertext give a second share beside that of a corrupt party. Larger committees need several ciphertexts of one run. `RealKem/Witness` has figures, and the
steps down to one key, which cost a further factor m n.

*Counts.* M counts all steps of the adversary, its reads of the directory among them, and is at most 2^59. Work on the KEM is not counted and has no cap, so it
passes into the solvers and the forger as work of the adversary. Calls of H, moves of the reduction and calls of the solvers in their game are counted.
Calls of private oracles and work are not. The solvers decapsulate at each use of a key toward a partner, far more often than the specification does: up to about 2^66 times at 2^54 steps and 2^71 at 2^59 among 256 machines,
beyond the usual cap of 2^64 for one key.

*Quantum form.* The adversary calls the oracles in superposition and takes its steps classically, so the solvers decapsulate classically. The terms are
advantages of programs around the shadow of the adversary. `Pointwise` says that the reduction and the solvers answer a call by at most one call, and
`RealKem/Algorithm` names their circuits, which keep private oracles that no lemma trades for a standard assumption. The reduction decapsulates the named
ciphertext inside such an answer.

*Floors and ends.* First the terms of the layer alone. At 2^128 calls in 2^32 layers the root term is at least 2^-46, so each chance up to 2^-92 meets the quantum bounds. They are empty once
calls times layers reach 2^252, from about 2^169 classical calls for forgeries and 2^170 for secrets, or once classical calls times the square of quantum calls reach about 2^508 and 2^509. The classical bounds are empty from 2^255 calls. The search for coins ends the
classical bounds near 2^224 steps of work at S = 2^31 and 2^196 at S = 2^59, and the quantum bounds once steps times depth reach 2^222 and 2^194, where no
premise caps the depth of work on the KEM: D is not the count d of layers of oracle calls (by hand). The premises cap n only far above these figures: with a
start at each of
2^59 steps, each KEM pays at least 2^-69 for the spread among 2^20 machines, 2^-39 among 2^30, and 1 from 2^43 (by hand). A search among challenges (an estimate) voids a bound on forgery at the latest once keys times depth times quantum calls near 2^225 (2^113 calls at full depth for one key), or keys times classical calls 2^226.

*Not carried over.* `RealKem/Stored` bounds torn shares, but for keys whose sharings all have at most f honest holders. `StoredIsKept`, `WholeBound`, the counts in `Pointwise` of `Keys/Claims` and `Keys/Secret` and the claim at the terms of the layer alone that one
identifier gives one public key have no form here. `RealKem/More` has the claims on few forks and on the finder alone. The search for coins leaves out the
lattice problem of ML-KEM-1024, which leads against classical work. With one advantage for each challenge to one key, each classical figure of the search loses
11.7 bits at the estimate of 262.3 bits in gates, with a call or block as 2^18 gates, and each such void comes as many bits sooner (3.4 bits at the core-SVP
estimate of 252.6 bits, with a call or block as one unit, and 14.2 bits at the 241.8 bits of the estimator's rough setting). In depth 2^32 the search still
leads, by 2.5 bits at the estimate of 245.5 bits for a quantum sieve, with a query or block as 2^21 gates. All keys together take up to 2^8 times more
challenges, which costs up to 8 further bits and can put the lattice problem ahead there too (by hand, from security/margins.md). -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.RealKem
open MoulinMajority Classical Common Common.Threshold Finset
variable {G : Setup} {α : Type} (K : MoulinHelped.Kem) (W : Wire G)

/-- The largest chance of one ciphertext under a key, in the mean over keys. -/
def spread : ℝ := (mean (unif Dig) fun d => ⨆ ct, (unif Coins).toOuterMeasure {c | (K.enc (K.gen d).1 c).1 = ct}).toReal
/-- The advantage of a solver in IND-CCA2 for G.n keys and m challenges in all. -/
def advantage (named : Bool) (win : Goal (layered W) α) (m : ℕ) (A : Threshold.Adversary (real K W) α) : ℝ :=
  ManyKeys.advantage (kit K G m) ((solver K named W win).run A)
/-- The terms of the KEM for M steps, of which S start a key run: two advantages, failed decapsulations, and ciphertexts that come twice. -/
def kemTerm (win : Goal (layered W) α) (M S : ℕ) (A : Threshold.Adversary (real K W) α) : ℝ := let m := 2 ^ 8 * S
  advantage K W false win m A + advantage K W true win m A + m * G.n * (2 * K.fail + 3 * secrets G M * spread K)
/-- The terms of Keys/Statement, with a second search for the secret of a ciphertext. -/
def rootTerm' (v : Gains) (G : Setup) (c M : ℕ) : ℝ := rootTerm v G c M + v.hideX 1 c (1 / 2 ^ 256)
def addedTerm' (v : Gains) (G : Setup) (c M : ℕ) : ℝ := addedTerm v G c M + v.hideE 1 c (1 / 2 ^ 256)
variable {K W}
/-- At most M steps, of which at most S start a key run. -/
def Paced (A : Threshold.Adversary (real K W) α) (M S : ℕ) : Prop := Sends Threshold.Move.isOracle A M ∧ ∀ i, Law.Calls keyStart (A i) S
abbrev Attacker (K : MoulinHelped.Kem) (W : Wire G) (α : Type) := Quantum.Attacker (Start' K W) (Threshold.Move (real K W)) Threshold.Move.Reply α

/-- Against a classical adversary with n calls. -/
def Unforgeable : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) n M S A, Sized K → Fits G n M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Paced A M S → let c := n + own G M
  forgery K W A ≤ M / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer K W).run A)) + fixedPoint c (moves M)) + collision c (moves M) +
    addedTerm' (.counted n) G (own G M) M + kemTerm K W forged M S A
/-- Against n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) n d h M S (A : Attacker K W Claim), Sized K →
  Fits G (n + d + h) M → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let N := moves M + 2; let v := Gains.quantum n d h; let c := own G M
  Near (forgery K W A.shadow) (M / 2 ^ 183 + loss G (fun κ => World.rom.nma65 true (forgerLate G κ ((unlayer K W).run A.shadow)) +
    v.search 1 (c + 4096 * N) (1 / 2 ^ 512)) + v.collide 1 (c + 1024 * N) (1 / 2 ^ 512)) (rootTerm' v G c M)
    (addedTerm' v G c M + kemTerm K W forged M S A.shadow)
/-- Keys and shares, against a classical adversary. -/
def Secret : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) n M S pre A, Sized K → Fits G n M → (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) →
  Paced A M S → let c := n + own G M
  exposure K W A ≤ M / 2 ^ 183 + loss G (fun κ => resigned G ((exposing K W).run A) pre κ + fixedPoint c (moves M)) + addedTerm' (.counted n) G (own G M) M +
    kemTerm K W (exposed W) M S A
/-- Keys and shares, against a quantum adversary. -/
def SecretQuantum : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) n d h M S pre (A : Attacker K W (Guess G)), Sized K →
  Fits G (n + d + h) M → A.Caps Threshold.Move.isOracle 1 n d h → Paced A.shadow M S →
  let N := moves M + 2; let v := Gains.quantum n d h; let c := own G M
  Near (exposure K W A.shadow) (M / 2 ^ 183 + loss G fun κ => resigned G ((exposing K W).run A.shadow) pre κ + v.search 1 (c + 4096 * N) (1 / 2 ^ 512))
    (rootTerm' v G c M) (addedTerm' v G c M + kemTerm K W (exposed W) M S A.shadow)
/-- The reduction makes at most one call of the game's oracles for each call of the adversary beside its own, a bounded number of other moves, and at most one
test of a verdict for each step. -/
def Counted : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) n M, G.Ok →
  (∀ A, (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
    (∀ i, Law.Calls Move.isOra ((unlayer K W).run A i) (n + own G M)) ∧ Sends Move.isOra ((unlayer K W).run A) (moves M) ∧
      Probed.Tests ((unlayer K W).run A) M) ∧
  ∀ A, (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
    (∀ i, Law.Calls Move.isOra ((exposing K W).run A i) (n + own G M)) ∧ Sends Move.isOra ((exposing K W).run A) (moves M) ∧
      Probed.Tests ((exposing K W).run A) M
/-- Each solver asks for at most 2^8 challenges for each start of a key run, so the game never refuses one, and makes a bounded number of decapsulations. -/
def SolverCounted : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) (α : Type) named (win : Goal (layered W) α) M S A, G.Ok → Paced A M S → ∀ pk,
  Law.Calls (· matches .enc _) ((solver K named W win).run A pk) (2 ^ 8 * S) ∧ Law.Calls (· matches .dec ..) ((solver K named W win).run A pk) (2 ^ 3 * M * (G.n + 2 ^ 8))
/-- The reduction and the solvers answer a call of an oracle by at most one call, with no draw and no change of state. -/
def Pointwise : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (W : Wire G) (α : Type),
  (∀ fin : α → Dict G → Calls G Win, Law.Pointwise Threshold.Move.isOracle (Sum.elim Move.isOra fun _ => true) 1 (reduction K W fin).host) ∧
  ∀ named (win : Goal (layered W) α), Law.Pointwise Threshold.Move.isOracle (Sum.elim (fun _ => false) fun _ => true) 1 (solver K named W win).host
end MoulinHelped.Sealed.Keys.RealKem
