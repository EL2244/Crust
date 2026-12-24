import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Reduction
/-! # Helped Moulin, key runs on bytes with a KEM that all can run: the claims

The scheme is in `RealKem/Layer`, the reduction and the solvers in `RealKem/Reduction`, and the terms in `ChosenMoves/Terms`. The claims are those of
`Sealed/Keys/RealKem/Statement` of helped Moulin, whose notes on the terms of the KEM, on counts and on the quantum form hold here. Its figures were computed for eight searches and
the count of secrets there. Computed again by hand for nine searches, at an assumed failure rate of 2^-174.8 and spread of 2^-255, they hold among 256 machines: at 2^54 steps, 2^31 starts, 2^23 keys and 2^128 classical calls the
terms beside ML-DSA-65 and the two advantages are about 2^-107, led by 2^-169 for each run, and a search for coins gives 2^-97 for each advantage. Each refresh takes new machines here. Among 2^15 machines, at 2^59 steps and starts, repeats cost 2^-82.4 and
failures 2^-91.8, and a solver may decapsulate 2^77 times. The sum over 2^23 keys loses 23.3 bits at an advantage of 2^-98 for each key, the chance of a search among challenges at 2^128 calls.
`ChosenMoves/Algorithm` names circuits for the reduction and the solvers behind the relay from bytes, and none for them alone. The search for coins leaves out
the lattice problem of ML-KEM-1024, which leads against classical work. With one advantage for each challenge to one key, each classical figure of the search
loses 11.7 bits at the estimate of 262.3 bits in gates, with a call or block as 2^18 gates, and each such void comes as many bits sooner (3.4 bits at the
core-SVP estimate of 252.6 bits, with a call or block as one unit, and 14.2 bits at the 241.8 bits of the estimator's rough setting). In depth 2^32 the search
still leads, by 2.5 bits at the estimate of 245.5 bits for a quantum sieve, with a query or block as 2^21 gates. All keys together take up to 2^8 times more
challenges, which costs up to 8 further bits and can put the lattice problem ahead there too (by hand, from security/margins.md). -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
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
/-- The terms of ChosenMoves/Terms, with a second search for the secret of a ciphertext. -/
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
end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
