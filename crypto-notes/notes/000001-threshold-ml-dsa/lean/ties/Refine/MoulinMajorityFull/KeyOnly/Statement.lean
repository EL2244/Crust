import Refine.MoulinMajorityFull.Solvers.Statement
import MoulinMajority.Statement
/-! # The bound on code from forgery of ML-DSA-65

The bounds on the translated Signer rest on MLWE and SelfTargetMSIS. This file states them from key-only forgery of ML-DSA-65 with
all of t shown, and from EUF-CMA of the internal signer under the standard's public key, as `MoulinMajority/Statement` does over ideal
channels. Solvers.Claims states the claims on the translated Signer. The premises, stops and limits are those of Main.Signer,
among them 64-bit words, the laws on the outside class, under 2^52 moves, and quantum depth at most 2^32. A program that refuses
each start meets the claims too. So their content rests on the lemmas that keep the code in step with the game: keeps_signer for
the first verdict, and for the other three the lemmas that KeyOnly.transfers cites.

*The form to cite.* `KeyOnlyAtCircuits` reads both bounds at named circuits over the light simulator, for quantum and for
classical attackers, with the counts, heavy steps and limits of Solvers.Statement. `KeyOnlyOnCode` is a step toward it. It names
the forgers of `MoulinMajority/Statement` around a classical attacker, over the simulator that draws for all pairs of the setup. The two
steps below the forger and the finder add no private oracle and no data, as aroundH shows, and their calls of H count as classical
calls. The signer, Encaps and Decaps are called classically, and these calls are not among the counts of a circuit. Neither are
the calls of H that the signer makes in its game.

*The problems.* They are the games of `Common/Hardness`: the internal signer and verifier of FIPS 204 on any byte string in place
of the formatted message M', with drawn keys and nonces, a random H and a uniform matrix. So a forgery may use a string that the
standard's outer functions never form. A false certificate does, since its message starts with the byte 255. The theorems
derived, derivedQuantum and fixedForward of `Fips204.Main` take the step to derived keys and nonces over the matrix of ExpandA, in
a model of their own, and they are not composed with these claims. Neither is a step to the outer functions or to SHAKE. The
solver against ML-KEM is that of Solvers.Statement, behind the relay that trims the output. Its game has up to 2^20 keys and 2^39
challenges, a factor of 2^59 from one key, and solvers_named counts its calls in that game. The KEM is a parameter, and no theorem
ties it to FIPS 203.

*The trimmed output.* The stock verifier refuses a signature with more than 55 hints, and the verdicts on code set no such limit.
So each verdict is read at the trimmed output, whose test counts hints. It leaves out a forgery or a certificate with more than 55
hints. If the flag all is false, it also leaves out a key or a share. The parts of a verdict that read no output, and a call that
does not return, count as before. A signature is given decoded. No term pays for a SampleInBall past 256 bytes (KeyOnly.Stock has
one) or an ExpandA past 1,344 bytes.

*Counts.* For an attacker with h classical calls the bound is taken at h + own M, which adds the relay's own calls. The calls of
the layers below are inside the constants. Keys and shares lead to a second forger, which finds the key and signs with it in at
most 2^17 passes. The step to EUF-CMA asks for 2^38 signatures and solves linear inequalities, and this work is not counted. The
claims hold for each solver S. None is written out, and `Common/LowBits/Statement` argues that an exact solver of linear programs
serves. The term 2^-170 pays for these two steps and for one search.

*Values.* No theorem bounds the advantages. `KeyOnlyValues` gives the floor 2^-82 and values at stated advantages, which are
conditions and not estimates. One advantage for 2^23 keys empties the bound from 2^-23. Plain guessing of hash values sets how low
a condition can lie (the usual estimate, not proved). At 2^129 classical calls it gives about 2^-96 at one key, among 2^225
challenges, and 2^-88 against ML-KEM, among 2^39 ciphertexts. The circuits make up to twice these calls. At 2^130 quantum calls in
depth 2^34, the counts of the circuits at q = 2^128 and d = 2^32, it gives about 2^-61 and 2^-53. The stated advantages lie above
these numbers, and most lie below the estimates for lattice attacks. By the linear rule of security/margins.md, a heuristic that counts gates, these are about
2^-56 for one key of ML-DSA-65 and 2^-76 for ML-KEM-1024 among 2^39 ciphertexts at 2^129 classical calls, and 2^-40 for one key of ML-DSA-65 at the 2^130
quantum calls of the circuits, which empties the bound for 2^23 keys from about q = 2^145. The stated advantages against ML-KEM take the game with many keys as
the assumption, and a sum of 2^59 advantages from one key and
one challenge would pass them. At the rate of plain guessing one assumed advantage for all keys empties the bound once d q times the number of keys
nears 2^221, and the caps allow 2^235. -/
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup}

/-- A signature counts with at most 55 hints, as the stock verifier asks. A key or a share counts if the flag all is true. -/
def Named.Counts (all : Bool) : Named G → Prop
  | .inl (.forged _ _ _ σ) | .inr (.inl (_, σ)) | .inr (.inr (_, _, σ)) => weight σ.h ≤ 55
  | _ => all
/-- An output that does not count becomes a certificate on the empty string, which is no report. -/
def Named.trim (all : Bool) (o : Named G) : Named G := if o.Counts all then o else .inr (.inl ([], noSig))
variable (k : Kit G) (N : ℕ) (all : Bool) (A : Attacker G (Named G))
/-- The attacker behind the relay and the layer of approvals, where the relay first trims the output. -/
def trimmedFront : ByteAdversary G (Approvals.LayerOutput G (End G)) := front k 0 (adversaryBy k N (fun o => finCombined (o.trim all)) A)
/-- The same over ideal channels, with the win that goes to the solvers. -/
def trimmedIdeal : Adversary G Win := MoulinMajority.reduced (k := k) fun i => (·.2.1.2) <$> trimmedFront k N all A i
/-- The programs that forge under key number κ with no signature: the forger and, if keys and shares count, the signer of a random
message with the prefix pre. -/
def forgers (κ : ℕ) (pre : Bytes) : List (Ladder.KeyOnly .rom) :=
  KeyOnly.forger G.caps (KeyOnly.inner G all κ (trimmedIdeal k N all A)) :: if all then [signer G κ (trimmedIdeal k N all A) pre] else []
/-- The bound for q quantum calls in depth d and h classical calls, with the advantage Z against ML-KEM and adv κ for key κ. -/
def keyOnlyBound (G : Setup) (q d h Z : ℝ) (adv : ℕ → ℝ) : ℝ := (2.001 * √(d * q / 2 ^ 254) + 1 / 2 ^ 160 +
  √(Z + h / 2 ^ 254 + 1 / 2 ^ 82 + ∑ κ ∈ range G.maxKeys, (1.07 * adv κ ^ (511 / 512 : ℝ) + 1 / 2 ^ 133))) ^ 2
/-- The bound as the claims take it, with 2^-92 added, is at most x. This holds for q quantum calls in depth d with d q ≤ Q, up to
2^129 classical calls with the relay's, up to R keys, Z up to z, and up to y for the forgers of one key together. The added term
covers the stops if two uniform seeds give one host key with chance at most 2^-200 (StockStops in KeyOnly.Stock), which the claims
of this file do not take as a premise. -/
def KeyOnlyBelow (Q R : ℕ) (y z x : ℝ) : Prop := ∀ (G : Setup) (q d h Z : ℝ) (adv : ℕ → ℝ), d * q ≤ Q → h ≤ 2 ^ 129 → G.maxKeys ≤ R →
  Z ≤ z → (∀ κ, 0 ≤ adv κ ∧ adv κ ≤ y) → keyOnlyBound G q d h Z (fun κ => adv κ + 1 / 2 ^ 170) + 1 / 2 ^ 92 ≤ x
/-- The bound is never below the sum of 2^-82, the advantage against ML-KEM and the advantages over the keys, nor below 2^-40 at the
caps on quantum calls. The four rows are values for classical attackers and for 2^128 quantum calls in depth 2^32, at 2^23 keys
and at one key. -/
structure KeyOnlyValues : Prop where
  floor : ∀ (G : Setup) (q d h Z : ℝ) (adv : ℕ → ℝ), 0 ≤ h → 0 ≤ Z → (∀ κ, 0 ≤ adv κ ∧ adv κ ≤ 1) →
    1 / 2 ^ 82 + Z + ∑ κ ∈ range G.maxKeys, adv κ ≤ keyOnlyBound G q d h Z adv
  floorAtCaps : ∀ (G : Setup) (h Z : ℝ) (adv : ℕ → ℝ), 1 / 2 ^ 40 ≤ keyOnlyBound G (2 ^ 180) (2 ^ 32) h Z adv
  classical : KeyOnlyBelow 0 (2 ^ 23) (1 / 2 ^ 92) (1 / 2 ^ 84) (1 / 2 ^ 68)
  classicalOneKey : KeyOnlyBelow 0 1 (1 / 2 ^ 92) (1 / 2 ^ 84) (1.26 / 2 ^ 82)
  quantum : KeyOnlyBelow (2 ^ 160) (2 ^ 23) (1 / 2 ^ 56) (1 / 2 ^ 48) (1 / 2 ^ 32)
  quantumOneKey : KeyOnlyBelow (2 ^ 160) 1 (1 / 2 ^ 56) (1 / 2 ^ 48) (1.01 / 2 ^ 48)
/-- The number c is bounded by key-only forgery, and by EUF-CMA of the internal signer with at most L passes of its loop, for any
solver S of linear inequalities and any prefix pre' of the messages that are sent to the signer. -/
def UnderKeyOnly (c : ℝ) (q d h : ℕ) (stop : ℝ) : Prop := ∀ pre,
  let Z := ManyKeys.advantage k ((safe k false).run ((probed k 0).run (trimmedFront k N all A)))
  c ≤ keyOnlyBound G q d h Z (fun κ => ((forgers k N all A κ pre).map (World.rom.nma65 true)).sum + 1 / 2 ^ 170) + stop ∧
  ∀ L pre' S, 814 ≤ L → L ≤ 2 ^ 64 → c ≤ keyOnlyBound G q d h Z (fun κ => ((forgers k N all A κ pre).map fun F =>
    World.rom.euf65 false L (LowBits.reduce .rom pre' S (2 ^ 38) (LowBits.silent .rom F))).sum + 1 / 2 ^ 170) + stop
/-- These bounds hold for the chance of the verdict win at the trimmed output, or of a broken world. -/
def KeyOnlyAt (win : Verdict) (P : Program G) (r : Rest) (q d h : ℕ) (stop : ℝ) : Prop :=
  ∀ all, UnderKeyOnly k N all A (chance k N P r (fun g o w => win k g (o.trim all) w) A) q d h stop
/-- The claim for classical attackers, under the premises of the bound at level 0. -/
def KeyOnlyOnCode (win : Verdict) (N : ℕ) (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok →
    k.Takes → Caps k (sent M) → Reach k M → ∀ r (A : Attacker G (Named G)) h, (∀ i, Law.Calls Move.isOra (A i) h) →
  h + own M ≤ 2 ^ 180 → Sends Move.isOra A M → KeyOnlyAt k N A win (P G) r 0 0 (h + own M) (stops (Gains.counted h) M + clashes k)

/-! ## Circuits -/
section
variable {I J α β σ Q' : Type} {R' : Q' → Type}
/-- Classical code before and after a program on H, as a layer that passes each call of H on as the call g. -/
def aroundH (g : Bytes → Prog Q' R' Common.Out) (pre : J → Prog Q' R' (I × σ)) (post : α → σ → Prog Q' R' β) :
    Layer I (fun _ : Bytes => Common.Out) α J R' β where
  σ := σ
  Z := Empty
  V := Nothing
  ν e := e.elim
  first j := (pre j).via fun y => .ask (.inl y) .ret
  host x s := (·, s) <$> (g x).via fun y => .ask (.inl y) .ret
  last a s := (post a s).via fun y => .ask (.inl y) .ret
/-- What a forger of ML-DSA-65 gets: the seed, the matrix and what the game shows of t. -/
abbrev Shows := (Common.Rho × Mat) × Vec 6 Fq
/-- The step from key recovery to key-only forgery: sign a random message with the key that was found. -/
def signing (pre : Bytes) := aroundH (I := Mat × Vec 6 Fq) call (fun k : Shows => pure ((k.1.2, k.2), k.1)) fun (s : Pair) a => do
  let m ← sample (LowBits.message pre)
  pure (m, (← Stock.sign call 55 (2 ^ 17) a s m).getD ⟨[], 0, fun _ => false⟩)
/-- The step from key-only forgery to EUF-CMA: ask for 2^38 signatures, and solve for the low part of t. -/
def probing (pre : Bytes) (S : LowBits.Solver) := aroundH (α := Bytes × Sig) (R' := Two (fun _ : Bytes => Common.Out) fun _ : Bytes => Option Sig)
  (fun y => call (Sum.inl y)) (fun k : Shows => (fun rows => ((k.1, k.2 + modq (S.solve (List.ofFn rows).reduceOption)), ())) <$>
    each (2 ^ 38) fun _ => LowBits.probe .rom pre k) fun o _ => pure o
/-- The number c is bounded at circuits, for each choice of registers: one against ML-KEM and, for each key, one over the layer first
and one over the layer second, whose advantage is adv. The second counts only if the flag all is true. -/
def UnderCircuits (fin : α → St G → Dn G Aim) (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply α) (c : ℝ) (q d h M : ℕ)
    (stop : ℝ) (first second : ℕ → Layer (Party G → Bytes) (Move.Reply (G := G)) α Shows R' (Bytes × Sig)) (o' : Q' → Bool)
    (adv : (Shows → Prog Q' R' (Bytes × Sig)) → ℝ) : Prop :=
  let Kem := Coding (overKem k N fin (ManyKeys.toMany k)) fun _ => false
  let n := ownIdeal M + 2 * h; let n' := ownKem M + 2 * h
  (Nonempty Kem ∧ ∀ κ, Nonempty (Coding (first κ) o') ∧ Nonempty (Coding (second κ) o')) ∧
  ∀ (kem : Kem) (x : ∀ κ, Coding (first κ) o') (y : ∀ κ, Coding (second κ) o'),
    kem.Serves A q d n' ∧ (∀ κ, (x κ).Serves A q d n ∧ (y κ).Serves A q d n) ∧
    c ≤ keyOnlyBound G q d (h + own M : ℕ) (ManyKeys.cca k.K (ManyKeys.Hosts k) k.m (kem.player A n'))
      (fun κ => adv ((x κ).player A n) + (if all then adv ((y κ).player A n) else 0) + 1 / 2 ^ 170) + stop
/-- Both bounds on c at circuits, for an attacker whose output f turns into a named one. The forger and the finder of keys run over
the light simulator, and the step to EUF-CMA asks for at most 2^38 signatures. -/
def AtCircuits (f : α → Named G) (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply α) (c : ℝ) (q d h M : ℕ) (stop : ℝ) :
    Prop := ∀ pre,
  let fin (o : α) : St G → Dn G Aim := finCombined ((f o).trim all)
  let forger (κ) := overIdeal k N fin (LightSimulator.forging G all κ)
  let signer (κ) := (overIdeal k N fin (LightSimulator.finding G all κ)).comp (signing pre)
  UnderCircuits k N all fin A c q d h M stop forger signer (fun _ => true) (World.rom.nma65 true) ∧
  ∀ L pre' S, 814 ≤ L → L ≤ 2 ^ 64 → (∀ B, Sends Sum.isLeft ((probing pre' S).run B) (2 ^ 38)) ∧
    UnderCircuits k N all fin A c q d h M stop (fun κ => (forger κ).comp (probing pre' S))
      (fun κ => (signer κ).comp (probing pre' S)) Sum.isLeft (World.rom.euf65 false L)
end
/-- The claim with each advantage read at a circuit, for quantum and for classical attackers, under the same premises. -/
def KeyOnlyAtCircuits (win : Verdict) (N : ℕ) (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok →
    k.Takes → Caps k (sent M) → Reach k M → ∀ r all, let c (A) := chance k N (P G) r (fun g o w => win k g (o.trim all) w) A
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Named G)) (q d h : ℕ), A.Caps Move.isOra 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h + own M ≤ 2 ^ 180 → Sends Move.isOra A.shadow M →
    AtCircuits k N all id A (c A.shadow) q d h M (stops (Mix.mixed q d h) M + clashes k)) ∧
  ∀ (A : Attacker G (Named G)) h, (∀ i, Law.Calls Move.isOra (A i) h) → h + own M ≤ 2 ^ 180 → Sends Move.isOra A M →
    AtCircuits k N all id (lifted A) (c A) 0 0 h M (stops (Gains.counted h) M + clashes k)
end Refine.MoulinMajorityFull
