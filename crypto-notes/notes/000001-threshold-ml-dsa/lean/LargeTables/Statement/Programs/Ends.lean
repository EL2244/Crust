import LargeTables.Statement.Programs.Many
import Common.LowBits.Statement

/-! # Frazil for large groups on the engine: the work of the forger, and the standard's own game

Joined and Many end at key-only forgery with t shown, and count 9,248 calls of the hash for each move, also for a call of H₊ or of the weights, which the
adversary makes alone. This file counts the calls that the forger makes, and carries the bounds in numbers on to EUF-CMA of stock ML-DSA-65 under t₁ alone and to
its two lattice problems. The model is that of Joined, and the game is that of Common/Hardness: messages are formatted strings M', and SampleInBall reads 256 bytes. Running
time and the calls of the two lattice solvers are not counted, and the linear programs of Common/LowBits have no price. -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Run.Frame
open MoulinTables (ChainsFit latticeTerm)
open MoulinCores (bits)

/-- At most w requests to honest holders for Commit, List or Number, refused ones among them. -/
def Frame.Player.Asks {p : Profile} {F : Frame p} {Z β α : Type} {B : Z → Type} (P : F.Player Z β B α) (w : ℕ) : Prop :=
  Law.Calls (fun | .inr (.move (.commit ..)) | .inr (.move (.late (.list ..))) | .inr (.move (.late (.number ..))) => true | _ => false) P w
/-- **The forger calls the hash once for each call of the adversary, and at most 544 times for each such request.** No other move costs a call. This holds for
one key and for each of many runs, on the counts of all runs. -/
def ForgerWork : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (Q h w : ℕ) (key : Public), Setup F X C C' →
  (∀ (dealer : Bool) (P : F.Forger), Law.Calls Sum.isLeft P h → P.Asks w →
    Law.Calls (fun _ => true) (forger C Q (reduced X C C' Q dealer P) key) (h + 544 * w)) ∧
  ∀ (d : Chains) (k : ℕ) (P : F.Forgers k) (i : Fin k), Law.Calls Sum.isLeft P.plain h → P.plain.Asks w →
    Law.Calls (fun _ => true) (forger C Q (reducedAt X d C C' Q P i) key) (h + 544 * w)

/-- The forger against the stock signer. It asks for 2^38 signatures on messages with the prefix pre, solves for t₀ with S, and runs B once. -/
def stock (pre : Bytes) (S : LowBits.Solver) (B : Public → P (Bytes × Sig)) : LowBits.Forger .rom (Bytes × Sig) :=
  LowBits.reduce .rom pre S (2 ^ 38) (LowBits.silent .rom B)
/-- EUF-CMA of stock ML-DSA-65 with t₁ alone and a signing loop of at most L passes, with the loss of Common/LowBits and the term for collisions. -/
def stockTerm (L : ℕ) (pre : Bytes) (S : LowBits.Solver) (B : Public → P (Bytes × Sig)) (h m : ℕ) : ℝ :=
  World.rom.euf65 false L (stock pre S B) + bits 199 + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512
/-- The smaller of the two ends. -/
def lastTerm (L : ℕ) (pre : Bytes) (S : LowBits.Solver) (B : Public → P (Bytes × Sig)) (h m : ℕ) : ℝ := min (stockTerm L pre S B h m) (latticeTerm B h m)
/-- The forger against the stock signer asks for 2^38 signatures, and makes n + 2^38 calls of the hash. -/
def Counted (pre : Bytes) (S : LowBits.Solver) (B : Public → P (Bytes × Sig)) (n : ℕ) : Prop :=
  ∀ k, Law.Calls Sum.isRight (stock pre S B k) (2 ^ 38) ∧ Law.Calls Sum.isLeft (stock pre S B k) (n + 2 ^ 38)

/-- **From the messages of key generation to the standard's game, for one key.** Under the premises of Deployed, with w requests for Commit, List or Number. At
w ≤ 2^100 and h = 2^128 the forger makes under 2^128 (1 + 2^-18) calls of the hash. -/
def ToStandard : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains) (C C' : Finset p.Party) (Q : ℕ) (dealer : Bool) (P : F.Forger)
  (N : Setting.Counts) (h h' n m w L : ℕ) (a : ℝ) pre S, Setup F X C C' → F.Sized → ChainsFit d → p.dev = devs d → Q ≤ 2 ^ 65 → P.Counts N → P.Calls h h' n m →
  P.Asks w → N.calls ≤ 2 ^ 128 → N.salts ≤ 2 ^ 128 → N.names ≤ 2 ^ 128 → h ≤ 2 ^ 128 → h' ≤ 2 ^ 128 → n ≤ 2 ^ 128 → F.moves n m ≤ 2 ^ 128 →
  814 ≤ L → L ≤ 2 ^ 64 → let B := forger C Q (reduced X C C' Q dealer P)
  Counted pre S B (h + 544 * w) ∧ onMessages C C' Q X dealer (drawn d) P ≤ bits 120 + 1.0001 * Q * bits 165 +
    2 ^ (0.191 + a / 256) * max (lastTerm L pre S B h (17 * F.moves n m)) (bits a)
/-- **The same for k runs of key generation,** under the premises of DeployedAll. -/
def AllToStandard : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains) (C C' : Finset p.Party) (Q k : ℕ) (P : F.Forgers k)
  (N : Setting.Counts) (h h' n m w L : ℕ) (a : ℝ) pre S, Setup F X C C' → F.Sized → ChainsFit d → p.dev = devs d → Q ≤ 2 ^ 65 → P.Counts N →
  P.plain.Calls h h' n m → P.plain.Asks w → N.calls ≤ 2 ^ 128 → N.salts ≤ 2 ^ 128 → N.names ≤ 2 ^ 128 → h ≤ 2 ^ 128 → h' ≤ 2 ^ 128 →
  F.moves n (m + n) ≤ 2 ^ 128 → 814 ≤ L → L ≤ 2 ^ 64 → let B (i : Fin k) := forger C Q (reducedAt X d C C' Q P i)
  (∀ i, Counted pre S (B i) (h + 544 * w)) ∧ allOnMessages C C' Q X (drawn d) P ≤ bits 120 + k * (bits 121 + 1.0001 * Q * bits 165) +
    2 ^ (0.191 + a / 256) * ∑ i, max (lastTerm L pre S (B i) (h + 544 * m) (17 * F.moves n (m + n))) (bits a)

end LargeTables.Run
