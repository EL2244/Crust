import Refine.MoulinHelped.Statement
open Refine.Helped MoulinMajority MoulinHelped MoulinHelped.Clean MoulinHelped.CleanOnBytes MoulinHelped.ManyKeys
/-! # Helped Moulin: the bounds on the code, counted in attempts

The bounds of Refine.MoulinHelped.refines ask for room for 256 attempts at each move, so a cap of 2^64 attempts covers 2^56
moves. The claims here count what the game's caps count. A win counts while the online phases that the code has opened, of four
or six rounds and under all keys, hold at most n attempts, each phase counted once, at the least honest signer of its batch. A request that
the code refuses adds nothing, and neither does a start at a helper or at another signer. The attacker makes at most S starts of runs, refused ones and those at
corrupt parties included, and at most M moves. The game, the relay, the solvers, the duties of the caller, the caps on keys and
ciphertexts and all other limits are those of Refine.MoulinHelped.refines, with the sealed layer off. The code keeps none of these
counts, nothing is claimed once n is passed, and no claim bounds n by S or M. A start is one move, so an attacker with 2^64 moves can pass S. A batch of 32 attempts takes one start at each party, so 2^64 starts
serve 2^64 attempts among up to 32 parties. The term for runs is 2^-105 at 2^64 starts. Other terms grow with M: at 2^71 moves, which 2^64
attempts take among 25 parties, the term for secrets of 32 bytes is about 2^-138 and the solvers make about 2^115 calls, and at 2^89 moves
2^-120 and 2^133. The advantages are to be read at these calls. The solvers read lists from the head, and Counted has the form with counted steps. The loose count of calls in the games of ML-KEM passes 2^64 from 2^32 moves on (Solvers). The claims Bounded, Same and OneRole, with the closed
bound on key consistency and the figure at 2^52 moves, are not carried. -/
noncomputable section
namespace Refine.MoulinHelped.Attempts
open _root_.MoulinHelped Refine.Helped Classical Shared.Games Moulin.Proof Common
open Common (Sends)
variable {G : Setup} {α : Type}

/-- The starts of key generations, batches and resharings. -/
def isStart : Call G → Bool | .start .. => true | _ => false
/-- The attempts of a phase, if its party is the least honest signer of the batch. Part 1 of a request is a count and the numbers. -/
def led (e : Session G × Bytes) : ℕ := if (World.keepers e.1 \ G.corrupt).min = some e.1.party then (part e.2 1).tail.length else 0
/-- The attempts of all phases that the code has opened. -/
def inPhases (w : Helped.World G) : ℕ := (w.signed.map led).sum
/-- The chance of a win, or of a call that does not return, with at most n attempts opened. -/
def within (k : Kit G) (r : Rest) (n : ℕ) (win : Tables → Helped.World G → α → Prop) (A : Helped.Adversary G α) : ℝ :=
  upper fun d => (play k (Tables.of k r d) A).toOuterMeasure {e | inPhases e.2 ≤ n ∧ (e.2.broke ∨ win (Tables.of k r d) e.2 e.1)}
/-- The caps of the game leave room for S starts, and for one more request after n attempts. -/
def Room (G : Setup) (S n : ℕ) : Prop := S ≤ G.maxRuns ∧ S ≤ G.maxBatches ∧ S ≤ G.maxReshares ∧ n + 256 ≤ G.maxAttempts
/-- On each path the attacker makes at most S starts. -/
def Starts (A : Helped.Adversary G α) (S : ℕ) : Prop := ∀ i, Law.Calls isStart (A i) S

/-- Such a win on the code is no likelier than the event last in the game on bytes, for any number of moves. -/
def Carried (k : Kit G) (win : Tables → Helped.World G → α → Prop) (last : α → State G → Box.X Bool) : Prop :=
  ∀ (r : Rest) (A : Helped.Adversary G α) S n, Room G S n → Starts A S → within k r n win A ≤ (onBytes k last).chance ((Helped.relay k α).run A)
/-- Forgery, found keys and shares, and reported shares of one line that fit no key. -/
def Transfer : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (k : Kit G), k.Ok → Laid G → Sized k.K →
  (∀ b, Carried k (fun X w => w.Won X b) (adversaryWins b)) ∧ Carried k (fun X w => w.Broken X) inconsistent
/-- Wins count only against stored shares that read as points of a key. A share that does not read, and a call that does not
return, have chance 0. -/
def AllRead : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (k : Kit G), k.Ok → Laid G → Sized k.K →
  ∀ (α : Type) (r : Rest) (A : Helped.Adversary G α) S n, Room G S n → Starts A S →
    within k r n (fun X w _ => ∃ x ∈ w.shares, ¬ ∃ key v, World.Reads X x key v) A = 0
/-- The bounds of Refine.MoulinHelped.Unforgeable, with Room and Starts in place of Reach. Here a counts the attempts and n the calls. -/
def Unforgeable : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (k : Kit G) (r : Rest) (M S a : ℕ) (onMu : Bool),
  k.Ok → Laid G → Sized k.K → Room G S a → Sizes G (2 * M) →
  let wins (A : Helped.Adversary G Win) := within k r a (fun X w => w.Won X onMu) A
  let x (A : Helped.Adversary G Win) := let B := (Helped.relay k Win).run A; bound G (MoulinHelped.reduced (k := k) B) + kemTerms' (k := k) (adversaryWins onMu) B
  (∀ A n, (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → Starts A S → n + 2 * M ≤ 2 ^ 258 →
    let c : ℝ := 2 * (n + 2 * M : ℕ) + own (2 * M)
    wins A ≤ x A + 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512) ∧
  ∀ (A : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply Win) n d h, A.Caps Call.isOra 1 n d h → Sends Call.isOra A.shadow M →
    Starts A.shadow S → n + d + (h + 2 * M) ≤ 2 ^ 258 → let c : ℝ := 2 * (h + 2 * M : ℕ) + own (2 * M)
    wins A.shadow ≤ (4 * √(d * n / 2 ^ 256) + 6 * √(2 * d * n * own (2 * M) / 2 ^ 512) +
      √(x A.shadow + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 + 2 * Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2
/-- The bounds of Refine.MoulinHelped.FromKeyOnly, with Room and Starts in place of Reach. -/
def FromKeyOnly : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (k : Kit G) (r : Rest) (M S a : ℕ) (all onMu : Bool),
  k.Ok → Laid G → Sized k.K → Room G S a → Sizes G (2 * M) →
  let wins (A : Helped.Adversary G Win) := within k r a (fun X w y => w.Won X onMu y ∧ KeyOnly.Counts all y) A
  let x (A : Helped.Adversary G Win) (e : ℝ) := let B := (Helped.relay k Win).run A
    KeyOnly.bound G all (MoulinHelped.reduced (k := k) B) e + kemTerms' (k := k) (KeyOnly.stock all onMu) B
  (∀ A n, (∀ i, Law.Calls Call.isOra (A i) n) → Sends Call.isOra A M → Starts A S → n + 2 * M ≤ 2 ^ 258 →
    let c : ℝ := 2 * (n + 2 * M : ℕ) + own (2 * M)
    wins A ≤ x A (c / 2 ^ 512) + 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512) ∧
  ∀ (A : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply Win) n d h, A.Caps Call.isOra 1 n d h → Sends Call.isOra A.shadow M →
    Starts A.shadow S → n + d + (h + 2 * M) ≤ 2 ^ 258 → let c : ℝ := 2 * (h + 2 * M : ℕ) + own (2 * M)
    wins A.shadow ≤ (4 * √(d * n / 2 ^ 256) + 6 * √(2 * d * n * own (2 * M) / 2 ^ 512) +
      √(x A.shadow ((√(c / 2 ^ 512) + 2 * √(2 * d * n / 2 ^ 512)) ^ 2) + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 +
        2 * Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2
/-- The premises hold together at 2^64 starts, 2^64 - 256 attempts and 2^89 moves, with helpers and a corrupt party in the first committee
and a stand-in scheme that never fails, repeats a ciphertext with chance 2^-256 at most and hides nothing. The cap on ciphertexts
admits 2^31 starts of key generation and resharing among them. -/
def Met : Prop := ∃ (G : Setup) (k : Kit G), k.Ok ∧ Laid G ∧ Sized k.K ∧ Room G (2 ^ 64) (2 ^ 64 - 256) ∧ Sizes G (2 * 2 ^ 89) ∧
  G.maxKeys = 2 ^ 23 ∧ k.m = 2 ^ 39 ∧ (G.members 0 ∩ G.corrupt).card = 1 ∧ G.threshold 0 < (G.members 0).card ∧ k.K.fail = 0 ∧ k.K.clash ≤ 1 / 2 ^ 256
end Refine.MoulinHelped.Attempts
