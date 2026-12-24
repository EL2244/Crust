import Refine.MoulinMajority.Attempts.Statement
import MoulinMajority.Counted.KeyOnly
import Quantum.Statement.Shadow
open Refine.Moulin MoulinMajority MoulinMajority.Clean MoulinMajority.CleanOnBytes
/-! # Majority Moulin: the bounds on the code, at counted programs

The solvers that Unforgeable and FromKeyOnly name keep their records as lists and read them from the head, so their work as written grows
with the square of the moves. The claims of MoulinMajority/Counted have solvers on the step machine, whose own steps grow in proportion to the
messages. Here the attacker on the code, behind the relay, is an adversary of those claims, so they bound its wins on the code.
The attacker reads the weights of the tie through G, as the code does, and its moves hold at most L bytes. The steps of the relay count as the
adversary's, and no claim counts them. All limits of Refine.MoulinMajority.Attempts.transfer and of Counted/Forgery hold here. -/
noncomputable section
namespace Refine.MoulinMajority.Attempts.Counted
open _root_.MoulinMajority Refine.Moulin Classical Shared.Games Moulin.Proof Common Cost
open Common (Sends Gains)
open Cost.Data (code)
open _root_.MoulinMajority.Counted (Caps Prices Given Family)
open _root_.MoulinMajority.Counted.Forgery (toll win Numbers.c Numbers.Within Numbers.Priced spent)
variable {G : Setup} {α : Type}

/-- The stream that a number holds, low byte first. -/
def stream (v : ℕ) : MoulinMajority.Stream := fun i => .ofNat 256 (v / 256 ^ i.val)
/-- Each move of the game on bytes as a call of the counted claims, which have no direct call for the weights of the tie. -/
def back : (z : ByteMove G) → Prog (Counted.Forgery.Call G) Counted.Forgery.Call.Reply z.Reply
  | .ora (.h y) => call (Counted.Forgery.Call.h y) | .ora (.a rho) => call (Counted.Forgery.Call.a rho) | .ora (.tie ..) => pure 0
  | .fn (.hash y) => call (Counted.Forgery.Call.hash y) | .fn (.g w y) => stream <$> call (Counted.Forgery.Call.g w y)
  | .fn (.prf key w y) => stream <$> call (Counted.Forgery.Call.prf key w y)
  | .committee ρ d => call (Counted.Forgery.Call.committee ρ d) | .outside h ct y i j u v => call (Counted.Forgery.Call.outside h ct y i j u v)
  | .start j d => call (Counted.Forgery.Call.start j d) | .reply c u v => call (Counted.Forgery.Call.reply c u v)
  | .abort c => call (Counted.Forgery.Call.abort c) | .sign c d => call (Counted.Forgery.Call.sign c d)
  | .hedge y n => call (Counted.Forgery.Call.hedge y n) | .refused c o => call (Counted.Forgery.Call.refused c o)
/-- The attacker on the code behind the relay, as an adversary of the counted claims. -/
def behind (k : Kit G) (A : Moulin.Adversary G α) : Counted.Forgery.Adversary G α := fun i => ((Moulin.relay k α).run A i).via back
/-- The direct call for the weights of the tie. -/
def isTie : Call G → Bool | .ora (.tie ..) => true | _ => false
/-- A move with more than L bytes, or with a number of more than 128 bits. -/
def long (L : ℕ) : Call G → Bool
  | .committee n y | .reply n y | .sign n y => 2 ^ 128 ≤ n ∨ L < y.length | .start j y => 2 ^ 128 ≤ j.val ∨ L < y.length
  | .stop n => 2 ^ 128 ≤ n | _ => false
/-- The attacker makes at most M moves of at most L bytes, which the caps of the counted claims leave room for. -/
structure Brief (x : Caps) (M L : ℕ) (A : Moulin.Adversary G Win) : Prop where
  moves : Sends Call.isOra A M
  room : 2 * M ≤ x.M ∧ 8 * L + 256 ≤ x.B
  short : ∀ i, Law.Calls (long L) (A i) 0 ∧ Leaves (fun a => (code a).size ≤ x.B) (A i)
  noTie : ∀ i, (A i).Calls isTie 0
/-- Each output is a forgery with at most 55 hints. -/
def Decoded (A : Moulin.Adversary G Win) : Prop := ∀ i, Leaves (KeyOnly.Counts false) (A i)
/-- On all branches, a routine in a layer is at most one call of an oracle. -/
def Single {S : Quantum.Regs} : Quantum.Tree S (Call G) Call.Reply α → Prop
  | .ret _ => True | .draw _ f => ∀ b, Single (f b) | .ask _ f => ∀ r, Single (f r) | .act _ _ f => ∀ o, Single (f o)
  | .layer _ f t => (∀ x, Law.Plain Call.isOra (f x) 1) ∧ Single t
/-- A quantum attacker with n calls in d layers, h classical calls, and at most M moves on all branches. -/
def Keeps (Q : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply α) (n d h M : ℕ) : Prop :=
  Q.Caps Call.isOra 1 n d h ∧ ∀ i, Single (Q.tree i) ∧ Law.Calls (!Call.isOra ·) (Q.tree i).skel M
/-- The quantum attacker behind the relay, which passes the calls of a layer on. -/
def lifted (k : Kit G) (Q : Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply α) :
    Quantum.Attacker (Party G → Bytes) (Counted.Forgery.Call G) Counted.Forgery.Call.Reply α :=
  ⟨Q.S, Q.start, fun i => (Q.tree i).serve (fun x s => (Moulin.relayed k x s).via back) (fun a _ => .ret a) ({}, [])⟩

/-- A win on the code is no likelier than the win of B in the counted claims, the gains and the count of calls pass to B with 2 M more calls, and
the counted claims hold of B. Around a quantum attacker B is the shadow of a quantum attacker with the same calls and layers, as the quantum
reading of these claims asks (Cost.Superposed.Row). The last clauses are the bounds from key-only forgery in closed form. -/
def Bounds : Prop := System.Platform.numBits = 64 → Given fun G k x E => Laid G → Sized k.K →
  ∃ (F : Family) (F' : Counted.KeyOnly.Family), ∀ y, let E := { E y with toll := toll y }
  ∀ (r : Rest) (A : Moulin.Adversary G Win) M L S a, Brief x M L A → Room G S a → Starts A S → let B := behind k A
    let wins (onMu : Bool) := within k r a (fun X w => w.Won X onMu) A
    (∀ onMu, wins onMu ≤ win k (adversaryWins onMu) B) ∧
    (∀ v : Gains, v.Bounds Call.isOra A → (v.under id (2 * M)).Bounds Counted.Forgery.Call.isOra B) ∧
    (∀ n, (∀ i, Law.Calls Call.isOra (A i) n) → ∀ i, Law.Calls Counted.Forgery.Call.isOra (B i) (n + 2 * M)) ∧
    (∀ Q n d h, A = Q.shadow → Keeps Q n d h M → B = (lifted k Q).shadow ∧ (lifted k Q).Caps Counted.Forgery.Call.isOra 1 n d (h + 2 * M)) ∧
    Counted.Forgery.Forging k x y E Numbers.c F B ∧
    (Decoded A → Counted.KeyOnly.Forging k x y E Numbers.c F' B ∧ (Sizes G x.M → ∀ onMu,
      let loss := Counted.KeyOnly.loss k x y E Numbers.c F' B onMu
      (∀ n, (∀ i, Law.Calls Call.isOra (A i) n) → n + 2 * M ≤ 2 ^ 258 → let c : ℝ := 2 * (n + 2 * M : ℕ) + own x.M
        wins onMu ≤ loss (c / 2 ^ 512) + 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512) ∧
      ∀ Q n d h, A = Q.shadow → Keeps Q n d h M → n + d + (h + 2 * M) ≤ 2 ^ 258 → let c : ℝ := 2 * (h + 2 * M : ℕ) + own x.M
        wins onMu ≤ (4 * √(d * n / 2 ^ 256) + 6 * √(2 * d * n * own x.M / 2 ^ 512) +
          √(loss ((√(c / 2 ^ 512) + 2 * √(2 * d * n / 2 ^ 512)) ^ 2) + 5 * c / 2 ^ 256 + 6 * c ^ 2 / 2 ^ 512 +
            2 * MoulinMajority.Mix.price (3 * n) (3 * d) c (1 / 2 ^ 512))) ^ 2))
/-- The premises hold together at 2^71 moves of 2^26 bytes, 2^64 starts, 2^64 - 256 attempts and 2^23 keys, with a corrupt party, for an attacker whose first move is a start and which calls no oracle, and
there each lattice solver takes at most 2^129 steps of its own at the example prices. The premise on the sampler is that of MoulinMajority.ManyKeys.forgery_counted_met. -/
def Met : Prop := ∃ (G : Setup) (k : Kit G) (A : Moulin.Adversary G Win), k.Ok ∧ Laid G ∧ Sized k.K ∧ Room G (2 ^ 64) (2 ^ 64 - 256) ∧
  G.maxKeys = 2 ^ 23 ∧ k.m = 2 ^ 39 ∧ (G.members 0 ∩ G.corrupt).card = 1 ∧ (∀ j, G.committee j < 2 ^ 256) ∧ (∀ ρ, G.threshold ρ < 2 ^ 256) ∧
  (∀ s, (k.K.gen s).1.length ≤ 4096 ∧ (k.K.gen s).2.length ≤ 4096) ∧ Starts A (2 ^ 64) ∧ ¬ Starts A 0 ∧ Decoded A ∧
  (∃ Q, A = Q.shadow ∧ Keeps Q (2 ^ 128) (2 ^ 32) (2 ^ 128) (2 ^ 71)) ∧
  ∀ ε, let x : Caps := ⟨2 ^ 72, 2 ^ 30, ε⟩
    Brief x (2 ^ 71) (2 ^ 26) A ∧ Sizes G x.M ∧
    G.n + G.maxRuns + G.maxKeys + G.maxBatches + G.maxReshares + G.maxAttempts + k.m + x.M + x.B < 2 ^ 256 ∧
    ∀ y, Numbers.Priced 18 y → ∀ i ∈ [1, 2], spent x y (Numbers.c i) G ≤ 2 ^ 129
/-- The terms for the hash functions in Unforgeable and FromKeyOnly, here and in Refine.MoulinMajority.refines. At up to 2^128 classical calls and 2^71 moves they are
at most 2^-124. Below the cap of 2^258 calls they pass 1: from 2^253 classical calls on, and once quantum calls times layers reach 2^252. -/
def Voids : Prop :=
  (∀ n M : ℕ, let c : ℝ := 2 * (n + 2 * M : ℕ) + own (2 * M); let e := 5 * c / 2 ^ 256 + 7 * c ^ 2 / 2 ^ 512
    (n ≤ 2 ^ 128 → M ≤ 2 ^ 71 → e ≤ 1 / 2 ^ 124) ∧ (2 ^ 253 ≤ n → 1 ≤ e)) ∧
  ∀ (n d : ℕ) (rest : ℝ), 0 ≤ rest → 2 ^ 252 ≤ d * n → 1 ≤ (4 * √(d * n / 2 ^ 256) + rest) ^ 2
end Refine.MoulinMajority.Attempts.Counted
