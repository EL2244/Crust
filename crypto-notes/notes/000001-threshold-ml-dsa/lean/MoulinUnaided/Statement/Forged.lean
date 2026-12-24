import MoulinUnaided.Statement.Controls
/-! # Broken schemes lose the game on forgery

The goal is that of `Claims`: a valid signature, at level 4, on a message for which the honest signer sent no first round. Parties 0 and 1
hold the key at `T = 2`, and party 1 is corrupt. Both forgers are printed relays in the vocabulary of `Controls`. They draw nothing, call
the hash a few dozen times and do linear algebra.

* *The step from `s₁` to a signature.* With the nonce 0, the response `c s₁` and no hint, the stock verifier accepts for each hash.
* *An attempt that serves twice.* If a party forgets which attempts it has spent, two requests on one attempt give `s₁`. Neither
  attempt has to pass: the relay returns 0 in all rounds, so both responses carry one cover, which cancels in their difference.
* *Masks that the adversary knows.* If the mask `M` of the key in a batch is the value that the adversary named, as before the new draw at
  the final check, the first message of the batch shows the key.

Against the scheme itself the first forger never wins, and the second wins with a chance below `2^-1000`. Preprocessing and the board are
ideal, as in `Scheme`. The lower bounds in numbers are crude. -/
noncomputable section
namespace MoulinUnaided.Controls.Forged
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)

/-! ## From `s₁` to a signature -/
/-- The signature for the nonce 0. -/
def signWith {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (pk : PK) (msg : Bytes) (s₁ : Vec 5 ℤ) : M Sig := do
  let (ct, c) ← challengeOf hash (← digest hash pk msg) 0
  pure ⟨ct, modq (scale c s₁), fun _ => false⟩
/-- **Whoever holds `s₁` signs**, for each hash, matrix, short key and message. -/
def KeySigns : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) msg, size s.1 ≤ 4 → size s.2 ≤ 4 → let pk := PK.of a (image a.2 s)
  fixed H (do accepts call 55 pk msg (← signWith call pk msg s.1)) = .pure True

/-! ## The weakened schemes -/
/-- Unless `keeps` holds, a party forgets its spent attempts before it takes a request to sign. -/
def memory (keeps : Bool) : Command τ ⊕ In → Machine → Machine
  | .inl (.sign _), m => if keeps then m else { m with spent := ∅ }
  | _, m => m
/-- The scheme over the resource `R`, with this memory. -/
abbrev varied (keeps : Bool) (R : Resource) : Scheme τ Oracle Oracle.Answer :=
  Protocol.onBoard { protocol caps with ideal := R, step i n x _ m := (memory keeps x m).step i n x }
variable {keeps : Bool} {R : Resource}
/-- The same move. -/
def carry : (x : Move (upon caps R)) → Prog (Move (varied keeps R)) Move.Reply x.Reply
  | .oracle z => .ask (.oracle z) .ret | .step i n x => .ask (.step i n x) .ret
  | .corrupt i => .ask (.corrupt i) .ret | .ideal c x => .ask (.ideal c x) .ret
/-- The chance of a forgery. A relay that stops hands in a holding with no party. -/
def forged (keeps : Bool) (R : Resource) (p : Net R (Forgery τ)) : ℝ := let M := capped (varied keeps R) caps
  M.adv (.random Oracle.law) {1, 3} (M.unanswered 4) fun _ =>
    ((·.getD ⟨⟨default, 0, ∅, 0⟩, [], [], 0, fun _ => false⟩) <$> p.run).via carry
/-- With memory and the true resource, this is the scheme of the claims. -/
def Same : Prop := varied true (protocol caps).ideal = scheme caps
/-- The mask of the key in a batch is the named value, which is 0 for these relays. -/
def knownMask (f : Fetched) : Fetched := { f with batch := (0, f.batch.2) }

/-! ## The forgers -/
def oracles {α : Type} (p : Prog Oracle Oracle.Answer (Option α)) : Net R α :=
  OptionT.mk (p.via fun z => call (Move.oracle (S := upon caps R) z))
/-- Signs with a candidate for `s₁`, if it is short. -/
def finish (key : Key) (s₁ : Vec 5 ℤ) (msg : Bytes) : Net R (Forgery τ) := oracles do
  let σ ← signWith (call <| Oracle.hash ·) ⟨key.1, ← call (Oracle.expandA key.1), key.2⟩ msg s₁
  pure (if size s₁ ≤ 4 then some ⟨⟨key, com 0⟩, msg, σ⟩ else none)
abbrev task (key : Key) : Task := .batch 0 ⟨key, com 0⟩ {0, 1} .small
/-- The first message of a batch. -/
def opening (key : Key) : Net R Val := do
  name 2 (task key); let (_, d) ← round 0 2 (.inl (.other (.batch 2 0 {0, 1} .small))) ⟨2, task key, none, []⟩; pure d
/-- Reads the key in that message. -/
def reading (msg : Bytes) : Net R (Forgery τ) := do
  let (key, _) ← keygen; finish key ((← opening key) .load).1.pair.1 msg
/-- A request on attempt 0 in the run `n`, with 0 returned in each round. It gives the challenge and the last message of party 0. -/
def answer (key : Key) (y : In) (n : ℕ) (msg : Bytes) : Net R (Poly × Vec 5 Fp) := do
  let _ ← go 0 n (.inl (.sign (request 0 key msg))); let _ ← go 0 n (.inr (.W 0)); let _ ← go 0 n (.inr (.v 0))
  let (_, z) ← round 0 n (.inr (.sum 0)) ⟨2, task key, some (0, msg), [.sum 0, .v 0, .W 0, y]⟩
  pure ((← oracles (Core.pickOn call key msg (unpack 0))).c, z .z)
/-- Loads a batch and asks twice on attempt 0. The difference of the messages is `(c - c')(s₁ + dq)` modulo `q`. The last step solves the
linear system `(c - c') x = e` over the integers, which has one solution at most if `c ≠ c'`. -/
def twice (msg : Bytes) : Net R (Forgery τ) := do
  let (key, dq) ← keygen; let d ← opening key; let y := In.loaded (d .load) (d .dw)
  vow 0 2 y ⟨2, task key, none, [y]⟩; let _ ← go 0 2 (.inr .go)
  let (c, Z) ← answer key y 3 []; let (c', Z') ← answer key y 4 [0]
  let e : Vec 5 Fq := (fun k => ((Z k - Z' k).valMinAbs : Fq)) - scale (c - c') (modq dq)
  finish key (invFun (scale (c - c')) (centred e)) msg

/-! ## The claims -/
/-- The key is kept, and both messages have a pick at the commitment 0, with different challenges. -/
def exposed : Prog Oracle Oracle.Answer Prop := do
  let s ← sample Stock.key; let x ← sample (Keying.law (authOf s <$> unif F)); let A ← call (Oracle.expandA x.sd.rho)
  let t := maskedImage A s x.κ
  let p ← Core.pickOn call (keyOf x.sd t) [] (unpack 0); let p' ← Core.pickOn call (keyOf x.sd t) [0] (unpack 0)
  pure (Kept (testBits s) t ∧ Short x ∧ ∃ a ∈ p, ∃ b ∈ p', a.c ≠ b.c)
/-- **A party must keep its spent attempts.** -/
def SpentNeeded : Prop := ∀ msg, msg ≠ [] → msg ≠ [0] →
  (Env.random Oracle.law).Pr exposed ≤ forged false (protocol caps).ideal (twice msg) ∧ forged true (protocol caps).ideal (twice msg) = 0
/-- **The mask of the key must be drawn anew.** -/
def MaskNeeded : Prop := ∀ msg, chance [] Trial.Keeps ≤ forged true (edited caps knownMask) (reading msg) ∧
  forged true (protocol caps).ideal (reading msg) ≤ 1 / 2 ^ 1000
/-- **In numbers**, far above the terms of the bounds. -/
def Often : Prop := 1 / 2 ^ 26 ≤ (Env.random Oracle.law).Pr exposed ∧ 1 / 2 ^ 16 ≤ chance [] Trial.Keeps
end MoulinUnaided.Controls.Forged
