import Block.Late.Statement.Joined
import Block.Witness.Main
import Block.Joined.Witness.Path
/-! # The late goal can be reached, it differs from the early one, and round 4 closes a message

Two parties hold the key at `T = 2`, and party 1 is corrupt. The relay makes a key, a coin and a block, has party 0 take a request and send rounds
1 to 3, and then bets on a fixed signature on the message of that request. Two more relays go on to round 4. The positive chances are shown along one path, on which the key, the
matrix, the nonce and all masks are 0, the hash is constant and the test rejects the attempt. They say nothing on how often. On the engine only a bet after key
generation is shown, with two honest parties, so no witness fires the late note there. No run has two honest signers of which one withholds round 4. -/
noncomputable section
namespace Block.Late.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Block.Witness (caps Relay com keygen go look name coin round vow oracle request)
open MoulinTracked.Signer (Kit Slot)
open Block.Joined (Params kit)
section
variable [kit : Kit]

/-- The same move, in the scheme with late notes. -/
def toLate : (x : Move (Block.scheme caps)) → Prog (Move (scheme caps)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := scheme caps) z)
  | .step i n x => call (Move.step (S := scheme caps) i n x)
  | .corrupt i => call (Move.corrupt (S := scheme caps) i)
  | .ideal c x => call (Move.ideal (S := scheme caps) c x)
/-- Key generation, a coin and its block. -/
def before : Relay (Key × Vec 5 ℤ × Task × In) := do
  let (key, dq) ← keygen; let _ ← go 1 (.inl (.other (.coin 1 0))); let k ← coin 1
  let t := Task.batch 0 ⟨key, com⟩ {0, 1} k
  name 1 t
  let (_, d) ← round 2 (.inl (.other (.batch 1 0 {0, 1} k))) ⟨1, t, none, []⟩
  let y := In.loaded (d .load) (d .dw)
  vow 2 y ⟨1, t, none, [y]⟩; let _ ← go 2 (.inr .go)
  pure (key, dq, t, y)
variable (a : Slot) (msg : Bytes)
/-- The request to party 0, and whether the game let it run. -/
def asks (key : Key) : Relay Bool := Option.isSome <$> call (Move.step (S := Block.scheme caps) 0 3 (.inl (.sign (request key msg a))))
/-- Rounds 2 and 3, with the replies so far and the sum of round 3. -/
def middle (t : Task) (y : In) : Relay ((Fin 768 → Fp) × List In × F) := do
  let w := (← look (.sum (Place.at ⟨1, t, some (a, msg), [y]⟩))).join.getD 0
  let (_, v) ← round 3 (.inr (.W (w .W))) ⟨1, t, some (a, msg), [.W (w .W), y]⟩
  let (_, s) ← round 3 (.inr (.v (v .v))) ⟨1, t, some (a, msg), [.v (v .v), .W (w .W), y]⟩
  pure (w .W, [.v (v .v), .W (w .W), y], s .masked)
/-- A bet that `t₁ = 0`: a short `z` with no hints. -/
def bet (key : Key) : Relay Sig := do
  let A ← oracle (.expandA key.1)
  let mu ← Prog.via oracle (digest (fun y => call (IdealSigner.Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let o ← oracle (.hash (mu ++ w1Encode (highBits (A.app (MoulinUnaided.offsetVec 0)))))
  pure ⟨take 48 o, MoulinUnaided.offsetVec 0, fun _ => false⟩
/-- The bet, under the key if the condition holds. -/
def hand (key : Key) (yes : Prop) (sig : Sig) : Forgery τ := ⟨⟨key, if yes then com else { com with parties := ∅ }⟩, msg, sig⟩
/-- What the relay knows after round 3. -/
structure Known where (key : Key) (dq : Vec 5 ℤ) (t : Task) (ran : Bool) (W : Fin 768 → Fp) (view : List In) (σ : F) (sig : Sig)
/-- All up to round 3, and the bet. -/
def upTo : Relay Known := do
  let (key, dq, t, y) ← before; let ran ← asks a msg key; let (W, L, σ) ← middle a msg t y; pure ⟨key, dq, t, ran, W, L, σ, ← bet msg key⟩
/-- It leaves the attempt. -/
def leaver : Adversary (scheme caps) (Forgery τ) := fun _ => (fun k => hand msg k.key k.ran k.sig) <$> (upTo a msg).via toLate
/-- The board shows the sum at this place. -/
def seen (p : Place) : Relay Bool := (fun r => r.join.isSome) <$> look (.sum p.at)
/-- It reads no note. It hands in the bet only if the request made the sum of round 1 show, and the sum of round 3 shows. -/
def parter : Relay (Forgery τ) := do
  let (key, _, t, y) ← before
  let s₀ ← seen ⟨1, t, some (a, msg), [y]⟩
  let _ ← asks a msg key
  let s₁ ← seen ⟨1, t, some (a, msg), [y]⟩
  let (_, L, _) ← middle a msg t y
  let s₃ ← seen ⟨1, t, some (a, msg), L⟩
  let sig ← bet msg key
  pure (hand msg key (s₀ = false ∧ s₁ = true ∧ s₃ = true) sig)
/-- Round 4 of party 0. -/
def last (k : Known) := call (R := Move.Reply) (Move.step (S := scheme caps) 0 3 (.inr (.sum k.σ)))
/-- It asks for round 4, and hands in the bet if party 0 notes a release. -/
def finisher : Adversary (scheme caps) (Forgery τ) := fun _ => do
  let k ← (upTo a msg).via toLate; let z ← last k
  pure (hand msg k.key (k.ran ∧ ∃ o ∈ z, ∃ y, .release y ∈ o.2) k.sig)
/-- After round 4, party 1 adds its part of the response, and party 0 assembles the signature in its run 4. -/
def assembling (k : Known) : Relay Unit := do
  let z := (← look (.sum (Place.at ⟨1, k.t, some (a, msg), .sum k.σ :: k.view⟩))).join.getD 0
  let p ← (Core.pickOn call k.key msg (unpack k.W)).via oracle
  let own := embed (scale ((p.map (·.c)).getD 0) (MoulinUnaided.lagrange Fq {0, 1} {0, 1} 1 • modq k.dq))
  let _ ← go 4 (.inl (.coordinate (request k.key msg a))); let _ ← go 4 (.inr (.last 0 k.W (z .z + own)))
def honest : Adversary (scheme caps) Key := fun _ => do
  let k ← (upTo a msg).via toLate; let _ ← last k; (assembling a msg k).via toLate; pure k.key
/-- Party 0 noted a valid signature, and its release for the commitment hash of a signature that it noted. -/
def signed : Goal (scheme caps) Key := fun key g => do
  pure ((← g.log.signed ⟨⟨key, com⟩, 0, 4⟩ (request key msg a)) ∧ ∃ σ, g.log.Noted 0 4 (.signature σ) ∧ g.log.Noted 0 3 (.release σ.ct))
end
/-- The chance of a goal in the scheme with late notes. -/
def chance [Kit] {α : Type} (goal : Goal (scheme caps) α) (A : Adversary (scheme caps) α) : ℝ :=
  (model caps).adv (.random IdealSigner.Oracle.law) {1} goal A
/-- **An honest run signs under late notes.** -/
def Signs : Prop := ∀ d : Digit, letI := d.params; ∀ a msg, 0 < chance (signed a msg) (honest a msg)
/-- A relay that meets the premises, with four calls of the oracles and 29 other moves, can win by a bet on a message whose request the honest signer took.
It never wins where approval counts from the request on. -/
def Separates : Prop := ∀ d : Digit, letI := d.params
  ∀ a msg, Within caps (leaver a msg) 2 4 29 ∧ 0 < forgery caps {1} (leaver a msg) ∧ chance ((model caps).unapproved 4) (leaver a msg) = 0
/-- **The late goal differs from the early one.** One relay can win with late notes on a message whose rounds 1 to 3 ran, and it never wins with early notes. -/
def Parts : Prop := ∀ d : Digit, letI := d.params
  ∀ a msg, (0 < forgery caps {1} fun _ => (parter a msg).via toLate) ∧ Block.forgery caps {1} (fun _ => parter a msg) = 0
/-- Control: a relay that hands in the bet only once party 0 has noted its release can have it valid under a protected key, and never wins. -/
def Closes : Prop := ∀ d : Digit, letI := d.params
  ∀ a msg, 0 < chance ((model caps).forged 4 fun _ _ => True) (finisher a msg) ∧ forgery caps {1} (finisher a msg) = 0
open Block.Joined.Path in
/-- **On the engine the goal is no empty event**: a bet after key generation, with no attempt opened. -/
def Forges : Prop := ∀ [Params] msg, 0 < Joined.forgery caps (Z := pair) (C := ∅) (R := 2) 4 fun _ => forger msg
end Block.Late.Witness
