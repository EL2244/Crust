import Block.Sets.Late.Statement
import Block.Sets.Witness.Statement
import Block.Witness.Quantum
/-! # The late goal can be reached at each key set, it differs from the early one, and round 4 closes a message

Two parties hold the key at `T = 2`, and party 1 is corrupt. The relay of `Block.Sets.Witness` makes a key, a coin and a block under any name, so on each set
and file. It has party 0 take a request and send rounds 1 to 3, and then bets on a fixed signature on the message of that request. A second relay bets only if the
board shows these rounds, and two more go on to round 4. The positive chances are shown along the path of that folder, where the rule adds nothing at key set 4 and the test rejects
the attempt, whose response shows since the keys of its cover are 0. They say nothing on how often, and no witness shows an accepted release. -/
noncomputable section
namespace Block.Sets.Late.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Block.Witness (com)
open Sets.Witness (rules Spread caps Relay keygen go look name coin round vow oracle request own)
open MoulinTracked.Signer (lines18)
open Block.Quantum.Witness (oneSlot both)
attribute [local instance] lines18
section
variable [U : Rules]

/-- The same move, in the scheme with late notes. -/
def toLate : (x : Move (Sets.scheme caps)) → Prog (Move (scheme caps)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := scheme caps) z)
  | .step i n x => call (Move.step (S := scheme caps) i n x)
  | .corrupt i => call (Move.corrupt (S := scheme caps) i)
  | .ideal c x => call (Move.ideal (S := scheme caps) c x)
variable (sid : ℕ)
/-- Key generation, a coin and its block in the session `sid`. -/
def before : Relay (Key × Vec 5 ℤ × Task × In) := do
  let (key, dq) ← keygen; let _ ← go (sid + 1) (.inl (.other (.coin sid 0))); let k ← coin sid
  let t := Task.batch 0 ⟨key, com⟩ {0, 1} k
  name sid t
  let (_, d) ← round (sid + 2) (.inl (.other (.batch sid 0 {0, 1} k))) ⟨sid, t, none, []⟩
  let y := In.loaded (d .load) (d .dw)
  vow (sid + 2) y ⟨sid, t, none, [y]⟩; let _ ← go (sid + 2) (.inr .go)
  pure (key, dq, t, y)
variable (a : Slot) (msg : Bytes)
/-- The request to party 0, and whether the game let it run. -/
def asks (key : Key) : Relay Bool := Option.isSome <$> call (Move.step (S := Sets.scheme caps) 0 (sid + 3) (.inl (.sign (request key sid a msg))))
/-- Rounds 2 and 3, with the replies so far and the sum of round 3. -/
def middle (t : Task) (y : In) : Relay ((Fin 768 → Fp) × List In × F) := do
  let w := (← look (.sum (Place.at ⟨sid, t, some (a, msg), [y]⟩))).join.getD 0
  let (_, v) ← round (sid + 3) (.inr (.W (w .W))) ⟨sid, t, some (a, msg), [.W (w .W), y]⟩
  let (_, s) ← round (sid + 3) (.inr (.v (v .v))) ⟨sid, t, some (a, msg), [.v (v .v), .W (w .W), y]⟩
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
  let (key, dq, t, y) ← before sid; let ran ← asks sid a msg key; let (W, L, σ) ← middle sid a msg t y; pure ⟨key, dq, t, ran, W, L, σ, ← bet msg key⟩
/-- It leaves the attempt. -/
def leaver : Adversary (scheme caps) (Forgery τ) := fun _ => (fun k => hand msg k.key k.ran k.sig) <$> (upTo sid a msg).via toLate
/-- The board shows the sum at this place. -/
def seen (p : Place) : Relay Bool := (fun r => r.join.isSome) <$> look (.sum p.at)
/-- It reads no note. It hands in the bet only if the request made the sum of round 1 show, and the sum of round 3 shows. -/
def parter : Relay (Forgery τ) := do
  let (key, _, t, y) ← before sid
  let s₀ ← seen ⟨sid, t, some (a, msg), [y]⟩; let _ ← asks sid a msg key; let s₁ ← seen ⟨sid, t, some (a, msg), [y]⟩
  let (_, L, _) ← middle sid a msg t y; let s₃ ← seen ⟨sid, t, some (a, msg), L⟩
  let sig ← bet msg key
  pure (hand msg key (s₀ = false ∧ s₁ = true ∧ s₃ = true) sig)
/-- Round 4 of party 0. -/
def last (k : Known) := call (R := Move.Reply) (Move.step (S := scheme caps) 0 (sid + 3) (.inr (.sum k.σ)))
/-- The place of round 4. -/
def place4 (k : Known) : Place := ⟨sid, k.t, some (a, msg), .sum k.σ :: k.view⟩
/-- It reads no note. It hands in the bet only if its call for round 4 made the sum of round 4 show. -/
def closer : Adversary (scheme caps) (Forgery τ) := fun _ => do
  let k ← (upTo sid a msg).via toLate
  let s₀ ← (seen (place4 sid a msg k)).via toLate; let _ ← last sid k; let s₁ ← (seen (place4 sid a msg k)).via toLate
  pure (hand msg k.key (k.ran ∧ s₀ = false ∧ s₁ = true) k.sig)
/-- After round 4, party 1 adds its part of the response, and party 0 assembles the signature in its run `sid`. -/
def assembling (k : Known) : Relay Unit := do
  let z := (← look (.sum (Place.at ⟨sid, k.t, some (a, msg), .sum k.σ :: k.view⟩))).join.getD 0
  let p ← (Core.pickOn sid call k.key msg (unpack k.W)).via oracle
  let _ ← go sid (.inl (.coordinate (request k.key sid a msg))); let _ ← go sid (.inr (.last 0 k.W (z .z + own k.dq ((p.map (·.c)).getD 0))))
def honest : Adversary (scheme caps) Key := fun _ => do
  let k ← (upTo sid a msg).via toLate; let _ ← last sid k; (assembling sid a msg k).via toLate; pure k.key
/-- Party 0 noted a valid signature, and its release for the commitment hash of a signature that it noted. -/
def signed : Goal (scheme caps) Key := fun key g => do
  pure ((← g.log.signed ⟨⟨key, com⟩, 0, sid⟩ (request key sid a msg)) ∧ ∃ σ, g.log.Noted 0 sid (.signature σ) ∧ g.log.Noted 0 (sid + 3) (.release σ.ct))
end
/-- The chance of a goal in the scheme with late notes. -/
def chance [Rules] {α : Type} (goal : Goal (scheme caps) α) (A : Adversary (scheme caps) α) : ℝ :=
  (model caps).adv (.random IdealSigner.Oracle.law) {1} goal A
/-- **An honest run signs under late notes.** -/
def Signs : Prop := ∀ D R, Spread D R → letI := rules D R; ∀ sid > 0, ∀ a msg, 0 < chance (signed sid a msg) (honest sid a msg)
/-- **The goal can be reached**, here by a bet, which needs no attempt, by a relay with four calls of the oracles and 29 other moves. -/
def Reached : Prop := ∀ D R, Spread D R → letI := rules D R; ∀ sid > 0, ∀ a msg,
  ((∀ i, Law.Calls Move.isOracle (leaver sid a msg i) 4) ∧ Sends Move.isOracle (leaver sid a msg) 29) ∧ 0 < forgery caps {1} (leaver sid a msg)
/-- One call of `H` in superposition over two points, and then that relay. -/
def probing [Rules] (sid : ℕ) (a : Slot) (msg : Bytes) : Forger caps := ⟨oneSlot, both, fun i =>
  .layer {0} (fun x => .ask (.oracle (.hash [if x then 1 else 0])) fun o => .ret ((o 0).val : ZMod 2)) (_root_.Quantum.after (leaver sid a msg i) .ret)⟩
/-- **A quantum adversary meets the premises and reaches the goal.** -/
def Probes : Prop := ∀ D R, Spread D R → letI := rules D R; ∀ sid > 0, ∀ a msg,
  Counts caps (probing sid a msg) 1 1 4 29 ∧ Block.Quantum.Sized caps 1 1 4 29 ∧ 0 < forgery caps {1} (probing sid a msg).shadow
/-- **The late goal differs from the early one.** One relay, which bets only after party 0 sent rounds 1 to 3 on the message, can win with late notes and never
wins with early notes. -/
def Parts : Prop := ∀ D R, Spread D R → letI := rules D R; ∀ sid > 0, ∀ a msg,
  (0 < forgery caps {1} fun _ => (parter sid a msg).via toLate) ∧ Sets.forgery caps {1} (fun _ => parter sid a msg) = 0
/-- Control: once round 4 shows, the bet can still be valid under a key that was born, and it is no forgery. -/
def Closes : Prop := ∀ D R, Spread D R → letI := rules D R; ∀ sid > 0, ∀ a msg,
  0 < chance ((model caps).bearing.forged 4 fun _ _ => True) (closer sid a msg) ∧ forgery caps {1} (closer sid a msg) = 0
end Block.Sets.Late.Witness
