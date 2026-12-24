import Block.Played.Statement.Engine
import Block.Joined.Proof.Path.Ruled
import Block.Requests.Joined.Proof.PathRuled
/-! # Corrupt parties, a resharing and a list of attempts on the engine

Committee 0 has the parties 0 and 1, committee 1 has the parties 2 and 3, both at `T = 2`, and the parties 1 and 3 are corrupt. One relay
plays key generation in committee 0, a resharing to committee 1, a block of committee 1, its load and a request, under the rules of `admit`.
In each session of the engine it runs the code of the corrupt parties (`Engine`). In the rounds after the final check it returns fixed
replies and takes uniform values for the check shares of the corrupt party and for the coin of the block. So the stored key is no sum of
the parties' shares, and no signature is made. The chances are shown to be positive along one path. They show that each of these moves is
open in the game, and nothing on how often. -/
noncomputable section
namespace Block.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinBlock.Engine (Crs scene)
open Block.Joined (Params kit Members Job Entry rules)
open Block.Requests (τ' lists model' rounds')
open MoulinUnaided (bitsOf)
variable [Params]

/-! ## The rounds after the final check -/
/-- A step of party `i` in its run `n`, or the part for a release and the place at which a check may pass. -/
inductive Cue | step (i n : ℕ) (x : Command τ ⊕ In) | offer (i : ℕ) (σ : Option (Block.rounds.At × F)) (pass : Block.rounds.At)
abbrev Script := Prog Cue fun _ => Unit
def tell (i n : ℕ) (x : In) : Script Unit := call (Cue.step i n (.inr x))
/-- A reply that a check at the view `x :: L` follows. -/
def check (i n sid : ℕ) (t : Task) (x : In) (L : List In) : Script Unit := do
  let a := Place.at ⟨sid, t, none, x :: L⟩
  tell i n x; call (Cue.offer i (some (a, ← sample (unif F))) a); tell i n .committed
def first : List In := [.seed 0, .sums 0 0 0]
def second : List In := .opened 0 (bitsOf (true, true)) 0 :: .go :: .committed :: first
def key : Key := keyOf 0 0
def old : Holding τ := ⟨key, 2, {0, 1}, 0⟩
def new : Holding τ := ⟨key, 2, {2, 3}, 1⟩
/-- Key generation at party 0. -/
def making : Script Unit := do
  let t := Task.keygen old.com
  call (Cue.step 0 0 (.inl (.keygen old.com (.keygen 0)))); tell 0 0 (.sums 0 0 0); check 0 0 0 t (.seed 0) first.tail
  tell 0 0 .go; check 0 0 0 t (.opened 0 (bitsOf (true, true)) 0) second.tail; tell 0 0 (.listed 0)
/-- The resharing, at the old party 0 and the new party 2. -/
def moving : Script Unit := do
  let t := Task.reshare 0 old {0, 1} new.com
  call (Cue.step 0 1 (.inl (.reshare old new.com (.reshare 1 0 {0, 1} false))))
  call (Cue.step 2 1 (.inl (.reshare old new.com (.reshare 1 0 {0, 1} true))))
  tell 0 1 (.sums 0 0 0); check 0 1 1 t (.seed 0) first.tail
  call (Cue.offer 2 none (Place.at ⟨1, t, none, first⟩)); tell 2 1 (.view first)
  tell 0 1 .go; check 0 1 1 t (.opened 0 (bitsOf (true, true)) 0) second.tail
  call (Cue.offer 2 none (Place.at ⟨1, t, none, second⟩)); tell 2 1 (.view (.listed 0 :: second))
/-- The load of the block, which has the number 3 of party 2's run on the engine. -/
def loading : Script Unit := do
  let k ← sample (unif kit.Pub)
  call (Cue.step 2 4 (.inl (.other (.batch 3 1 {2, 3} k)))); check 2 4 3 (.batch 1 new {2, 3} k) (.loaded 0 0) []; tell 2 4 .go
@[reducible] def four : Members := ⟨4, ![0, 0, 1, 1], fun j => j, fun _ => 2⟩
abbrev made : Job four {1, 3} 3 := ⟨.make 0⟩
abbrev moved : Job four {1, 3} 3 := ⟨.hand ({0, 1} : Finset (Fin 4)) 0 0 1⟩
abbrev drawn : Job four {1, 3} 3 := ⟨.batch ({2, 3} : Finset (Fin 4)) 1 1 238⟩

/-! ## In the game of `Block.Joined` -/
section
open Block.Joined Block.Joined.Path
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
/-- A session of the engine on the string `s`. Its honest runs have the numbers from `o`. -/
def session (s : Crs (Z.setup C R)) (o : ℕ) (t : Job Z C R) (v : Entry) : Plays Q Z C R (Option Unit) := do
  rounds _ (scene (rules 0) s t) o ((Layout.kindOf t).last + 4); call (.pass o v : Play Q Z C R)
def cue : Cue → Prog (Move (scheme Q)) Move.Reply Unit
  | .step i n x => (fun _ => ()) <$> call (Move.step (S := scheme Q) i n x)
  | .offer i σ a => (fun _ => ()) <$> call (Move.ideal (S := scheme Q) none (.inr (.inr (.offer i σ a))))
def request (msg : Bytes) (a : MoulinTracked.Signer.Slot) : Request τ := ⟨new, {2, 3}, msg, .attempt 3 a⟩
def relay (msg : Bytes) (a : MoulinTracked.Signer.Slot) (s : Crs (four.setup {1, 3} 3)) : Plays Q four {1, 3} 3 Unit := do
  let later (p : Script Unit) : Plays Q four {1, 3} 3 Unit := (p.via cue).via move
  let _ ← session s 0 made ⟨0, key, 0, 0⟩; later making
  let _ ← session s 1 moved ⟨1, key, 0, 0⟩; later moving
  let _ ← session s 3 drawn ⟨3, key, 0, 0⟩; later loading
  later (call (.step 2 5 (.inl (.sign (request msg a)))))
/-- **Corrupt parties take part in each session, and the key moves.** Party 0 ends key generation with the key, party 2 ends the resharing with it,
and party 2 answers a request for any attempt of the block. -/
def Plays : Prop := ∀ msg a, 0 < played ⟨1, 1, 1, 1⟩ four {1, 3} 3 (fun _ g => pure (g.log.Born old ∧ g.log.Noted 2 1 (.key key) ∧
  g.log.Answered 2 (request msg a))) 4 fun i => relay msg a i.2
end

/-! ## In the game of `Block.Listed` -/
namespace Listed
open Block.Listed Block.Listed.Path
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
def session (s : Crs (Z.setup C R)) (o : ℕ) (t : Job Z C R) (v : Entry) : Path.Plays Q Z C R (Option Unit) := do
  rounds _ (scene (rules 0) s t) o ((Joined.Layout.kindOf t).last + 4); call (.pass o v : Play Q Z C R)
def com (c : Committee τ) : Committee τ' := ⟨c.T, c.parties, c.label⟩
def hold (h : Holding τ) : Holding τ' := ⟨h.key, com h.com⟩
def input : Command τ ⊕ In → Command τ' ⊕ In ⊕ Requests.Reply
  | .inl (.keygen c x) => .inl (.keygen (com c) (.inl x))
  | .inl (.reshare h c x) => .inl (.reshare (hold h) (com c) (.inl x))
  | .inl (.other x) => .inl (.other (.inl x))
  | .inl _ => .inr (.inl .go)
  | .inr x => .inr (.inl x)
def place (a : Block.rounds.At) : rounds'.At := (.inl a.1, a.2)
def cue : Cue → Prog (Move (lists Q)) Move.Reply Unit
  | .step i n x => (fun _ => ()) <$> call (Move.step (S := lists Q) i n (input x))
  | .offer i σ a => (fun _ => ()) <$> call (Move.ideal (S := lists Q) none (.inr (.inr (.offer i (σ.map fun y => (place y.1, y.2)) (place a)))))
def request (msg : Bytes) (a b : MoulinTracked.Signer.Slot) : Request τ' := ⟨hold new, {2, 3}, msg, .inr (3, [a, b])⟩
def relay (msg : Bytes) (a b : MoulinTracked.Signer.Slot) (s : Crs (four.setup {1, 3} 3)) : Path.Plays Q four {1, 3} 3 Unit := do
  let later (p : Script Unit) : Path.Plays Q four {1, 3} 3 Unit := (p.via cue).via move
  let _ ← session s 0 made ⟨0, key, 0, 0⟩; later making
  let _ ← session s 1 moved ⟨1, key, 0, 0⟩; later moving
  let _ ← session s 3 drawn ⟨3, key, 0, 0⟩; later loading
  let _ ← move (.step 2 5 (.inl (.sign (request msg a b))))
/-- **A request that lists two attempts is answered on the engine**, and both attempts are spent. -/
def Plays : Prop := ∀ msg a b, a ≠ b → 0 < played ⟨1, 1, 2, 1⟩ four {1, 3} 3 (fun _ g => pure (g.log.Born (hold old) ∧
  g.log.Answered 2 (request msg a b) ∧ (3, a) ∈ (g.state 2).1.spent ∧ (3, b) ∈ (g.state 2).1.spent)) 4 fun i => relay msg a b i.2
end Listed
end Block.Played
