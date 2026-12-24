import Block.Sets.Statement
import Block.Witness.Zero
import Block.Witness.Built
/-! # The scheme signs at each key set, and its goal can be reached

Two parties hold the key at `T = 2`, and party 1 is corrupt. A relay plays party 1 and the network as the protocol asks, on named shares that are all 0.
It stops at the first refused move or missing sum, and its goal asks that each signature is built from the four rounds of party 0. The chances are
shown to be positive along one path, on which the key, the nonces, all masks and the MAC keys are 0, the hash is constant and the matrix is a multiple of
the identity on five rows. On this path the centre is 0, the file is not read and the test rejects the attempt, whose response shows since the keys of its
cover are 0. `BlockSigner.Witness.Releases` has accepted attempts, at the ideal signer alone. The size of the chances is not shown. -/
noncomputable section
namespace Block.Sets.Witness
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (lines18)
open BlockSigner (KeySet Rule Params)
open Block.Witness (com gen named0 Built shown)
attribute [local instance] lines18

/-- One coin for each parameter set. -/
@[reducible] def rules (D : KeySet) (R : Rule) : Rules := ⟨D, R, fun _ => 1⟩
/-- At key set 4 the rule has `v₀ = 1` and `v₁ = 0`, and it leaves a row of zeros in place. The other key sets read no rule. -/
def Spread (D : KeySet) (R : Rule) : Prop := D = .four → (R.v₀ = fun _ => Pi.single 0 1) ∧ (R.v₁ = fun _ => 0) ∧ ∀ f A, R.centre f A 0 = 0
variable [U : Rules]
/-- No resharing, two attempts, and the cap on blocks that the claims ask for. -/
def caps : Caps := ⟨0, ∑ k ∈ U.D.sets, U.coins k, 2, 1⟩

/-! ## The relay -/
abbrev Relay := Prog (Move (scheme caps)) Move.Reply
abbrev Shown := Option (ℕ × LateSeed × (Fin 21 → Fq))
def oracle (z : Oracle) : Relay z.Answer := call (Move.oracle (S := scheme caps) z)
/-- A step of party 0 in the run `n`. -/
def go (n : ℕ) (x : Command τ ⊕ In) : Relay Shown := (fun r => r.bind (·.1)) <$> call (Move.step (S := scheme caps) 0 n x)
def look (y : Look rounds) : Relay (Option y.Ans) := call (Move.ideal (S := scheme caps) none (.inr (.inr y)))
def name (sid : ℕ) (t : Task) : Relay Unit := (fun _ => ()) <$> call (Move.ideal (S := scheme caps) none (.inl (.name sid t named0)))
def coin (sid : ℕ) : Relay lines18.Pub :=
  (fun r => r.join.getD (Classical.arbitrary _)) <$> call (Move.ideal (S := scheme caps) none (.inl (.coin sid)))
/-- A step, and the sum that it completes. The corrupt party's share of each such sum is 0. -/
def round (n : ℕ) (x : Command τ ⊕ In) (p : Place) : Relay (Shown × Val) := do
  let o ← go n x; pure (o, (← look (.sum p.at)).join.getD 0)
/-- A reply that a check follows, up to the release of the check share. The corrupt party's check share is 0. -/
def vow (n : ℕ) (x : In) (p : Place) : Relay Unit := do
  let _ ← go n (.inr x); let _ ← look (.offer 0 (some (p.at, 0)) (some p.at)); let _ ← go n (.inr .committed)
/-- Key generation in the session and run 0. It gives the key and the share `dq` of `s₁` that party 1 holds. -/
def keygen : Relay (Key × Vec 5 ℤ) := do
  name 0 gen
  let (_, v) ← round 0 (.inl (.keygen com (.keygen 0))) ⟨0, gen, none, []⟩
  let x₁ := In.sums (v .load) (v .conv).1 (v .conv).2
  let (_, s) ← round 0 (.inr x₁) ⟨0, gen, none, [x₁]⟩
  let sd : LateSeed := ungroup (s .seed)
  vow 0 (.seed sd) ⟨0, gen, none, [.seed sd, x₁]⟩
  let (l, o) ← round 0 (.inr .go) ⟨0, gen, none, [.go, .committed, .seed sd, x₁]⟩
  let t := invFun slotsAt (o .opened).2.2; let x₃ := In.opened (ungroup (o .opened).1) (o .opened).2.1 t
  vow 0 x₃ ⟨0, gen, none, [x₃, .go, .committed, .seed sd, x₁]⟩
  let _ ← go 0 (.inr (.listed fun j => if j = 0 then (l.map (·.2.2)).getD 0 else 0))
  pure (keyOf sd t, dqOf 0 (v .conv).1)
def request (key : Key) (sid : ℕ) (a : Slot) (msg : Bytes) : Request τ := ⟨⟨key, com⟩, {0, 1}, msg, .attempt sid a⟩
/-- The part of party 1 in the response to the challenge `c`. -/
def own (dq : Vec 5 ℤ) (c : Poly) : Vec 5 Fp := embed (scale c (lagrange Fq {0, 1} {0, 1} 1 • modq dq))
/-- A coin, a block and its attempt `a` in the session `sid`. Party 0 takes part in the runs `sid + 1` to `sid + 3` and coordinates in the run `sid`. -/
def sign (key : Key) (dq : Vec 5 ℤ) (sid : ℕ) (a : Slot) (msg : Bytes) : Relay (Session τ × Request τ) := do
  let _ ← go (sid + 1) (.inl (.other (.coin sid 0))); let k ← coin sid
  let t := Task.batch 0 ⟨key, com⟩ {0, 1} k
  name sid t
  let (_, d) ← round (sid + 2) (.inl (.other (.batch sid 0 {0, 1} k))) ⟨sid, t, none, []⟩
  let y := In.loaded (d .load) (d .dw)
  vow (sid + 2) y ⟨sid, t, none, [y]⟩; let _ ← go (sid + 2) (.inr .go)
  let (_, w) ← round (sid + 3) (.inl (.sign (request key sid a msg))) ⟨sid, t, some (a, msg), [y]⟩
  let (_, v) ← round (sid + 3) (.inr (.W (w .W))) ⟨sid, t, some (a, msg), [.W (w .W), y]⟩
  let (_, s) ← round (sid + 3) (.inr (.v (v .v))) ⟨sid, t, some (a, msg), [.v (v .v), .W (w .W), y]⟩
  let (_, z) ← round (sid + 3) (.inr (.sum (s .masked))) ⟨sid, t, some (a, msg), [.sum (s .masked), .v (v .v), .W (w .W), y]⟩
  let p ← (Core.pickOn sid call key msg (unpack (w .W))).via oracle
  let _ ← go sid (.inl (.coordinate (request key sid a msg)))
  let _ ← go sid (.inr (.last 0 (w .W) (z .z + own dq ((p.map (·.c)).getD 0))))
  pure (⟨⟨key, com⟩, 0, sid⟩, request key sid a msg)
/-- The reply is missing: the game refused the move, the board shows no sum, or the session has no coin. -/
def Missing : (x : Move (scheme caps)) → x.Reply → Prop
  | .oracle _, _ => False
  | .ideal _ (.inr (.inr (.sum _))), r => r.join = none
  | .ideal _ (.inl (.coin _)), r => r.join = none
  | .step .., r | .corrupt _, r | .ideal .., r => r = none
/-- The relay `p`, which stops at the first missing reply. -/
def stopping {α : Type} : Relay α → Relay (Option α)
  | .ret a => .ret (some a)
  | .draw μ k => .draw μ fun y => stopping (k y)
  | .ask x k => .ask x fun r => if Missing x r then .ret none else stopping (k r)
/-- The coordinator noted a valid signature, which is built from the sums that the board shows and from the part of party 1. -/
def built : Goal (scheme caps) (Session τ × Request τ) := fun (p, r) g => do
  let cs ← (g.log.notes p.i p.run).mapM fun | .signature s => (some ∘ sampleInBall) <$> call (Oracle.hash s.ct) | _ => pure none
  pure ((← (model caps).delivered (p, r) g) ∧ ∀ c, some c ∈ cs →
    Built g.log id g.state (shown g.shared.2 g.log.Corrupt r.msg) (own (((g.state 0).stored 0).elim 0 (·.dq)) c) p r)
/-- The chance that key generation and then the sessions `l` run with no stop, and that each of them ends in such a signature. -/
def signs (l : List (ℕ × Slot × Bytes)) : ℝ :=
  (model caps).adv (.random Oracle.law) {1} (fun r g => r.elim (pure False) fun r => (∀ x ∈ ·, x) <$> r.mapM (built · g))
    fun _ => stopping do let (key, dq) ← keygen; l.mapM fun x => sign key dq x.1 x.2.1 x.2.2
/-- After key generation, the forger bets that `t₁ = 0` and hands in a short `z` with no hints. -/
def forger (msg : Bytes) : Adversary (scheme caps) (Forgery τ) := fun _ => do
  let (key, _) ← keygen; let A ← oracle (.expandA key.1)
  let mu ← Prog.via oracle (digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg)
  let y ← oracle (.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨⟨key, com⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩

/-! ## The claims -/
omit U
/-- Each file and each set that the key meets have names above each bound, and the caps meet the premise of the claims. -/
def Spells : Prop := ∀ [U : Rules], Fits caps ∧ ∀ file, ∀ k ∈ U.D.sets, ∀ n, ∃ sid > n, fileOf sid = file ∧ setOf sid = k
/-- **The scheme signs**: in one block at each key set, and at key set 4 in two blocks of different sets under one key, for all names, so for all files. -/
def Delivers : Prop := ∀ D R, Spread D R → letI := rules D R; ∀ sid > 0, ∀ a msg, 0 < signs [(sid, a, msg)] ∧
  ∀ sid' > sid + 3, ∀ a' msg', setOf sid ≠ setOf sid' → 0 < signs [(sid, a, msg), (sid', a', msg')]
/-- **The goal of the claims is no empty event.** -/
def Forges : Prop := ∀ [Rules] msg, 0 < forgery caps {1} (forger msg)
/-- Control: with `v₀ = 0` at key set 4, a party that gets `W` calls the oracles for `A` and `μ`, sends nothing and ends the attempt. -/
def Repeated : Prop := ∀ [U : Rules], U.D = .four → (U.R.v₀ = fun _ => 0) → ∀ i n (m : Machine) sid a msg c W, ∀ b ∈ m.loaded sid,
  online i n m sid a msg c [.W W] = do
    let A ← ora (.expandA b.hold.key.1); let _ ← digest (ora <| .hash ·) ⟨b.hold.key.1, A, b.hold.key.2⟩ msg; (m.set n none).quiet
/-- Control: at key set 4 with one coin for each set, a joined session gets no coin once its set has one, and a session of the other set still does. -/
def Capped : Prop := ∀ R (b : Prep) s k sid, letI := rules .four R; b.coins = [(s, k)] → sid ∈ b.joined → sid ≠ s → (Tosses b sid ↔ setOf sid ≠ setOf s)
end Block.Sets.Witness
