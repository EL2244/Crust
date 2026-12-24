import Block.Controls.Statement
import Block.Statement.Wire
/-! # The relay on real messages

The relay of `Controls/Statement` now runs on the real messages of `Block.Statement.Wire`. It plays the corrupt parties 1 and 3 as the protocol asks: it takes
off their pads, commits to their check shares, and tags their echoes. It names no key, so their pairs use the default key. The
PRF and the hash of digests are any functions. The honest new party 2 needs the empty echoes of party 0, which the relay cannot
make. The claims have the same chances as over the board. -/
noncomputable section
namespace Block.Controls.Wire
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Suite
open MoulinUnaided hiding Functions suite wireForgery
open Block.Wire (Functions suite wireForgery)
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)

variable {f : Functions}
/-- The relay stops when a message that it waits for is missing. -/
abbrev Net (f : Functions) := OptionT (Prog (Move (Real (protocol caps) (suite f))) Move.Reply)
def move (x : Move (Real (protocol caps) (suite f))) : Net f x.Reply := OptionT.lift (call x)
/-- A stream of a pair with a corrupt party. -/
def stream (x : (suite f).Input) : (suite f).Stream := f.prf default ((suite f).hashed x)
/-- A step of party `i` in its run `n` on a reply with the proof `e`, with the values that it lists and its messages. -/
def go (i n : ℕ) (x : Command τ ⊕ In) (e : (suite f).Proof) : Net f ((Fin 21 → Fq) × List (suite f).Msg) := do
  let y ← OptionT.mk (call (Move.step (S := Real (protocol caps) (suite f)) i n (x.map id (·, e))))
  pure ((y.1.1.map (·.2.2)).getD 0, y.1.2)
def name (sid : ℕ) (t : Task) : Net f Unit := do let _ ← move (.ideal none (.inl (.name sid t ⟨0, 0, 0, 0, 0, 0, 0⟩)))
/-- A step, and the value in its last message less the pad of the pair, at the history `h`. -/
def round (i n : ℕ) (x : Command τ ⊕ In) (e : (suite f).Proof) (p : Place) (h : (suite f).Hist) :
    Net f (((Fin 21 → Fq) × List (suite f).Msg) × Val) := do
  let y ← go i n x e
  let some (.padded m) := y.2.getLast? | failure
  pure (y, m - (stream (.pad, i, i + 1, p.at, h)).1)
/-- A check up to the openings. Party `i + 1` commits to its pad. It gives the proof for the next reply and the history after the check. -/
def vow (i n : ℕ) (x : In) (p : Place) (h : (suite f).Hist) : Net f ((suite f).Proof × (suite f).Hist) := do
  let (_, [.commitment c _]) ← go i n (.inr x) .none | failure
  let y ← OptionT.mk (call (Move.ideal (S := Real (protocol caps) (suite f)) none (.inr (.G (rounds.ctx p) (i + 1) default))))
  let L (j : ℕ) := if j = i then c else (y.1, y.2 + shareBits (-(stream (.check, i, i + 1, p.at, h)).2.1))
  let (_, [.opening r _]) ← go i n (.inr .committed) (.commitments p.at L fun j => (stream (.commitment (L j), j, i, p.at, h)).2.2) | failure
  let R (j : ℕ) := if j = i then r else default; let h' := h ++ [.inl (listOf p.task.S L)]
  pure (.openings p.at R fun j => (stream (.opening (R j), j, i, p.at, h')).2.2, h' ++ [.inr (listOf p.task.S R)])
/-- The proof for party 2 that the check at `p` passed: the first tag in the echo of party 0, and a tag of party 1. -/
def passed (p : Place) (h : (suite f).Hist) (ms : List (suite f).Msg) : (suite f).Proof :=
  .passed p.at (fun j => if j = 0 then (match ms with | .passed (t :: _) :: _ => t | _ => default) else (stream (.passed, j, 2, p.at, h)).2.2) h
/-- Party 0 in key generation or resharing. It also gives the proof for party 2 that the last check passed. -/
def keying (sid : ℕ) (t : Task) (start : Command τ) (list : List In → (suite f).Proof → Net f (Fin 21 → Fq)) :
    Net f ((List In × (suite f).Proof) × Auth × Vec 5 ℤ × Key) := do
  let at' (L : List In) : Place := ⟨sid, t, none, L⟩
  let (_, v) ← round 0 sid (.inl start) .none (at' []) []
  let x₁ := In.sums (v .load) (v .conv).1 (v .conv).2
  let (_, u) ← round 0 sid (.inr x₁) .none (at' [x₁]) []; let sd : LateSeed := ungroup (u .seed)
  let (e, h) ← vow 0 sid (.seed sd) (at' [.seed sd, x₁]) []
  let ((l', ms), o) ← round 0 sid (.inr .go) e (at' [.go, .committed, .seed sd, x₁]) h
  let l ← list [.seed sd, x₁] (passed (at' [.seed sd, x₁]) h ms)
  let t' := invFun slotsAt (o .opened).2.2; let x₃ := In.opened (ungroup (o .opened).1) (o .opened).2.1 t'
  let L := [x₃, .go, .committed, .seed sd, x₁]; let y := In.listed fun j => if j = 0 then l + l' else 0
  let (e, h) ← vow 0 sid x₃ (at' L) h; let (_, ms) ← go 0 sid (.inr y) e
  pure ((y :: L, passed (at' L) h ms), v .load, dqOf (v .load) (v .conv).1, keyOf sd t')
def keygen : Net f (Key × Vec 5 ℤ) := do
  name 0 (.keygen (com 0))
  let (_, _, dq, key) ← keying 0 (.keygen (com 0)) (.keygen (com 0) (.keygen 0)) fun _ _ => pure 0; pure (key, dq)
def reshare (key : Key) : Net f (Auth × Vec 5 ℤ) := do
  let h : Holding τ := ⟨key, com 0⟩; let t := Task.reshare 0 h {0, 1} (com 2)
  let watch (L : List In) (e : (suite f).Proof) := Prod.fst <$> go 2 1 (.inr (.view L)) e
  name 1 t; let _ ← go 2 1 (.inl (.reshare h (com 2) (.reshare 1 0 {0, 1} true))) .none
  let (L, D, dq, _) ← keying 1 t (.reshare h (com 2) (.reshare 1 0 {0, 1} false)) watch
  let _ ← watch L.1 L.2; pure (D, dq)
/-- Party 2 joins the session in its run 5, and the relay asks for the coin. -/
def toss : Net f kit.Pub := do
  let _ ← go 2 5 (.inl (.other (.coin 2 1))) .none; let k ← move (.ideal none (.inl (.coin 2))); OptionT.mk (pure k.join)
/-- A block on the coin `κ` and one attempt of parties 2 and 3. It gives `W` and the sum of the responses. -/
def signOn (κ : kit.Pub) (key : Key) (D : Auth) (dq : Vec 5 ℤ) (msg : Bytes) : Net f ((Fin 768 → Fp) × Vec 5 Fp) := do
  let t := Task.batch 1 ⟨key, com 2⟩ {2, 3} κ; let at' (L : List In) : Place := ⟨2, t, some (0, msg), L⟩
  name 2 t
  let (_, d) ← round 2 2 (.inl (.other (.batch 2 1 {2, 3} κ))) .none ⟨2, t, none, []⟩ []
  let y := In.loaded (d .load - D) (d .dw)
  let (e, h) ← vow 2 2 y ⟨2, t, none, [y]⟩ []; let _ ← go 2 2 (.inr .go) e
  let (_, w) ← round 2 3 (.inl (.sign (request 2 key msg))) .none (at' [y]) h
  let (_, v) ← round 2 3 (.inr (.W (w .W))) .none (at' [.W (w .W), y]) h
  let (_, u) ← round 2 3 (.inr (.v (v .v))) .none (at' [.v (v .v), .W (w .W), y]) h
  let (_, z) ← round 2 3 (.inr (.sum (u .masked))) .none (at' [.sum (u .masked), .v (v .v), .W (w .W), y]) h
  let p ← OptionT.mk ((Core.pickOn call key msg (unpack (w .W))).via fun z => call (Move.oracle (S := Real (protocol caps) (suite f)) z))
  pure (w .W, z .z + embed (scale p.c (-modq dq)))
def sign (key : Key) (D : Auth) (dq : Vec 5 ℤ) (msg : Bytes) : Net f ((Fin 768 → Fp) × Vec 5 Fp) := do signOn (← toss) key D dq msg
def mover : Adversary (Real (protocol caps) (suite f)) Unit := fun _ =>
  (fun _ => ()) <$> OptionT.run do let (key, _) ← keygen; reshare key
def relay (msg : Bytes) : Adversary (Real (protocol caps) (suite f)) (Session τ × Request τ) := fun _ =>
  (fun key => let k := key.getD default; (⟨⟨k, com 0⟩, 2, 4⟩, request 2 k msg)) <$> OptionT.run do
    let (key, _) ← keygen; let (D, dq) ← reshare key; let (W, Z) ← sign key D dq msg
    let _ ← go 2 4 (.inl (.coordinate (request 2 key msg))) .none; let _ ← go 2 4 (.inr (.last 0 W Z)) .none; pure key
/-- Party 2 ended its run 1 with the key of a protected holding, and stores a share. -/
def moved : Goal (Real (protocol caps) (suite f)) Unit := fun _ g => pure (∃ key, (wired (model caps)).Protects g.log false ⟨key, com 0⟩ ∧
  g.log.Noted 2 1 (.key key) ∧ ∃ x ∈ (g.state 2).1.stored 1, x.hold = ⟨key, com 2⟩)
/-- **On real messages, a resharing ends in a stored share** at an honest new party outside the old committee. -/
def Reshares : Prop := ∀ f, chance [] Trial.Moves ≤ (wired (model caps)).adv (.random Oracle.law) {1, 3} (moved (f := f)) mover
/-- **On real messages, the relay delivers** a signature unless one of the named events fails. -/
def Delivers : Prop := ∀ f msg,
  (wired (model caps)).Reaches (.random Oracle.law) {1, 3} (relay (f := f) msg) (1 - chance msg Trial.Passes)
/-- A short `z` with no hints. -/
def bet (key : Key) (msg : Bytes) : Prog Oracle Oracle.Answer (Forgery τ) := do
  let A ← call (Oracle.expandA key.1); let mu ← digest (fun y => call (Oracle.hash y)) ⟨key.1, A, key.2⟩ msg
  let y ← call (Oracle.hash (mu ++ w1Encode (highBits (A.app (offsetVec 0)))))
  pure ⟨⟨key, com 0⟩, msg, take 48 y, offsetVec 0, fun _ => false⟩
def forger (f : Functions) (msg : Bytes) : Adversary (Real (protocol caps) (suite f)) (Forgery τ) := fun _ => do
  let o ← (keygen (f := f)).run
  (bet (o.getD default).1 msg).via fun z => call (Move.oracle (S := Real (protocol caps) (suite f)) z)
/-- **The goal is no empty event on real messages.** After a key generation of parties 0 and 1, a bet on `t₁ = 0` wins with a chance that is
shown only to be positive, on a path with key, masks and matrix 0 and a constant hash. -/
def Forges : Prop := ∀ f msg, 0 < wireForgery f caps {1, 3} (forger f msg)
end Block.Controls.Wire
