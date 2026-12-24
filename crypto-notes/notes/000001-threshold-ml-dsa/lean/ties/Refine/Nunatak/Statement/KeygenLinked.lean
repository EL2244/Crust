import Refine.Nunatak.Statement.KeygenBind
import Refine.Nunatak.Statement.KeygenGame
/-!
# The game of key generation on the public calls, over links that are bound to their run

The game of Statement.KeygenGame, in which the honest parties now play the crate's public calls new, round, bind, checked and
finish, under three fixed and distinct identity keys. At rounds 0 and 1 the game forms the Listed anew from the state and this
list, and a call that kept another list counts as one that did not return. The links of rounds 0 and 1 stay ideal: the other honest party's message of the
same run arrives whole or not at all. The adversary sees each reply of round 1 with its head, and gives the corrupt party's
reply with a head of its choice. stripped runs it once in the game on advance. It forms the digests itself, takes the heads
off, and makes a party stop where checked refuses a head. The guess has the same chance in both games, so the heads cost
nothing there.

**Limits.** These links are more than the crate asks of its caller, which authenticates nothing in round 0 and the sender alone
in round 1. The claims hold for a constant digest too, so they show no security from it: Statement.KeygenBound does. The call
hash::sid is a random table at the names of runs and one fixed function at the input of a digest and at the names of pads, and
no term pays for keeping the two apart. stripped needs one hash of 4,843 bytes and the three keys for each delivery of round 1,
which no count sees. At the design's record of a batch the bound with content is SecureRead, as in Statement.KeygenGame, and it
is the one stated here. Its PRF terms are for F, with no step to KMAC. The digest that forms a party's own seed is a
stand-in (opening), and its draws are ideal, with no term. Lists of keys that differ between the parties, other peers and imports are left out.
-/
noncomputable section
namespace Refine.Nunatak.Keygen.Linked
open Classical Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Function
open Wire (world)
open Game (Tables Points onto Phase value slice padLength mean Move)

variable (B : Hashes)
/-- The outside calls of Statement.KeygenGame, with the digest of a run read from B. -/
structure Outside extends Game.Outside B where
  digest : ∀ T n cs x, (onto B (H T n cs)).sha (ascii "nunatak/keygen-run" ++ x) = B.sha (ascii "nunatak/keygen-run" ++ x)
/-- The identity keys of the three parties. -/
abbrev Identity := Std.Array (alloc.vec.Vec U8) 3#usize
/-- The identity keys are distinct, short and not empty. -/
def Keyed (keys : Identity) : Prop := Distinct (identityKeys keys) ∧ ∀ p, (identityKeys keys p).length < 2 ^ 30
/-- A run: the table of Statement.KeygenGame, whose broadcasts of round 1 hold their heads, and the digest of each Bound. -/
structure Table extends Game.Table B where (bound : Party → Option (Std.Array U8 64#usize))
/-- The runs, and whether a call did not return. -/
structure World where (runs : List (Table B)) (broke : Bool)
variable {B} {Yb : Type}
/-- The runs without their digests. -/
def World.plain (w : World B) : Game.World B := ⟨w.runs.map (·.toTable), w.broke⟩
variable (c : Party) (C : Outside B) (T : Tables B) (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field)
  (keys : Identity)
/-- The fresh seed and the secret of the identity that a start takes. -/
def drawn : Std.Array U8 32#usize := Array.repeat 32#usize 1#u8
def lasting : Std.Array U8 32#usize := Array.repeat 32#usize 2#u8
/-- The outside calls of a start. Under the secret and on the input x the first half of the digest is the fixed own seed of
Statement.KeygenGame, and all other bytes that it gives are 3. -/
def opening (X : nunatak.Ext) (x : Bytes) : nunatak.Ext :=
  { X with
    hash_digest := fun k d => ok (if bytes k.val = bytes lasting.val ∧ bytes d.val = x then
      .from (List.replicate 32 0#u8 ++ List.replicate 32 3#u8) (by simp) else Array.repeat 64#usize 3#u8) }
/-- A start, as in Statement.KeygenGame, by the public call new on the list. -/
def start (ρ : Roles) : world.Prog (Unit × Game.World B) := do
  let fresh ← sample (unif (Party → Str32))
  let coins ← sample (unif (Party → Party → (kem B).Coins))
  let made (i : Party) := ((value (@nunatak.keygen.Listed.new
    (opening (C.X T (fresh i) (coins i)) (ownInput (bytes drawn.val) (roleByte ρ) i (identityKeys keys))) ⟨BitVec.ofNat _ i⟩
    (Game.rustRoles ρ) keys drawn lasting 0#u64)).join).bind fun y => if y.keys = keys then some y.state else none
  pure ((), ⟨[⟨ρ, fresh, coins, fun i => (made i).elim .stopped .live, fun _ _ => none⟩], decide (∃ i, made i = none)⟩)
/-- Round 0 is a call of Listed, which holds the state and the list, and each round from 3 on is a call of Keygen. -/
def rounded [nunatak.Ext] (x : nunatak.keygen.Keygen) (z : Slice U8) :
    Option (core.result.Result (nunatak.keygen.Keygen × alloc.vec.Vec U8) nunatak.Abort) :=
  if x.step.val = 0 then (value (nunatak.keygen.Listed.round ⟨x, keys⟩ z)).bind fun
    | .Ok (y, reply) => if y.keys = keys then some (.Ok (y.state, reply)) else none
    | .Err e => some (.Err e)
  else value (nunatak.keygen.Keygen.round x z)
/-- The public call that party i in the state x makes on z, with y the other honest party's reply of round 1: its reply, or
none if it refuses, and the new table. The result is none if the call does not return. -/
def called (t : Table B) (i : Party) (x : nunatak.keygen.Keygen) (z y : Bytes) : Option (Option Bytes × Table B) :=
  letI := C.X T (t.fresh i) (t.coins i)
  let s := x.step.val
  let stop := (none, { t with phase := update t.phase i .stopped })
  let live (x' : nunatak.keygen.Keygen) (reply : alloc.vec.Vec U8) (d : Option (Std.Array U8 64#usize)) : Option Bytes × Table B :=
    (some (bytes reply.val), { t with
      phase := update t.phase i (.live x'), sent := update t.sent s (update (t.sent s) i (some (bytes reply.val)))
      bound := update t.bound i d })
  (slice (if s = 0 then [] else z)).bind fun z =>
    if s = 1 then (value (nunatak.keygen.Listed.bind ⟨x, keys⟩ z)).map fun
      | .Ok (b, reply) => live b.state reply (some b.digest)
      | .Err _ => stop
    else if s = 2 then (t.bound i).bind fun d => (slice y).bind fun y => (value (nunatak.keygen.Bound.checked ⟨x, d⟩
        (if lower i = c then z else y) (if lower i = c then y else z))).map fun
      | .Ok (x', reply) => live x' reply none
      | .Err _ => stop
    else if s = 9 then (value (nunatak.keygen.Keygen.finish x z)).map fun
      | .Ok y => (some [], { t with phase := update t.phase i (.kept y) })
      | .Err _ => stop
    else (rounded keys x z).map fun
      | .Ok (x', reply) => live x' reply none
      | .Err _ => stop
/-- The honest parties. A delivery in round 1 joins the corrupt party's broadcast with the other honest party's of this run, and
one in round 2 gives checked both replies. All other moves are those of Statement.KeygenGame. -/
def host : (m : Move B Yb) → World B → world.Prog (m.Reply × World B)
  | .start ρ, w => (fun r => ((), ⟨w.runs ++ r.2.runs.map (⟨·, fun _ => none⟩), w.broke || r.2.broke⟩)) <$>
      start C T keys ρ
  | .deliver k i bad honest, w => pure (match w.runs[k]? with
      | none => (none, w)
      | some t => match t.phase i with
        | .live x => if i = c ∨ 2 ^ 30 ≤ bad.length then (none, w) else
          let (s, h) := (x.step.val, third i c)
          let y := if honest then t.sent (s - 1) h else none
          let z := if s ≠ 1 then bad else y.elim [] fun y =>
            1 :: (List.finRange 3).flatMap fun j => if j = c then bad else if j = h then y else []
          match called c C T keys t i x z (y.getD []) with
          | none => (none, { w with broke := true })
          | some (o, t) => (o, { w with runs := w.runs.set k t })
        | _ => (none, w))
  | .share k i, w => (·.1, w) <$> Game.host C.toOutside T F c (.share k i) w.plain
  | .batch k i p x, w => (·.1, w) <$> Game.host C.toOutside T F c (.batch k i p x) w.plain
  | .oracle z, w => pure (T z, w)
/-- A run of the game. -/
def play (A : Game.Adversary B Yb) : world.Prog (Prop × World B) := A.serve (host c C T F keys) ⟨[], false⟩
/-- The chance of the adversary's guess on the public calls. -/
def chance (A : Game.Adversary B Yb) : ℝ := mean fun T => world.Pr ((·.1) <$> play c C T F keys A)

/-! ## The reduction to the game on advance -/

/-- What the reduction keeps of a run: the roles, and for each honest party the rounds that it has answered, its broadcast of
round 0 and its digest. -/
structure Memo where (roles : Roles) (stage : Party → ℕ) (hello : Party → Bytes) (digest : Party → Option Bytes)
/-- A delivery for the game on advance: the bytes without the head, and whether the honest party's message passes. -/
def Memo.input (n : Memo) (i : Party) (bad : Bytes) (honest : Bool) : Bytes × Bool :=
  if n.stage i = 2 then (bad.drop 85, honest ∧ ∃ d ∈ n.digest i, bad.take 85 = headOf c d ∧ n.digest (third i c) = some d)
  else (bad, honest)
variable (B) in
/-- The reply on the public calls, and the new memo, after party i took bad and answered y on advance. -/
def Memo.output (n : Memo) (i : Party) (bad y : Bytes) : Bytes × Memo :=
  let d := B.sha (runInput (roleByte n.roles) (identityKeys keys) fun j => if j = c then bad else n.hello j)
  let s := n.stage i
  (if s = 1 then headOf i d ++ y else y, { n with
    stage := update n.stage i (s + 1), hello := if s = 0 then update n.hello i y else n.hello
    digest := if s = 1 then update n.digest i (some d) else n.digest })
/-- One move, as a move of the game on advance. -/
def strip : (m : Move B Yb) → List Memo → Prog (Move B Yb) Move.Reply (m.Reply × List Memo)
  | .start ρ, N => do call (R := Move.Reply) (.start ρ); pure ((), N ++ [⟨ρ, fun _ => 0, fun _ => [], fun _ => none⟩])
  | .deliver k i bad honest, N => match N[k]? with
    | none => pure (none, N)
    | some n => if 2 ^ 30 ≤ bad.length then pure (none, N) else
      (fun o : Option Bytes => o.elim (none, N) fun y => (some (n.output B c keys i bad y).1, N.set k (n.output B c keys i bad y).2)) <$>
        call (R := Move.Reply) (.deliver k i (n.input c i bad honest).1 (n.input c i bad honest).2)
  | .share k i, N => (·, N) <$> call (R := Move.Reply) (.share k i)
  | .batch k i p x, N => (·, N) <$> call (R := Move.Reply) (.batch k i p x)
  | .oracle z, N => (·, N) <$> call (R := Move.Reply) (.oracle z)
/-- The adversary of the game on advance. It runs the adversary on the public calls once. -/
def stripped (A : Game.Adversary B Yb) : Game.Adversary B Yb :=
  (Prod.fst <$> A.serve (strip c keys) [] : Prog (Move B Yb) Move.Reply Prop)

/-! ## The claims -/

/-- **Every call returns.** -/
def Returns : Prop := Words64 → ∀ (B : Hashes) (C : Outside B) (T : Tables B) (Yb : Type)
  (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field) (c : Party) (keys : Identity) (A : Game.Adversary B Yb),
  Points B T → Keyed keys → world.Pr ((·.2.broke = true) <$> play c C T F keys A) = 0
/-- **The public calls play the game on advance.** -/
def Same : Prop := Words64 → ∀ (B : Hashes) (C : Outside B) (Yb : Type)
  (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field) (c : Party) (keys : Identity) (A : Game.Adversary B Yb),
  Keyed keys → chance c C F keys A = Game.chance C.toOutside F c (stripped c keys A)
/-- The reduction makes no more moves of any kind. -/
def Counted : Prop := ∀ (B : Hashes) (Yb : Type) (c : Party) (keys : Identity) (A : Game.Adversary B Yb) (n : ℕ),
  (A.Calls (· matches .start _) n → (stripped c keys A).Calls (· matches .start _) n) ∧
  (A.Calls (· matches .deliver ..) n → (stripped c keys A).Calls (· matches .deliver ..) n) ∧
  (A.Calls (· matches .oracle _) n → (stripped c keys A).Calls (· matches .oracle _) n) ∧
  (A.Calls (· matches .batch ..) n → (stripped c keys A).Calls (· matches .batch ..) n)
open Engine.Keygen.Wire (toLink toPrfMac readBy through) in
open Game (code padName linkMac toWire) in
/-- **Key generation on the public calls realizes the ideal key generation**, over these links: the bound SecureRead of
Statement.KeygenGame, at the adversary stripped. -/
def SecureRead : Prop := Words64 → ∀ (h : Game.Coded) (B : Hashes) (C : Outside B) (Yr Yb : Type) [Fintype Yr] [Nonempty Yr]
  [Fintype Yb] [Nonempty Yb] (rd : Yr → Yb) (F : Str32 → Name → (Yr × Engine.Keygen.Wire.Link padLength) × KRec field)
  (c : Party) (keys : Identity) (A : Game.Adversary B Yb) (n d q : ℕ), Keyed keys → Game.Takes B → Game.Expands B F →
  A.Calls (· matches .start _) n → A.Calls (· matches .deliver ..) d → A.Calls (· matches .oracle _) q →
  let (K, nm, Mac, A') := (code h, padName B, linkMac B, through rd (toWire c (stripped c keys A)))
  |chance c C (readBy rd F) keys A - idealPr F c expandA (toLink K nm Mac F c A')| ≤
    ∑ k ∈ Finset.range n, ((kem B).fails + |(kem B).drawn.cca .closed (Engine.Keygen.Wire.toCca K nm Mac F c expandA A' k)|) +
      |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (Engine.Keygen.Wire.toPrfShared K nm Mac F c expandA A')| +
      |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (Engine.Keygen.Wire.toPrfPair K nm Mac F c expandA A')| +
      |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed Mac (toPrfMac K nm Mac F c expandA A')| +
      d / 2 ^ 256 + slack field n d (q + d)

end Refine.Nunatak.Keygen.Linked
