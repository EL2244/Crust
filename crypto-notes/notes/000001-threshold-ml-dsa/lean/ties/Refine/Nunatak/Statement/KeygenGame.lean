import Refine.Nunatak.Statement.Keygen
import Nunatak.Engine.Keygen.Statement.Wire
import Common.OracleGames.Statement.Whole
/-!
# The game of key generation on the code

The two honest parties of each run are values of the crate's Keygen. The adversary plays the third party and runs the network:
it starts runs, sees each reply whole, gives an honest party any bytes in place of the messages of round 2 on, and reads the
public key, t₀ and pieces of each share. toWire runs it once as an adversary of the model's byte game (Keygen.Wire), with the
same chance of its guess, so a bound of that game holds for the code.

**The broadcasts.** The parties start by the private call new on a fixed own seed and play the private step advance, which the crate's public calls wrap (Statement.KeygenBind), so
the digest of a run and its test are not in this game. The broadcasts of rounds 0 and 1 are authenticated and bound to their
run, as an ideal link. That is more than the crate asks of its caller, and its test does not give this link, since it pairs
instances across runs: Statement.KeygenBound states the game on the links that the crate asks for. The adversary gives the corrupt party's bytes, and lets the broadcast of the other honest
party of the run through or not. A party takes round 2 only after party 0 has answered round 1. Both honest parties of a run
take one set of roles.

**The outside calls.** The streams under pair keys, the MAC and pads of the links and ML-KEM are any functions. The hashes
that the model takes as random oracles are answered from uniform tables, at the values that the bytes name. The head and the
weights of a chain are drawn apart, where the crate reads both from one stream. A party's fresh string and its seeds of ML-KEM
are uniform. The terms for ML-KEM are for coins hashed with the key, so stock ML-KEM costs one more step for that hash. batch
reads F, which is any function at the names of batches. At the design's record of a batch, whose fields share streams, a
term for F can be large and Secure then bounds nothing. SecureRead is the form for that record: F gives raw values there, the
records are read off them by any function, the terms for F are on the raw values, and the ideal game shows what the function
reads off uniform raw values. No claim here takes the terms for F to KMAC, or pays for a sampler that runs past the raw bytes.

**Left out.** More than one corrupt party or none, corruption after the start, copies of a party's state, timing and the
import. Pair keys, salts, seals and the kind of an abort are not shown. Inputs of 2^30 bytes or more are ignored.
-/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Function MeasureTheory
open Wire (world)

variable (B : Hashes)
abbrev Tables := (x : Call field (kem B)) → x.Reply
/-- No point of the tables is a node, which holds of almost all tables. -/
def Points (T : Tables B) : Prop := ∀ s h, ¬ Engine.Check.IsNode field.nodes (T (.chain s h)).2.2
/-- B with other streams and hashes, and the same ML-KEM. -/
@[reducible] def onto (H : Hashes) : Hashes :=
  { H with coins := B.coins, publicKey := B.publicKey, encaps := B.encaps, decaps := B.decaps }
def zeros : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8
/-- The own seed of each party is a fixed string, whose streams the outside calls answer with the party's draws. -/
def ownOf (_ : Hashes) : Bytes := bytes zeros.val
/-- **The outside calls** of a party, for the tables T, its fresh string n and its coins. On the calls that a party makes
(Valid), the oracles are the tables. The records of F and the links are those of B. -/
structure Outside where
  (X : Tables B → Str32 → (Party → (kem B).Coins) → nunatak.Ext) (H : Tables B → Str32 → (Party → (kem B).Coins) → Hashes)
  runs : ∀ T n cs, Points B T → @Runs (X T n cs) (onto B (H T n cs))
  tables : ∀ T n cs x, Valid x → oracle (onto B (H T n cs)) x = T x
  records : ∀ T n cs, record (onto B (H T n cs)) = record B
  links : ∀ T n cs, tagOn (onto B (H T n cs)) = tagOn B ∧ ∀ st r i j (tag x : Bytes), tag.length = 32 →
    padded (onto B (H T n cs)) st r i j tag x = padded B st r i j tag x
  own : ∀ T n cs, let H := onto B (H T n cs); freshOf H (ownOf H) 0 = n ∧ coinsOf H (ownOf H) = cs

/-! ## The game -/

variable (Yb : Type)
inductive Move (B : Hashes) (Yb : Type)
  | start (roles : Roles)
  | deliver (k : ℕ) (i : Party) (bad : Bytes) (honest : Bool)
  | share (k : ℕ) (i : Party)
  | batch (k : ℕ) (i p : Party) (x : Str64)
  | oracle (z : Call field (kem B))
/-- A share as the adversary reads it: the public key, t₀ and the pieces. -/
abbrev Seen := Bytes × List ℕ × (Party → List ℕ × List ℕ)
variable {B Yb} in
abbrev Move.Reply : Move B Yb → Type
  | .start _ => Unit
  | .deliver .. => Option Bytes
  | .share .. => Option Seen
  | .batch .. => Option Yb
  | .oracle z => z.Reply
inductive Phase | live (x : nunatak.keygen.Keygen) | kept (y : nunatak.keygen.Share) | stopped
/-- A run: its roles, the parties' fresh strings, coins and phases, and their broadcasts. -/
structure Table where
  (roles : Roles) (fresh : Party → Str32) (coins : Party → Party → (kem B).Coins) (phase : Party → Phase)
  (sent : ℕ → Party → Option Bytes)
/-- The runs, and whether a call did not return. -/
structure World where (runs : List (Table B)) (broke : Bool)
def value {α : Type} (r : Result α) : Option α := if h : ∃ a, r = ok a then some h.choose else none
def slice (x : Bytes) : Option (Slice U8) := (value (vec x)).map alloc.vec.Vec.deref
def rustRoles (ρ : Roles) : nunatak.Roles := ⟨⟨BitVec.ofNat _ (ρ 0)⟩, ⟨BitVec.ofNat _ (ρ 1)⟩, ⟨BitVec.ofNat _ (ρ 2)⟩⟩
/-- The bytes of a pad that the model holds, more than any body has. -/
abbrev padLength : ℕ := 2 ^ 16
variable {B Yb} (C : Outside B) (T : Tables B) (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field) (c : Party)
/-- The honest party i, in the state x, takes an input. After rounds 0 and 1 it is made of the corrupt party's bytes z and, if
honest, the other honest party's broadcast, and it is empty without that broadcast. After the later rounds it is z. -/
def step (t : Table B) (i : Party) (x : nunatak.keygen.Keygen) (z : Bytes) (honest : Bool) : Option (Option Bytes × Table B) :=
  let (s, h) := (x.step.val, third i c)
  let input : Bytes := if s = 0 then [] else if 3 ≤ s then z else
    (if honest then t.sent (s - 1) h else none).elim [] fun y =>
      .ofNat 256 s :: (List.finRange 3).flatMap fun j => if j = c then z else if j = h then y else []
  let stop := (none, { t with phase := update t.phase i .stopped })
  letI := C.X T (t.fresh i) (t.coins i)
  (slice input).bind fun y => if s = 9 then (value (nunatak.keygen.Keygen.finish x y)).map fun
      | .Ok y => (some [], { t with phase := update t.phase i (.kept y) })
      | .Err _ => stop
    else (value (nunatak.keygen.Keygen.advance x y)).map fun
      | .Ok (x', reply) => (some (bytes reply.val), { t with
          phase := update t.phase i (.live x'), sent := update t.sent s (update (t.sent s) i (some (bytes reply.val))) })
      | .Err _ => stop
def host : (m : Move B Yb) → World B → world.Prog (m.Reply × World B)
  | .start ρ, w => do
      let fresh ← sample (unif (Party → Str32))
      let coins ← sample (unif (Party → Party → (kem B).Coins))
      let made (i : Party) := (value (@nunatak.keygen.Keygen.new (C.X T (fresh i) (coins i)) ⟨BitVec.ofNat _ i⟩ (rustRoles ρ)
        zeros 0#u64)).join
      pure ((), {
        runs := w.runs ++ [⟨ρ, fresh, coins, fun i => (made i).elim .stopped .live, fun _ _ => none⟩]
        broke := w.broke || decide (∃ i, made i = none) })
  | .deliver k i bad honest, w => pure (match w.runs[k]? with
      | none => (none, w)
      | some t => match t.phase i with
        | .live x => if i = c ∨ 2 ^ 30 ≤ bad.length then (none, w) else match step C T c t i x bad honest with
          | none => (none, { w with broke := true })
          | some (o, t) => (o, { w with runs := w.runs.set k t })
        | _ => (none, w))
  | .share k i, w => pure (if i = c then none else (w.runs[k]?).bind fun t => match t.phase i with
      | .kept y => some (bytes y.pk.val, nats y.t0.val, fun p => (nats (y.s1.val[p.val]!).val, nats (y.s2.val[p.val]!).val))
      | _ => none, w)
  | .batch k i p x, w => pure (if i = c ∨ p = i then none else (w.runs[k]?).bind fun t => match t.phase i with
      | .kept y => some (F (read32 (bytes (y.keys.val[p.val]!).val)) (.inl x)).1.1
      | _ => none, w)
  | .oracle z, w => pure (T z, w)
abbrev Adversary (B : Hashes) (Yb : Type) := Prog (Move B Yb) Move.Reply Prop
def play (A : Adversary B Yb) : world.Prog (Prop × World B) := A.serve (host C T F c) ⟨[], false⟩
instance (z : Call field (kem B)) : MeasurableSpace z.Reply := ⊤
/-- The mean over tables drawn by Call.law: each answer is uniform, except that the point of a chain is uniform among the elements that are no node. -/
def mean (f : Tables B → ℝ) : ℝ := (∫⁻ T, .ofReal (f T) ∂Measure.infinitePi fun z => (Call.law z).toMeasure).toReal
/-- The chance of the adversary's guess on the code. -/
def chance (A : Adversary B Yb) : ℝ := mean fun T => world.Pr ((·.1) <$> play C T F c A)

/-! ## The reduction to the model's game -/

abbrev Above (B : Hashes) (Yb : Type) :=
  Prog (Call field (kem B) ⊕ Engine.Keygen.Wire.Ask field (kem B) Yb) (Two Call.Reply Engine.Keygen.Wire.Ask.Reply)
def askModel (x : Engine.Keygen.Wire.Ask field (kem B) Yb) : Above B Yb x.Reply :=
  call (R := Two Call.Reply Engine.Keygen.Wire.Ask.Reply) (.inr x)
/-- What the relay keeps of a run: the roles, and the rounds that each party has answered. -/
structure Note where (roles : Roles) (stage : Party → ℕ)
variable (B) in
/-- The corrupt party's broadcast of round r, or a message of the other round if the crate refuses the bytes. -/
def broadcast (ρ : Roles) (r : ℕ) (i : Party) (z : Bytes) : Msg field (kem B) :=
  if r = 1 then (if z.length = messageLength ρ 1 c i then .cts (blocksAt z 0 c.val) else .hello default)
  else if z.length ≠ messageLength ρ 0 c i ∨
    c < i ∧ B.encaps ((z.drop (32 + 1568 * (i.val - c.val - 1))).take 1568) (List.replicate 32 0) = none
  then .cts [] else .hello (read32 z, blocksAt z 32 (2 - c.val))
/-- The bytes of each sender in an input after round r, or bytes that no link takes if its head or length is wrong. -/
def senders (ρ : Roles) (r : ℕ) (i : Party) (z : Bytes) : Party → Option Bytes :=
  let len (j : Party) := messageLength ρ r j i
  if z.head?.map Fin.val = some (r + 1) ∧ z.length = 1 + ∑ j, len j then
    fun j => if len j = 0 then none else some ((z.drop (1 + ∑ k with k < j, len k)).take (len j))
  else fun _ => some []
def relay : (m : Move B Yb) → List Note → Above B Yb (m.Reply × List Note)
  | .start ρ, N => do askModel (.start ρ); pure ((), N ++ [⟨ρ, fun _ => 0⟩])
  | .deliver k i z honest, N => match N[k]? with
    | none => pure (none, N)
    | some n => if 2 ^ 30 ≤ z.length then pure (none, N) else do
      let s := n.stage i
      match ← askModel (.deliver k i (some (broadcast B c n.roles (s - 1) i z)) honest (senders n.roles (s - 1) i z)) with
      | none => pure (none, N)
      | some out => pure (some (if s < 2 then (out (i + 1)).elim [] (·.elim (msgBytes B) id)
          else (List.finRange 3).flatMap fun j => (out j).elim [] (·.elim (msgBytes B) id)),
          N.set k { n with stage := update n.stage i (s + 1) })
  | .share k i, N => (fun o => (o.map fun sh => ((PK.of sh.key.1 sh.key.2).encode, .ofFn fun j => (modq (low sh.key.2) j).val,
      fun p => if p = i then ([], []) else (.ofFn fun j => ((sh.pieces p).1 j).val, .ofFn fun j => ((sh.pieces p).2 j).val)), N)) <$>
      askModel (.share k i)
  | .batch k i p x, N => (·, N) <$> askModel (.batch k i p x)
  | .oracle z, N => (·, N) <$> call (R := Two Call.Reply Engine.Keygen.Wire.Ask.Reply) (.inl z)
/-- The adversary of the model's byte game. It runs the adversary on the code once, through relay. -/
def toWire (A : Adversary B Yb) : Engine.Keygen.Wire.Adversary field (kem B) Yb :=
  (Prod.fst <$> A.serve (relay c) [] : Above B Yb Prop)
/-- Each body that is due has its length and reads back, and digests have 64 bytes of their own. -/
structure Coded : Prop where
  one : Injective str64 ∧ ∀ g, (str64 g).length = 64
  fits : ∀ ρ r i j, bodyLength ρ r i j ≤ padLength
  reads : ∀ ρ r i j (b : Body field), Engine.Keygen.Wire.Due ρ r i j b →
    (bodyBytes b).length = bodyLength ρ r i j ∧ readBody ρ r i j (bodyBytes b) = some b
/-- The crate's bytes of bodies, as a code of the byte game. -/
def code (h : Coded) : Engine.Keygen.Wire.Code field padLength :=
  ⟨bodyBytes, readBody, bodyLength, str64, h.one.1, h.one.2, h.fits, h.reads⟩
variable (B) in
/-- The name of a pad, and the MAC of the links. -/
def padName (s : Str64) (tag : Bytes) : Str64 := read64 (B.sha (str64 s ++ tag))
variable (B) in
def linkMac (k : Str32) (y : Bytes) : Engine.Keygen.Wire.Tag := B.mac (str32 k) (label "link") y

/-! ## The claims -/

/-- ML-KEM takes each key that its key generation gives, and whether it takes a key does not turn on the coins. -/
def Takes (B : Hashes) : Prop := (∀ seed m, seed.length = 64 → m.length = 32 → B.encaps (B.publicKey seed) m ≠ none) ∧
  ∀ ek m m', m.length = 32 → m'.length = 32 → B.encaps ek m = none → B.encaps ek m' = none
/-- At a name of key generation, F gives what the crate reads from the streams of the key: the record, the keys of the
links' MAC and the pads. The names of pads have 64 bytes. -/
def Expands (B : Hashes) {Yb : Type} (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field) : Prop :=
  (∀ k s, (F k (.inr s)).2 = record B k s ∧ ∀ (r : Fin 9) (i : Party),
    (F k (.inr s)).1.2.1 (r, i) = read32 (oneUse B (str32 k) (str64 s) "link" (3 * r + i)) ∧
    ∀ n, (F k (.inr s)).1.2.2 (r, i) n = B.str (str32 k) (str64 s) (label "pad") (3 * r + i) n) ∧
  ∀ x : Bytes, x.length = 96 → (B.sha x).length = 64
/-- **Every call returns.** -/
def Returns : Prop := Words64 → ∀ (B : Hashes) (C : Outside B) (T : Tables B) (Yb : Type)
  (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field) (c : Party) (A : Adversary B Yb),
  Points B T → world.Pr ((·.2.broke = true) <$> play C T F c A) = 0
/-- **The code is the model's byte game.** -/
def Carried : Prop := Words64 → ∀ (h : Coded) (B : Hashes) (C : Outside B) (Yb : Type) [Fintype Yb] [Nonempty Yb]
  (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field) (c : Party) (A : Adversary B Yb),
  Takes B → Expands B F →
  chance C F c A = Engine.Keygen.Wire.realPr (code h) (padName B) (linkMac B) F c expandA (toWire c A)
/-- The reduction starts as many runs, and makes as many deliveries, calls of the oracles and reads of batches. -/
def Counted : Prop := ∀ (B : Hashes) (Yb : Type) (c : Party) (A : Adversary B Yb) (n d q b : ℕ),
  A.Calls (· matches .start _) n → A.Calls (· matches .deliver ..) d → A.Calls (· matches .oracle _) q →
  (toWire c A).Calls (· matches .inr (.start _)) n ∧ (toWire c A).Calls (· matches .inr (.deliver ..)) d ∧
    (toWire c A).Calls Sum.isLeft q ∧ (A.Calls (· matches .batch ..) b → (toWire c A).Calls (· matches .inr (.batch ..)) b)
open Engine.Keygen.Wire (toLink toPrfMac) in
/-- **Key generation on the code realizes the ideal key generation.** -/
def Secure : Prop := Words64 → ∀ (h : Coded) (B : Hashes) (C : Outside B) (Yb : Type) [Fintype Yb] [Nonempty Yb]
  (F : Str32 → Name → (Yb × Engine.Keygen.Wire.Link padLength) × KRec field) (c : Party) (A : Adversary B Yb) (n d q : ℕ),
  Takes B → Expands B F →
  A.Calls (· matches .start _) n → A.Calls (· matches .deliver ..) d → A.Calls (· matches .oracle _) q →
  let (K, nm, Mac, A') := (code h, padName B, linkMac B, toWire c A)
  |chance C F c A - idealPr F c expandA (toLink K nm Mac F c A')| ≤
    ∑ k ∈ Finset.range n, ((kem B).fails + |(kem B).drawn.cca .closed (Engine.Keygen.Wire.toCca K nm Mac F c expandA A' k)|) +
      |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (Engine.Keygen.Wire.toPrfShared K nm Mac F c expandA A')| +
      |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (Engine.Keygen.Wire.toPrfPair K nm Mac F c expandA A')| +
      |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed Mac (toPrfMac K nm Mac F c expandA A')| +
      d / 2 ^ 256 + slack field n d (q + d)
open Engine.Keygen.Wire (toLink toPrfMac readBy through) in
/-- **The same, with the records of batches read off raw values** by any function rd. The terms for F ask that the raw values
look uniform, and nothing of rd. -/
def SecureRead : Prop := Words64 → ∀ (h : Coded) (B : Hashes) (C : Outside B) (Yr Yb : Type) [Fintype Yr] [Nonempty Yr]
  [Fintype Yb] [Nonempty Yb] (rd : Yr → Yb) (F : Str32 → Name → (Yr × Engine.Keygen.Wire.Link padLength) × KRec field)
  (c : Party) (A : Adversary B Yb) (n d q : ℕ), Takes B → Expands B F →
  A.Calls (· matches .start _) n → A.Calls (· matches .deliver ..) d → A.Calls (· matches .oracle _) q →
  let (K, nm, Mac, A') := (code h, padName B, linkMac B, through rd (toWire c A))
  |chance C (readBy rd F) c A - idealPr F c expandA (toLink K nm Mac F c A')| ≤
    ∑ k ∈ Finset.range n, ((kem B).fails + |(kem B).drawn.cca .closed (Engine.Keygen.Wire.toCca K nm Mac F c expandA A' k)|) +
      |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (Engine.Keygen.Wire.toPrfShared K nm Mac F c expandA A')| +
      |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed F (Engine.Keygen.Wire.toPrfPair K nm Mac F c expandA A')| +
      |Channels.prfMany (O := Empty) (RO := fun _ => Unit) .closed Mac (toPrfMac K nm Mac F c expandA A')| +
      d / 2 ^ 256 + slack field n d (q + d)

end Refine.Nunatak.Keygen.Game
