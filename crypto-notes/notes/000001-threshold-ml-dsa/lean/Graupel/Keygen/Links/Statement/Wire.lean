import Graupel.Keygen.Links.Statement.Tools
/-! # Graupel's key generation on real messages: rounds 23 to 32, followed by signing

Sections 5 to 7 of specs/graupel-keygen.md, in the order of the crate's steps (Refine.GraupelKeygen.Late). The game is that of
Whole.Statement.Game, with real digests, pads, echoes, commitments, dealt points, coins and stored keys. A party's code holds no
key. It calls its key store, which reads each stream under the key of the pair or under a key of the party's coins.

When a party begins round 23, the coordinator names what rounds 0 to 22 left there: the name of the session, the common parts of
the replies, the key with each corrupt party, and a name for the key with each honest party. Two honest parties hold one key
exactly if they hold one name for it. The true values are among those that the coordinator may name.

*More than the protocol gives.* A reply of another form is ignored, where the crate stops, and the ranges of C3 are left out.
*Differences.* A party reads the streams of the points that come to it after the echo of round 28, where it first needs them.
The crate reads them in round 24, which gives the same values. The group key and the stored record enter by hashes that are any
functions. Each coin names its streams in one call, which does not read the name of the session, as in Whole.Statement.Game.
Each store overwrites the table of the log, so a forgery counts under the key of the last store alone.
*Not modelled:* the expected tags and the mark after the store, durable writes, the binding of places, resharing and the key file. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Moulin (Fp)
open MoulinUnaided (Bits shareBits)
open Checks (Shown)
open Graupel.Release (Entry)
variable (Λ : Tools) (T N : ℕ) (C : Finset Party) (loads : Table → Prop)

/-! ## The key store -/
/-- Party i takes its keys, pads x in round ι, makes or tests a tag for its peer j, reads a dealt point that it sends or gets, encrypts
or decrypts a point that travels, derives a stored key, draws coins, commits to the check share in x and opens it. Anyone calls G. -/
inductive Prim
  | link (i : Party) (names : Party → Λ.KeyName) (keys : Party → Key) | pad (i : Party) (ι : ℕ) (h : Λ.Hist) (x : Padded)
  | tag (i j : Party) (e : Echoed) (h : Λ.Hist) | test (i j : Party) (e : Echoed) (h : Λ.Hist) (t : Key)
  | point (i j : Party) (sends : Bool) (h : Λ.Hist) | encrypt (i j : Party) (h : Λ.Hist) (x : Point)
  | decrypt (i j : Party) (h : Λ.Hist) (c : Point) | stored (i j : Party) (s : Λ.Name)
  | masks (i : Party) (s : Λ.Name) | errors (i : Party) (h : Λ.Hist) | coinKey (i : Party) (h : Λ.Hist) (record : Digest)
  | vow (i : Party) (h : Λ.Hist) (x : Padded) | reveal (i : Party) | G (x : Digest × Party × Digest)
abbrev Prim.Ans : Prim Λ → Type
  | link .. => Unit | pad .. => Padded | tag .. | stored .. | coinKey .. => Key | test .. => Prop
  | point .. | encrypt .. | decrypt .. => Point | masks .. => MaskTape | errors .. => ErrorTape | vow .. | G _ => Vow | reveal _ => Digest
/-- The keys of each party, and its commitment with the opening. -/
structure Ring where
  (names : Party → Party → Λ.KeyName) (keys : Party → Party → Key) (vowed : Party → Option (Vow × Digest))
/-- Programs that call the public oracles and leave the secret streams open. -/
abbrev Base := Prog (Public ⊕ Λ.Secret Λ.Name Λ.Hist) (Two Public.Ans (Tools.Secret.Ans Λ))
variable {Λ}
/-- Runs f for each party at which p holds. -/
def among {Q β : Type} {R : Q → Type} [Zero β] (p : Party → Prop) (f : Party → Prog Q R β) : Prog Q R (Party → β) :=
  each 128 fun j => if p j then f j else pure 0
/-- The other parties of the committee. -/
def Peer (i j : Party) : Prop := j.val < N ∧ j ≠ i
/-- The lesser party of a pair adds, and the other subtracts. -/
def signed (i j : Party) (y : Padded) : Padded := if i < j then y else -y
namespace Ring
variable (w : Ring Λ)
/-- The stream that i reads with j. -/
def stream (i j : Party) (x : Input Λ.Name Λ.Hist) : Base Λ Lines :=
  if j ∈ C then pure (Λ.pair (w.keys i j) (Λ.hashed x)) else .ask (.inr (.inl ((w.names i j, min i j, max i j), x))) .ret
def zeroShare (i : Party) (ι : ℕ) (h : Λ.Hist) : Base Λ Padded := (fun y => ∑ j, signed i j (y j)) <$>
  among (Peer N i) fun j => (·.1) <$> w.stream C i j (min i j, max i j, .pad ι h)
def coins (x : Λ.Drawn Λ.Hist) : Base Λ Coins := .ask (.inr (.inr x)) .ret
def hash (x : Digest × Party × Digest) : Base Λ Vow := .ask (.inl (.inr x)) .ret
/-- **The real key store.** A party commits once. -/
def answer : (x : Prim Λ) → Ring Λ → Base Λ (x.Ans × Ring Λ)
  | .link i names keys, w => pure ((), { w with names := update w.names i names, keys := update w.keys i keys })
  | .pad i ι h x, w => (x + ·, w) <$> w.zeroShare N C i ι h
  | .tag i j e h, w => (·.2.2, w) <$> w.stream C i j (i, j, .tag e h)
  | .test i j e h t, w => (·.2.2 = t, w) <$> w.stream C i j (j, i, .tag e h)
  | .point i j sends h, w => (·.2.1, w) <$> w.stream C i j (if sends then (i, j, .point h.1 h) else (j, i, .point h.1 h))
  | .encrypt i j h x, w => (x + ·.2.1, w) <$> w.stream C i j (i, j, .encrypt h.1 h)
  | .decrypt i j h c, w => (c - ·.2.1, w) <$> w.stream C i j (j, i, .encrypt h.1 h)
  | .stored i j s, w => (·.2.2, w) <$> w.stream C i j (min i j, max i j, .stored s)
  | .masks i s, w => (·.1, w) <$> coins (.masks s i)
  | .errors i h, w => (·.2.1, w) <$> coins (.errors h.1 i h)
  | .coinKey i h record, w => (·.2.2.2, w) <$> coins (.coinKey i h record)
  | .vow i h x, w => match w.vowed i with
    | some c => pure (c.1, w)
    | none => do
      let x := shareBits (x + (← w.zeroShare N C i 31 h)).2.2.2
      let r := (← coins (.opening h.1 i h x)).2.2.1; let y ← hash (Λ.sid h.1, i, r)
      pure ((y.1, y.2 + x), { w with vowed := update w.vowed i ((y.1, y.2 + x), r) })
  | .reveal i, w => pure ((w.vowed i).elim 0 (·.2), w)
  | .G x, w => (·, w) <$> hash x
end Ring

/-! ## A party's steps -/
variable (Λ) in
abbrev Steps := Prog ((Oracle ⊕ Stream) ⊕ Prim Λ) (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ))
def prim (x : Prim Λ) : Steps Λ x.Ans := .ask (.inr x) .ret
/-- What a party sends. A round fills the fields that it uses. -/
structure Message where
  (padded : Padded := 0) (rows : Halves × Vec 6 Fq := 0) (sealed : Party → Point := 0) (shown : Shown layout := 0) (list : Lists := 0)
  (vow : Vow := 0) (opening : Digest := 0) (tags : Party → Key := 0)
/-- The fields of a padded message that round ι sends. -/
def used (ι : ℕ) (x : Padded) : Padded := (if ι = 23 then x.1 else 0, if ι % 2 = 1 then x.2.1 else 0,
  fun f => match f with | .bit _ => 0 | .digit _ => if ι = 28 then x.2.2.1 f else 0 | _ => if ι = 26 then x.2.2.1 f else 0, 0)
variable (Λ) in
/-- The command to begin, and a reply: its common part, the sealed points and the tags. -/
inductive Order
  | begin (name : Λ.Name) (past : List Λ.Past) (names : Party → Λ.KeyName) (keys : Party → Key)
  | reply (p : Part) (sealed : Party → Point) (tags : Party → Key)
/-- The reply of Whole.Statement.Rounds with this common part. The other values are those that the ideal game lets the adversary name. -/
def Part.reply (streams : Party → Point) (extra : Point) (commits : Party → Moulin.F) (handle : Digest) (keys : Party × Party → Key) :
    Part → Reply
  | opened came ω => .opened came ω streams | sums y t => .sums y t extra | coin ω => .coin ω
  | lengths a b c => .lengths a b c | digits J => .digits J | lists ω y => .lists ω y | vows _ => .commits commits
  | openings _ => .store handle keys
variable (Λ) in
/-- A party: the round in which it sent last (as in Whole.Run), its rows, its history now and after round 23, its view, its draws, the
sealed points that came, the sum of its points, its commitment and opening, and the list of commitments. -/
structure Seat where
  (me : Party) (round : ℕ) (held : Held) (hist dealt : Λ.Hist) (view : View) (draw : Draw) (sealed : Party → Point) (points : Point)
  (vow : Vow) (opening : Digest) (vows : Party → Vow)
namespace Seat
variable (s : Seat Λ)
def tagsTo (e : Echoed) : Steps Λ (Party → Key) := among (Peer N s.me) fun j => prim (.tag s.me j e s.hist)
/-- C4: each other party has the right tag on its value. -/
def tested (e : Party → Echoed) (t : Party → Key) : Steps Λ Prop :=
  (fun y => ∀ j, ¬ y j) <$> each 128 fun j => if Peer N s.me j then Not <$> prim (.test s.me j (e j) s.hist (t j)) else pure False
/-- C5: the value that r opens, if it opens the commitment of party j. -/
def opened (j : Party) (r : Digest) : Steps Λ (Option Moulin.F) := (fun y : Vow =>
  if y.1 = (s.vows j).1 then partialInv shareBits ((s.vows j).2 - y.2) else none) <$> prim (.G (Λ.sid s.hist.1, j, r))
/-- The tests of the channel on a reply: the own entry, the tags, the openings, and K6. -/
def hear (t : Party → Key) : Part → Steps Λ Prop
  | .digits _ => s.tested N (fun _ => .weights) t
  | .vows c => (c s.me = s.vow ∧ ·) <$> s.tested N (fun j => .vow (c j)) t
  | .openings r => do
    let ok ← s.tested N (fun j => .opening (r j)) t
    let x ← each 128 fun j => if j.val < N then s.opened j (r j) else pure (some 0)
    pure (r s.me = s.opening ∧ ok ∧ (∀ j, (x j).isSome) ∧ ∑ j, (x j).getD 0 = 0)
  | _ => pure True
/-- The history and the lists after a reply, with the new view. -/
def after (p : Part) (sealed : Party → Point) (v : View) : Seat Λ := let h := (s.hist.1, .inr p :: s.hist.2)
  { s with hist := h, view := v, dealt := if s.round = 23 then h else s.dealt, sealed := if s.round = 24 then sealed else s.sealed
           vows := match p with | .vows c => c | _ => s.vows }
/-- The other tests on the reply, which moves the view to v. -/
def Passes (v : View) : ℕ → Prop
  | 23 => ∀ b, v.came (.bit b) = 1
  | 24 => loads v.table
  | 25 => s.me.val < T → Fits (s.draw.projected v.bits)
  | 26 => v.K1 T ∧ v.K2 T ∧ v.K3 T
  | 28 => v.K4 T
  | 29 => v.lists s.me = s.view.list s.points ∧ v.K5 T N
  | _ => True
/-- The sum of the points that the uploaders deal to the party, as streams or sealed. -/
def gather : Steps Λ Point := (fun y => s.points + ∑ j, y j) <$> among (fun j => j.val < T ∧ j ≠ s.me) fun j =>
  if s.me ∈ follows T N j then prim (.point s.me j false s.dealt) else prim (.decrypt s.me j s.dealt (s.sealed j))
def share : ℕ → Padded := s.view.share s.held (if s.me.val < T then s.draw.own else 0) (if s.me = 0 then 1 else 0)
/-- The message of round ι. -/
def speak (ι : ℕ) : Steps Λ (Message × Seat Λ) :=
  let s := { s with round := ι }; let i := s.me; let h := s.hist
  let padded := used ι <$> prim (.pad i ι h (s.share T ι))
  match ι with
  | 24 => if i.val < T then do
      let f := { s.draw with e := errors (← prim (.errors i h)) }
      let deal := through T N i f.dealt (← among (· ∈ follows T N i) fun j => prim (.point i j true h))
      let c ← among (fun j => Peer N i j ∧ j ∉ follows T N i) fun j => prim (.encrypt i j h (deal j))
      pure ({ rows := f.rows s.view.table, sealed := c }, { s with draw := f, points := deal i })
    else pure ({}, s)
  | 26 => do pure ({ padded := ← padded, shown := if i.val < T then s.draw.projected s.view.bits else 0 }, s)
  | 28 => do pure ({ padded := ← padded, tags := ← s.tagsTo N .weights }, s)
  | 29 => do pure ({ padded := ← padded, list := s.view.list s.points }, s)
  | 30 => do let c ← prim (.vow i h (s.share T 31)); pure ({ vow := c, tags := ← s.tagsTo N (.vow c) }, { s with vow := c })
  | 31 => do let r ← prim (.reveal i); pure ({ opening := r, tags := ← s.tagsTo N (.opening r) }, { s with opening := r })
  | _ => do pure ({ padded := ← padded }, s)
/-- The name of the group key, whose handle is the digest after round 31. -/
def group : Digest := Λ.group (Λ.digest s.hist, s.view.table.toPublished)
/-- Round 32: the share, the stored keys, the coin key, and the tags on the name of the group key. -/
def store : Steps Λ (Message × Secrets) := do
  let i := s.me; let x := coefficientElement fun k => s.view.opened (.ok k) + s.points.1 k
  let keys ← among (Peer N i) fun j => prim (.stored i j s.hist.1)
  let coin ← prim (.coinKey i s.hist (Λ.record (x, keys)))
  pure ({ tags := ← s.tagsTo N (.stored s.group) }, ⟨i, T, N, s.view.table, s.group, x, update keys i coin⟩)
/-- One step. It gives a message, with the secrets to store after round 31. A failed test stops the party. -/
def step : Order Λ → Steps Λ (Option Message × Option Secrets × Seat Λ)
  | .begin name past names keys => if s.round ≠ 22 then pure (none, none, s) else do
      prim (.link s.me names keys)
      let f ← if s.me.val < T then masks <$> prim (.masks s.me name) else pure s.draw
      (fun y => (some y.1, none, y.2)) <$> speak T N { s with hist := (name, past.map .inl), draw := f } 23
  | .reply p sealed tags => let p := p.cut N; let stop := pure (none, none, { s with round := 0 })
    match s.view.take s.round (p.reply 0 0 0 0 0) with
    | none => pure (none, none, s)
    | some next => do
      if ¬ (← s.hear N tags p) then stop else
      let s := { s with points := ← if s.round = 28 then s.gather T N else pure s.points }
      let v ← next.via fun z => .ask (.inl z) .ret
      if ¬ s.Passes T N loads v s.round then stop else
      let s := s.after p sealed v
      if s.round = 31 then (fun y => (some y.1, some y.2, { s with round := 32 })) <$> s.store T N
      else (fun y => (some y.1, none, y.2)) <$> s.speak T N (s.round + 1)
def blank (i : Party) : Seat Λ := ⟨i, 21, 0, (default, []), (default, []), .start, ⟨0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩
end Seat

/-! ## The game -/
variable (Λ) {E : Evaluator} (F : Primitives E)
/-- The moves of signing, the calls of the streams and of G, and an order to a party in key generation. -/
abbrev Call := Move (scheme F T N) ⊕ Stream ⊕ (Digest × Party × Digest) ⊕ Party × Order Λ
abbrev Call.Ans : Call Λ T N F → Type
  | .inl x => x.Reply | .inr (.inl z) => z.Ans | .inr (.inr (.inl _)) => Vow | .inr (.inr (.inr _)) => Option Message
/-- The parties in key generation and in signing, and the record of answered attempts. -/
abbrev Floor := (Party → Seat Λ) × Config (scheme F T N) × List Entry
def onOracles {α : Type} (p : Prog Oracle Oracle.Ans α) : Steps Λ α := p.via fun x => .ask (.inl (.inl x)) .ret
/-- The answers, over the key store. A move of signing runs if it calls an oracle or goes to a party that has stored. -/
def front : (x : Call Λ T N F) → Floor Λ T N F → Steps Λ (x.Ans × Floor Λ T N F)
  | .inl x, (s, g, l) => if (match x with | .oracle _ => True | .step i .. => (s i).round = 32 | _ => False) then
      (fun r => (r.1, s, r.2, entries T N F g x r.1 ++ l)) <$> onOracles Λ ((model F T N).answer x g)
    else pure (Tamper.refusal F T N x, s, g, l)
  | .inr (.inl z), u => .ask (.inl (.inr z)) fun r => .ret (r, u)
  | .inr (.inr (.inl x)), u => (·, u) <$> prim (.G x)
  | .inr (.inr (.inr (i, o))), (s, g, l) => if i ∉ honest N C then pure (none, s, g, l) else
      (fun y => (y.1, update s i y.2.2, y.2.1.elim g fun p => ⟨{ g.log with pub := p.table },
        update g.state i ⟨p, fun _ => .idle, fun _ => none⟩, ()⟩, l)) <$> (s i).step T N loads o
/-- The oracles pass on, and the key store answers. -/
def below : (x : (Oracle ⊕ Stream) ⊕ Prim Λ) → Ring Λ → Base Λ (Two (Two Oracle.Ans Stream.Ans) (Prim.Ans Λ) x × Ring Λ)
  | .inl z, w => .ask (.inl (.inl z)) fun r => .ret (r, w)
  | .inr x, w => Ring.answer N C x w
/-- **Key generation on real messages followed by signing**, as a protocol over the engine. As a Host it reads the secret streams from
a random function of their inputs before the hash. Keys puts the PRF and the hash in its place. -/
def wire : Host (Forgery types) where
  S := Floor Λ T N F × Ring Λ
  Z := Public ⊕ Λ.Secret Λ.Name Λ.Hist
  Q := Call Λ T N F
  I := Unit
  V := Two Public.Ans (Tools.Secret.Ans Λ)
  R := Call.Ans Λ T N F
  ν | .inl z => z.dist | .inr z => Tools.Secret.dist Λ z
  init := pure ((), (Seat.blank, ⟨⟨View.start.table, C.toList.map .corrupt⟩,
    fun i => ⟨⟨i, T, N, View.start.table, 0, 0, 0⟩, fun _ => .idle, fun _ => none⟩, ()⟩, []), ⟨default, 0, fun _ => none⟩)
  enter h s := pure ((fun i => { s.1.1 i with held := h i, round := 22 }, s.1.2), s.2)
  answer x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (front Λ T N C loads F x s.1).serve (below Λ N C) s.2
  last f s := ((∃ i, (s.1.1 i).round = 32) ∧ ·) <$>
    (Graupel.Release.goal F T N s.1.2.2 f s.1.2.1).via fun x => .ask (.inl (.inl (.inl x))) .ret
abbrev Adversary := (wire Λ T N C loads F).Adversary
end Graupel.Keygen.Links
