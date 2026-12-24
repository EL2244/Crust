import Refine.GraupelKeygen.Statement.Late
/-! # Rounds 0 to 22, a whole run at a party, and the coordinator

Rounds 0 to 22 are a session of Refine.MoulinUnaided on an engine E and a program run: nonces, the engine's three rounds with the
pair keys, the program and the final check. Parties and the coordinator test at each of these steps that the reference
string is ready. -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Finset Common _root_.Moulin Refine.MoulinUnaided.Wire

/-! ## Rounds 0 to 22 -/
/-- What a party takes into round 23. -/
structure Checked where (ch : Chan) (coins : Coins) (rows : Kept) (masks : Option Lines)
inductive Phase (ω : Type)
  | nonces | upload (mine : List (Bytes × Bytes)) | key | products | program (next : List Fp → Steps (Kept × ω))
  | final (r : ℕ) (rows : Kept) (masks : Option Lines) (w : ω) | done (x : Checked)
structure Early (ε ω : Type) where (com : Committee) (kem : Bytes) (coins : Coins) (prep : Prep ε) (phase : Phase ω)

variable {ε ω : Type} (O : Calls) (U : Outside) (E : Engine ε ω) (run : Run ω) (ready : Prop)
/-- The fields of rounds 1 to 3. -/
def engineFields (n : ℕ) : ℕ → List Field
  | 1 => commitments 3 .signers .signers :: E.fields .upload n ++ [plain .handed [.bytes 1568] .signers .signers]
  | 2 => tossing' 1 .signers .signers :: E.fields .jointKey n
  | _ => E.fields .multiply n
namespace Early
variable (ch : Chan) (s : Early ε ω) (l : Landed)
/-- C8: one capsule to each other party, with its secret. -/
def encapsulate (c : Coins) : Except Abort (List (Bytes × Bytes)) := (ch.parties.others .all ch.place).mapM fun j => do
  match U.enc (s.com.keys.getD j []) ((← c.stream O .early "kem" (j + 1) []).first 32) with
  | some x => pure x | none => .error .KemKey
/-- The pair keys, from the secrets of both directions. -/
def setKeys (mine : List (Bytes × Bytes)) (got : Bytes) : Except Abort Chan := do
  let me := ch.place
  let keys ← ((ch.parties.others .all me).zip (mine.zip (cut (mine.map fun _ => 1568) got))).mapM fun (j, x, y) =>
    match U.dec s.kem y with
    | none => .error .KemKey
    | some z => let half (secret : Bytes) (a b : ℕ) :=
        U.pairHalf secret (a + 1) (b + 1) (s.com.hash U) (if me < j then x.1 else y) (if me < j then y else x.1)
      pure (j, xor (half x.2 me j) (half z j me))
  pure { ch with key := fun j => (keys.lookup j).getD (ch.key j) }
def final (r : ℕ) (rows : Kept) (masks : Option Lines) (w : ω) : Except Abort (Next × Chan × Early ε ω) := do
  let (p, c, round) ← s.prep.finalCheck O E ch s.coins l w r
  pure (.round round, ch, { s with prep := p, coins := c, phase := .final r rows masks w })
/-- The program's next round, or the final check. An uploader draws its masks under the early key. -/
def proceed : Steps (Kept × ω) → Except Abort (Next × Chan × Early ε ω)
  | .round x next => pure (.round (Prep.opening O ch x), ch, { s with phase := .program next })
  | .done b => do
    let (rows, w) ← b
    let masks ← if ch.party ∧ ch.place < s.com.T then (some <| lines O ·) <$> due (s.coins.key .early) else pure none
    s.final O E ch l 0 rows masks w
def step : Except Abort (Next × Chan × Early ε ω) := do
  check .Task ready
  let round (r : ℕ) (d : List Bytes) := Next.round (withFirst (engineFields E s.com.N r) d)
  match s.phase with
  | .nonces =>
    if ch.party then
      let c ← s.coins.derive O ch.sid
      let mine ← s.encapsulate O U ch c
      let (p, d) ← s.prep.upload O E ch c 3
      pure (round 1 (d ++ [mine.flatMap (·.1)]), ch, { s with coins := c, prep := p, phase := .upload mine })
    else pure (round 1 [], ch, { s with phase := .upload [] })
  | .upload mine =>
    let p := { s.prep with listed := some (l, 0) }
    if ch.party then
      let ch ← s.setKeys U ch mine (l.own.getLastD [])
      let (p, d) ← p.key O E ch s.coins l 1
      pure (round 2 d, ch, { s with prep := p, phase := .key })
    else pure (round 2 [], ch, { s with prep := p, phase := .key })
  | .key =>
    let (p, d) ← if ch.party then s.prep.multiply O E ch s.coins l else pure (s.prep, [])
    pure (round 3 d, ch, { s with prep := p, phase := .products })
  | .products =>
    let p ← s.prep.takeProducts E ch l 0
    let mine := if ch.party then some (p.fresh, p.products, decide (ch.place = 0)) else none
    { s with prep := { p with products := [] } }.proceed O E ch l (run mine (l.values P 0))
  | .program next => s.proceed O E ch l (next (l.values P 0))
  | .final r rows masks w =>
    if r = 4 then pure (.done, ch, { s with phase := .done ⟨{ ch with task := none, next := 1 }, s.coins, rows, masks⟩ })
    else s.final O E ch l (r + 1) rows masks w
  | .done _ => .error .OutOfTurn
end Early
def session : Session (Early ε ω) Checked Unit where
  step ch s l := s.step O U E run ready ch l
  handOut ch _ := E.handOut ch.parties.signers.length
  atParty s := match s.phase with | .done x => .ok x | _ => .error .OutOfTurn
  atCoordinator _ := .ok ()

/-! ## The task and the starts -/
/-- The parts of the one task on a committee. -/
def Committee.task (c : Committee) : List Bytes :=
  [ascii "graupel1", le 1 1, le 1 0, c.hash U, le 1 c.N ++ (List.range' 1 c.N).flatMap (le 2), []]
def Committee.channel (c : Committee) (place : ℕ) (party : Bool) : Chan :=
  ⟨first c.N, place, fun _ => List.replicate 32 0, List.replicate 64 0, List.replicate 64 0, party, some (c.task U), 0, none⟩

/-! ## A party -/
inductive Stage (ε ω : Type) | early (com : Committee) (hk : Bytes) (p : Party (Early ε ω)) | late (s : Late) | over
/-- One of these names of records ends with this hash of a committee and this number, after the 64 bytes that name a key. -/
def Taken (standing : List Bytes) (com : Bytes) (party : ℕ) : Prop := ∃ n ∈ standing, n.drop 64 = com ++ le 1 party
/-- A party starts on its ML-KEM seed, hk, the committee, the names that stand at its host, the task y and a fresh string. -/
def Stage.start (kem hk : Bytes) (c : Committee) (standing : List Bytes) (y fresh : Bytes) : Except Stop (Stage ε ω × Bytes) := do
  test .Committee (c.Valid U ∧ U.pub kem ∈ c.keys)
  test .Committee ¬ Taken standing (c.hash U) (c.keys.idxOf (U.pub kem) + 1)
  let coins : Coins := ⟨hk, fresh, fun _ => none⟩
  engine (check .Task (encode (c.task U) = y ∧ ready))
  let (p, m) ← engine do
    begin O (c.channel U (c.keys.idxOf (U.pub kem)) true) ⟨c, kem, coins, .start, .nonces⟩ ⟨nonces .signers, [← coins.nonce O (c.task U)]⟩
  pure (.early c hk p, m)
/-- One call on the bytes y. An abort ends the run. -/
def Stage.round (y : Bytes) : Stage ε ω → Except Stop Move × Stage ε ω
  | .early c hk p => match Party.round O (session O U E run ready) (some p) y with
    | (.ok (.send m), some p) => (.ok (.send m), .early c hk p)
    | (.ok (.done x), _) => let r := Late.begin O x.ch x.coins x.rows x.masks c hk; (.ok r.1, r.2.elim .over .late)
    | (.ok _, _) => (.error (.Engine .OutOfTurn), .over)
    | (.error a, _) => (.error (.Engine a), .over)
  | .late s => match s.step O U y with
    | .ok r => (.ok r.1, r.2.elim .over .late)
    | .error a => (.error a, .over)
  | .over => (.error (.Engine .OutOfTurn), .over)

/-! ## The coordinator -/
/-- A round from 23 on, with the messages that have come. -/
structure Open where (com : Committee) (round : ℕ) (came : ℕ → Option Bytes)
namespace Open
variable (g : Open)
def owing : List ℕ := (List.range (if g.round = 24 then g.com.T else g.com.N)).filter fun j => g.came j = none
/-- A message holds the uploader's field, the fields of all parties, and in round 24 the points. -/
def own (j : ℕ) : List Form := if j < g.com.T then ofUploaders g.round else []
def middle (j : ℕ) : List Form := (ofAll g.round).flatMap (·.sent (first g.com.N) j)
def points : ℕ := if g.round = 24 then pointBytes * (g.com.N - g.com.T) else 0
def take (j : ℕ) (y : Bytes) : Except Stop Open := do
  test (.Engine .Message) (j ∈ g.owing ∧ Fits (g.own j ++ g.middle j ++ [.bytes g.points]) y)
  pure { g with came := Function.update g.came j (some y) }
/-- The uploaders' fields and the fields of all parties, each as a round of the channel. -/
def uploads : Gather := ⟨[plain .summed (ofUploaders g.round) .signers .signers], first g.com.T,
  fun j => if j < g.com.T then (g.came j).map (·.take (len (g.own j))) else none⟩
def all : Gather := ⟨ofAll g.round, first g.com.N,
  fun j => if g.round = 24 ∧ g.com.T ≤ j then none else (g.came j).map fun y => (y.drop (len (g.own j))).take (len (g.middle j))⟩
def common : Bytes := (g.uploads.landed []).common.flatten ++ (g.all.landed []).common.flatten
/-- The private part for place j: that of the fields, and the points that travel to j. -/
def apart (j : ℕ) : Bytes := (g.all.fields.zipIdx.flatMap fun (f, i) => g.all.own [] j i f) ++
  if g.round = 24 then ((List.range g.com.T).filter (g.com.Travels · j)).flatMap fun i =>
    (((g.came i).getD []).drop (len (g.own i) + pointBytes * #{k ∈ range j | g.com.Travels i k})).take pointBytes else []
end Open
inductive Desk (ε ω : Type) | early (com : Committee) (c : Coordinator (Early ε ω)) | late (g : Open) | over
/-- The reply to each place, and whether it is the last one. -/
structure Replies where (N : ℕ) (reply : ℕ → Bytes) (last : Bool)
def Desk.start (c : Committee) : Except Stop (Desk ε ω × Bytes) := do
  test .Committee (c.Valid U)
  pure (.early c (opens (c.channel U 0 false) ⟨c, List.replicate 64 0, .empty, .start, .nonces⟩ (nonces .signers)), encode (c.task U))
def Desk.owing : Desk ε ω → List ℕ | .early _ c => c.owing | .late g => g.owing | .over => []
def Desk.take (j : ℕ) (y : Bytes) : Desk ε ω → Except Stop Unit × Desk ε ω
  | .early com c => (engine (c.take j y).1, .early com (c.take j y).2)
  | .late g => match g.take j y with | .ok g => (.ok (), .late g) | .error a => (.error a, .late g)
  | .over => (.error (.Engine .OutOfTurn), .over)
def Desk.close : Desk ε ω → Except Stop Replies × Desk ε ω
  | .early com c => match c.close O (session O U E run ready) with
    | (.ok t, c) => (.ok ⟨com.N, t.reply, false⟩, if t.done.isSome then .late ⟨com, 23, fun _ => none⟩ else .early com c)
    | (.error a, c) => (.error (.Engine a), .early com c)
  | .late g => if g.owing ≠ [] then (.error (.Engine .OutOfTurn), .late g) else
    (.ok ⟨g.com.N, fun j => g.common ++ g.apart j, g.round = 32⟩,
      if g.round < 32 then .late ⟨g.com, g.round + 1, fun _ => none⟩ else .over)
  | .over => (.error (.Engine .OutOfTurn), .over)
end Refine.GraupelKeygen
