import SeedEngine.Statement.Batch
import Common.Tools.Law

/-! # The engine on seeds: the protocol

The *environment* is any program that makes the calls of `Call`. It plays the corrupt holders and the coordinator, and it stands
for all honest code outside the engine. This file holds the hash, the streams, the calls and the code of honest parties.

**The premises of `proofs/seed-engine.md` as the model.**
* (P1) The environment names all *known* streams, once and before an honest party first draws a salt. It names any table for each
  program, since positions in a stream depend on the program, and all honest holders read the table of the program that they run.
  Known are the seeds of all sets but `C⁺`, the pair keys with a corrupt end and the keys for covers with a corrupt member.
* (P2) Hidden streams are uniform, and only honest code reads them. The step from keys and a PRF to such streams is no part of
  the bound. Streams under labels of other steps are independent of these and are left out.
* (P3) The environment stores each lasting wire once, as a sharing of degree `f`. A party takes a request only if the lasting
  wires that it needs were stored when the party drew its salt, so they are fixed before the name is hashed. The bound on lucky
  calls asks for values that are fixed by then (`late_wins` in `Witness.Branches`). Carried wires come from batches of the game.
* (P4) Salts are uniform, and no memory is copied. A restart, a timeout or an erased wire makes a party refuse, so the
  environment can play these itself.
* `H'` is a random oracle with classical calls. Names and replies under other keys or set-ups are further inputs of it. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable (G : Setting) [G.Chosen]

/-- A request: the program, the salts, and each carried wire by the last digest of the batch that made it and its index. -/
structure Request where
  prog : G.Program
  salt : G.H → G.Dg
  source : (s : G.S) → G.Car s → G.Dg × G.Out s

/-- The public rules of the key. -/
structure Profile where
  /-- The request that an input holds, if it names this key and set-up and follows the profile. -/
  parse : G.Name → Option G.Request
  /-- The reply to a round that a string holds, if it has the right length and form. -/
  read : G.Program → ℕ → G.Str → Option G.Msg
  /-- The rings that Verdict may test, and those among them that may have rows. -/
  used : Finset G.Rg
  rowed : Finset G.Rg
  /-- A bound on the number of distinct digests and salts in a call. -/
  width : ℕ

/-- The rings that Verdict tests in a batch of the program. -/
def Profile.rings {G : Setting} (X : G.Profile) (P : G.Program) : Finset G.Rg := P.rings.getD X.used

/-! ## The hash and the streams -/

/-- Calls of `H'`. -/
inductive Hash
  | name (x : G.Name)
  | chain (r : ℕ) (g : G.Dg) (e : G.Str)
  | coin (rid : G.Dg) (second : Bool) (o : G.K.Λ)
  | link (g : G.Dg) (dealer : G.H) (i : ℕ) (h : G.Dg) (part : G.K.Λ × G.K.Λ)

/-- The answers. Programs read those of the chain and of coins by `Program.coins` and `Program.expand`. -/
@[reducible] def Hash.Ans : G.Hash → Type
  | .name _ => G.Dg
  | .chain .. => G.Dg × G.Coins × G.Tail
  | .coin .. => G.Expansion × G.Tail
  | .link .. => G.Dg × G.K.Λ

/-- The answers are uniform. -/
def Hash.law : (z : G.Hash) → PMF (Hash.Ans G z)
  | .name _ => (unif G.Dg : PMF G.Dg)
  | .chain .. => (unif (G.Dg × G.Coins × G.Tail) : PMF (G.Dg × G.Coins × G.Tail))
  | .coin .. => (unif (G.Expansion × G.Tail) : PMF (G.Expansion × G.Tail))
  | .link .. => (unif (G.Dg × G.K.Λ) : PMF (G.Dg × G.K.Λ))

/-- The random oracle. -/
def oracle : Env G.Hash (Hash.Ans G) := Env.random (Hash.law G)

/-- All streams under the labels of the engine. The label of a pad or cover holds its round modulo `2¹⁶`. -/
structure Table where
  src : G.Dg → G.Sets → G.Stream
  side : G.Dg → G.Sets → G.Side
  blind : G.Dg → G.Sets → G.H → (c : G.Rg) → G.Tested → (G.ring c).Λ
  join : G.Dg → G.H → G.H → G.Mac
  pad : ZMod (2 ^ 16) → G.Dg → Sym2 G.H → G.Msg
  verdict : G.Dg → G.H → Sym2 G.H → G.Ver
  cover : ZMod (2 ^ 16) → G.Dg → Finset G.H → (b : G.Bundle) → (G.carrier b).T

instance : Fintype G.Msg := inferInstance
instance : Fintype G.Ver := inferInstance
instance : Fintype G.Sets := inferInstance
instance (c : G.Rg) : Fintype (G.Tested → (G.ring c).Λ) := inferInstance
set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 200000 in
instance : Fintype G.Table := Fintype.ofEquiv _ (proxy_equiv% G.Table)
instance : Nonempty G.Table := ⟨⟨fun _ _ => Classical.arbitrary _, fun _ _ => Classical.arbitrary _, 0, 0, 0, 0, 0⟩⟩

variable {G}

/-- The stream of `C⁺` from the first argument, and all others from the second. -/
def pick {β : Type} (hid : β) (known : G.Sets → β) : G.Sets → β := fun U => if U = G.plus then hid else known U

/-- Both ends are honest. -/
def Quiet (a : Sym2 G.H) : Prop := ∀ j ∈ a, j ∉ G.corrupt

/-- The streams that honest parties read. -/
def Table.mix (hid known : G.Table) : G.Table where
  src n := pick (hid.src n G.plus) (known.src n)
  side n := pick (hid.side n G.plus) (known.side n)
  blind n := pick (hid.blind n G.plus) (known.blind n)
  join n j v := if Quiet s(j, v) then hid.join n j v else known.join n j v
  pad r g a := if Quiet a then hid.pad r g a else known.pad r g a
  verdict g v a := if Quiet a then hid.verdict g v a else known.verdict g v a
  cover r g B := if Disjoint B G.corrupt then hid.cover r g B else known.cover r g B

/-! ## Views -/

variable (G) in
/-- The view of a party: the name, and for each round so far what it took and the digest. -/
structure View where
  rid : G.Dg
  steps : List (G.Step × G.Dg)

namespace View
variable (v : G.View)
/-- The steps without their digests. -/
def seen : G.Seen := v.steps.map Prod.fst
/-- The number of replies. -/
def len : ℕ := v.steps.length
/-- The newest digest. -/
def now : G.Dg := (v.steps.getLast?.map Prod.snd).getD v.rid
/-- The view after its first `r` replies. -/
def upto (r : ℕ) : G.View := ⟨v.rid, v.steps.take r⟩
end View

section Steps
variable {Q : Type} {R : Q → Type} (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z))

/-- The calls for the first `n` parts of a list, from `h₀ = g`. Part `i` may read the earlier coins. The result holds the last
digest, the coins and the parts. -/
def grow (g : G.Dg) (j : G.H) (part : ℕ → (ℕ → G.K.Λ) → Prog Q R (G.K.Λ × G.K.Λ)) :
    ℕ → Prog Q R (G.Dg × (ℕ → G.K.Λ) × (ℕ → G.K.Λ × G.K.Λ))
  | 0 => pure (g, 0, 0)
  | i + 1 => do
    let y ← grow g j part i
    let b ← part i y.2.1
    let a : G.Dg × G.K.Λ ← ask (.link g j (i + 1) y.1 b)
    pure (a.1, update y.2.1 i a.2, update y.2.2 i b)

/-- Part `i` of a dealer in a message. -/
def Msg.part (m : G.Msg) (j : G.H) (i : ℕ) : G.K.Λ × G.K.Λ := if h : i < parts G.deep then m (.part j ⟨i, h⟩) else 0

/-- The coins of the trees of these dealers, from their lists in a reply. -/
def trees (P : G.Program) (g : G.Dg) (m : G.Msg) : List G.H → Prog Q R (G.H → ℕ → G.K.Λ)
  | [] => pure 0
  | j :: l => do
    let y ← grow ask g j (fun i _ => pure (m.part j i)) (parts (P.layers j))
    let z ← trees P g m l
    pure (update z j y.2.1)

/-- A party takes the reply to its next round. It stops at a string that it cannot read, if an own list `sent` does not stand, or if
a public test fails. A preparer also stops if the coin of a level meets a node. -/
def advance (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) : Prog Q R (Option G.View) :=
  let r := v.len + 1
  match X.read P r e with
  | none => pure none
  | some m =>
    let m := P.keep r m
    if ∃ x, P.when x = r ∧ P.owner x = some j ∧ m x ≠ sent x then pure none else do
      let a : G.Dg × G.Coins × G.Tail ← ask (.chain r v.now e)
      let o : G.Expansion ← if P.Linked ∧ r = P.tied + 1 then P.expand false <$> ask (.coin v.rid false (m (.coin false)))
        else if P.Linked ∧ r = P.tied + 3 then P.expand true <$> ask (.coin v.rid true (m (.coin true))) else pure 0
      let z ← if r = P.tied + 4 then trees ask P v.now m P.dealers.toList else pure 0
      let v' : G.View := ⟨v.rid, v.steps ++ [(⟨m, P.coins r a.2, o, z⟩, a.1)]⟩
      pure (if (r ≤ P.depth ∧ ¬ P.test r (P.pub (P.replies v'.seen))) ∨
          (j ∈ P.preparers ∧ ∃ c, ∃ i < (P.blocks c).length, r = P.depth + i + 1 ∧ Meets (G.ring c).node (P.coins r a.2 c).2)
        then none else some v')
end Steps

/-! ## Honest parties -/

variable (G) in
/-- What a party holds of an output: its address, its point, and its value if it knows it. -/
structure Held (s : G.S) where
  address : Option G.Address
  point : (G.kind s).P
  value : Option (G.kind s).P

variable (G) in
/-- What a target keeps at a pass: the digest, the public values with the replies of loose places, and the outputs. -/
structure Result where
  digest : G.Dg
  shown : G.Replies
  held : (s : G.S) → G.Out s → Option (G.Held s)

variable (G) in
/-- A run that has formed its name. -/
structure Live where
  req : G.Request
  priv : G.Priv
  vals : G.Vals
  car : G.Cars
  las : G.Lass
  view : G.View
  sent : G.Msg
  got : (p : G.Place) → Option (G.kind (G.sort p)).V

variable (G) in
/-- The state of a run. A live run with `r` replies has sent its message of round `r + 1`, or of Verdict after the last round. -/
inductive Run
  | unused
  | joining (L : G.Live)
  | live (L : G.Live)
  | stopped
  | passed (rid : G.Dg) (out : G.Result)

variable (G) in
/-- What a party sends. -/
inductive Sent
  | stop
  | round (m : G.Msg)
  | verdict (m : G.H → G.Ver)

variable (G) in
/-- The lasting wires that are stored, each with its value and points. -/
abbrev Store := (s : G.S) → G.Las s → Option ((G.kind s).P × (G.H → (G.kind s).P))

/-- Stores a sharing of degree `f`, once. -/
def Store.put (t : G.Store) (s : G.S) (l : G.Las s) (v : (G.kind s).P) (y : G.H → (G.kind s).P) : G.Store :=
  if t s l = none ∧ v ∈ (G.kind s).W ∧ (G.kind s).pts.Shares ((G.kind s).slot (G.lasSlot s l)) Set.univ G.f y v then
    update t s (update (t s) l (some (v, y))) else t

/-- The values, or the points of a holder, of the stored wires. -/
def Store.at (t : G.Store) (o : Option G.H) : G.Lass := fun s l => ((t s l).map fun y => (o.map y.2).getD y.1).getD 0

/-- The tests of a request at party `i`, given its newest salt, its private values, which the program must allow (in `proofs/seed-engine.md` a rule on the environment), what
it holds from batches that it passed, and the store as it
stood when this salt was drawn. -/
def Request.Fits (y : G.Request) (i : G.H) (salt : Option G.Dg) (x : G.Priv)
    (address : G.Dg → (s : G.S) → G.Out s → Option G.Address) (t : G.Store) : Prop :=
  i ∈ y.prog.targets ∧ salt = some (y.salt i) ∧ y.prog.allowed i x ∧ (∀ s l, y.prog.needs s l → (t s l).isSome) ∧
  (∀ s c a, y.prog.reads s c = some a → address (y.source s c).1 s (y.source s c).2 = some a) ∧
  ∀ s c c', (y.prog.reads s c).isSome → (y.prog.reads s c').isSome → y.source s c = y.source s c' → c = c'

/-- The world of a party in a run. -/
def Live.world (L : G.Live) (t : G.Table) : G.World := ⟨⟨t.src L.view.rid, L.vals, L.car, L.las⟩, t.side L.view.rid⟩

/-- The covers of `j` for the round after the view, from the sets of the family that lie among the preparers. -/
def covering (P : G.Program) (t : G.Table) (v : G.View) (j : G.H) : G.Msg
  | .bundle b => (G.carrier b).slots.cover P.preparers {B ∈ G.family | B ⊆ P.preparers} (t.cover (v.len + 1 : ℕ) v.now · b) j
  | _ => 0

/-- The sum of the signed pads of `j` with the other senders, for the round after the view. A bundle takes the cover. -/
def padding (P : G.Program) (t : G.Table) (v : G.View) (j : G.H) (with' : G.H → Prop) : G.Msg := fun x =>
  if x.IsBundle then covering P t v j x else ∑ l ∈ (P.senders x).erase j with with' l, signed j l (t.pad (v.len + 1 : ℕ) v.now s(j, l) x)

/-- The padded terms of `j` for the round after its view, with the entry `y`. -/
def Live.padded (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) : G.Msg := fun x =>
  let P := L.req.prog
  if P.when x = L.view.len + 1 ∧ j ∈ P.senders x then
    P.term (some j) (L.world t) L.view.seen x + padding P t L.view j (fun _ => True) x +
      match x with
      | .prog p => P.privately j (P.own j (L.world t).toHand L.priv) (P.replies L.view.seen) y p
      | _ => 0
  else 0

/-- The padded terms at sum places, which a note may read. -/
def Program.atSums (P : G.Program) (d : G.Msg) : G.Replies := fun p =>
  match P.role p with
  | .sum .. => d (.prog p)
  | _ => 0

/-- The message of `j` for the round after its view, given the coins `z` of its tree. -/
def Live.message (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) (z : ℕ → G.K.Λ) : G.Msg := fun x =>
  let P := L.req.prog
  if P.when x = L.view.len + 1 ∧ P.owner x = some j then
    P.listed (L.world t) L.priv L.view.seen (P.atSums (L.padded t j y)) z x
  else if P.when x = L.view.len + 1 ∧ j ∈ P.senders x then P.cut x (L.padded t j y x) else 0

/-- The other ends of the pads of Verdict toward `w`. -/
def Program.ends (P : G.Program) (w j : G.H) : Finset G.H := if j ∈ P.preparers then (insert w P.preparers).erase j else P.preparers

/-- `m^w_j`, the value of Verdict from `j` toward `w`. An outsider has pads only. -/
def Live.toward (X : G.Profile) (L : G.Live) (t : G.Table) (w j : G.H) : G.Ver := fun c =>
  let P := L.req.prog
  if c ∈ X.rings P then
    (if j ∈ P.preparers then P.blinded c (some j) (L.world t) L.view.seen fun U => t.blind L.view.rid U w c else 0) +
      ∑ l ∈ P.ends w j, signed j l (t.verdict L.view.now w s(j, l) c)
  else 0

/-- A party sends the round after its view, or Verdict. A dealer hashes the coins of its tree as it goes. -/
def Live.send (X : G.Profile) (L : G.Live) (t : G.Table) (j : G.H) (y : G.Entry) : Prog G.Hash (Hash.Ans G) (G.Sent × G.Live) :=
  let P := L.req.prog
  if L.view.len < P.last then do
    let z ← if L.view.len + 1 = P.tied + 4 ∧ j ∈ P.dealers then
        (·.2.1) <$> grow call L.view.now j (fun i z => pure ((L.message t j y z).part j i)) (parts (P.layers j))
      else pure 0
    pure (.round (L.message t j y z), { L with sent := L.message t j y z })
  else pure (.verdict fun w => if j ∈ P.preparers ∧ w ∈ P.targets ∧ w ≠ j then L.toward X t w j else 0, L)

/-- The public values, with the replies of loose places that `j` takes. -/
def Program.showing (P : G.Program) (j : G.H) (e : G.Replies) (got : (p : G.Place) → Option (G.kind (G.sort p)).V) :
    G.Replies := fun p =>
  match P.role p with
  | .loose _ _ none => e p
  | .loose _ _ (some w) => if w = j then (got p).getD 0 else 0
  | _ => P.pub e p

/-- What `j` keeps at a pass. -/
def Live.result (L : G.Live) (t : G.Table) (j : G.H) : G.Result :=
  let P := L.req.prog
  let e := P.replies L.view.seen
  ⟨L.view.now, P.showing j e L.got, fun s o => (P.out s o).map fun u =>
    ⟨u.tag.map fun a => ⟨L.view.rid, a, u.wire.slot, u.knows⟩, P.wire u.wire (some j) (L.world t).toHand e,
      if j ∈ u.knows then some (P.wire u.wire none (P.mine j (L.world t).toHand) e) else none⟩⟩

variable (G) in
/-- The calls of the environment. A run is named by its party `i` and the number `n` of the salt that it took. -/
inductive Call
  | hash (z : G.Hash)
  /-- Names the known streams, as each program reads them. -/
  | fix (known : G.Program → G.Table)
  /-- Stores a lasting wire. -/
  | store (s : G.S) (l : G.Las s) (v : (G.kind s).P) (y : G.H → (G.kind s).P)
  /-- A party draws a salt. -/
  | draw (i : G.H)
  /-- It gets a request and its private values, forms the name, and sends its MACs. -/
  | start (i : G.H) (x : G.Name) (priv : G.Priv)
  /-- The reply to Join, and the entry for round 1 as a function of the values that the party may read after the test. -/
  | join (i : G.H) (n : ℕ) (y : G.Mac) (entry : G.Read → G.Entry)
  /-- The reply to a round, and the entry for the next round. -/
  | reply (i : G.H) (n : ℕ) (e : G.Str) (entry : G.Entry)
  /-- A private reply. -/
  | aside (i : G.H) (n : ℕ) (p : G.Place) (y : (G.kind (G.sort p)).V)
  /-- The reply to Verdict. -/
  | verdict (i : G.H) (n : ℕ) (y : G.Ver)
  /-- What a run keeps at its pass. -/
  | result (i : G.H) (n : ℕ)
  /-- Values known to a party that has passed Join. The late ones show after a first pass on the name only. -/
  | peek (i : G.H) (n : ℕ) (late : Bool)

variable (G) in
/-- The answers. -/
@[reducible] def Call.Ans : G.Call → Type
  | .hash z => Hash.Ans G z
  | .fix _ | .store .. | .aside .. | .verdict .. => Unit
  | .draw _ => Option G.Dg
  | .start .. => Option (G.Dg × (G.H → G.Mac))
  | .join .. | .reply .. => G.Sent
  | .result .. => Option G.Result
  | .peek .. => Option G.Read

/-- A family with one entry changed. -/
def put {β : Type} (s : G.H → ℕ → β) (i : G.H) (n : ℕ) (b : β) : G.H → ℕ → β := update s i (update (s i) n b)

variable (G) in
/-- The state of the honest parties. -/
structure Real where
  hid : G.Table
  known : Option (G.Program → G.Table)
  store : G.Store
  /-- The number of salts drawn, and the newest salt until it is used. -/
  count : G.H → ℕ
  salt : G.H → Option G.Dg
  runs : G.H → ℕ → G.Run
  /-- The program and name of each run that has passed Join. -/
  joined : G.H → ℕ → Option (G.Program × G.Dg)
  /-- The outputs in memory, by last digest. -/
  memory : G.H → G.Dg → (s : G.S) → G.Out s → Option (G.Held s)
  /-- The store as it stood when the party drew its newest salt. -/
  stood : G.H → G.Store := fun _ _ _ => none

/-- The streams that honest parties read in a run of the program. -/
def Real.table (s : G.Real) (P : G.Program) : G.Table := s.hid.mix (s.known.getD (fun _ => s.hid) P)

/-- An honest target has passed on the name. -/
def Passed (runs : G.H → ℕ → G.Run) (rid : G.Dg) : Prop := ∃ i n out, runs i n = .passed rid out

/-- The result of a run. -/
def Run.result : G.Run → Option G.Result
  | .passed _ out => some out
  | _ => none

/-- The honest parties, as a program for each call. -/
def engine (X : G.Profile) : (c : G.Call) → G.Real → Prog G.Hash (Hash.Ans G) (Call.Ans G c × G.Real)
  | .hash z, s => (·, s) <$> call z
  | .fix k, s => pure ((), { s with known := some (s.known.getD k) })
  | .store k l v y, s => pure ((), { s with store := s.store.put k l v y })
  | .draw i, s =>
    if i ∉ G.corrupt ∧ s.known.isSome then
      (fun a => (some a, { s with
        count := update s.count i (s.count i + 1), salt := update s.salt i (some a), stood := update s.stood i s.store })) <$>
        sample (unif G.Dg)
    else pure (none, s)
  | .start i x priv, s =>
    match X.parse x with
    | none => pure (none, s)
    | some y =>
      if y.Fits i (s.salt i) priv (fun g k o => (s.memory i g k o).bind (·.address)) (s.stood i) then do
        let rid : G.Dg ← call (Hash.name x)
        let held (k : G.S) (c : G.Car k) := (y.prog.reads k c).bind fun _ => s.memory i (y.source k c).1 k (y.source k c).2
        let L : G.Live := ⟨y, priv, fun k c => (held k c).bind (·.value), fun k c => ((held k c).map (·.point)).getD 0,
          s.store.at (some i), ⟨rid, []⟩, 0, fun _ => none⟩
        pure (some (rid, fun v => if v ∈ y.prog.targets ∧ v ≠ i then (s.table y.prog).join rid i v else 0),
          { s with salt := update s.salt i none, runs := put s.runs i (s.count i) (.joining L) })
      else pure (none, s)
  | .join i n y entry, s =>
    match s.runs i n with
    | .joining L =>
      if y = ∑ j ∈ L.req.prog.targets.erase i, (s.table L.req.prog).join L.view.rid j i then do
        let o ← L.send X (s.table L.req.prog) i
          (entry (L.req.prog.early i (Program.held i ((s.table L.req.prog).src L.view.rid))))
        pure (o.1, { s with runs := put s.runs i n (.live o.2), joined := put s.joined i n (some (L.req.prog, L.view.rid)) })
      else pure (.stop, { s with runs := put s.runs i n .stopped })
    | _ => pure (.stop, s)
  | .reply i n e entry, s =>
    match s.runs i n with
    | .live L =>
      if L.view.len < L.req.prog.last then do
        match ← advance call X L.req.prog i L.view L.sent e with
        | none => pure (.stop, { s with runs := put s.runs i n .stopped })
        | some v =>
          let o ← Live.send X { L with view := v } (s.table L.req.prog) i entry
          pure (o.1, { s with runs := put s.runs i n (.live o.2) })
      else pure (.stop, { s with runs := put s.runs i n .stopped })
    | _ => pure (.stop, s)
  | .aside i n p y, s =>
    match s.runs i n with
    | .live L => pure ((), { s with runs := put s.runs i n (
        if L.req.prog.target p = some i ∧ L.got p = none then .live { L with got := update L.got p (some y) } else .stopped) })
    | _ => pure ((), s)
  | .verdict i n y, s =>
    match s.runs i n with
    | .live L =>
      if L.view.len = L.req.prog.last ∧ (∀ p, L.req.prog.target p = some i → (L.got p).isSome) ∧
          ∀ c ∈ X.rings L.req.prog, y c + L.toward X (s.table L.req.prog) i i c = 0 then
        let out := L.result (s.table L.req.prog) i
        pure ((), { s with
          runs := put s.runs i n (.passed L.view.rid out), memory := update s.memory i (update (s.memory i) out.digest out.held) })
      else pure ((), { s with runs := put s.runs i n .stopped })
    | _ => pure ((), s)
  | .result i n, s => pure ((s.runs i n).result, s)
  | .peek i n late, s => pure ((s.joined i n).bind fun y =>
      let t := Program.held i ((s.table y.1).src y.2)
      if late then (if Passed s.runs y.2 then some (y.1.late i t) else none) else some (y.1.early i t), s)

/-- The real world: uniform hidden streams, the honest parties, and the random oracle. -/
def real (X : G.Profile) : Env G.Call (Call.Ans G) where
  σ := G.Real × G.oracle.σ
  start := (unif G.Table).bind fun t => G.oracle.start.map fun T =>
    (⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .unused, fun _ _ => none, fun _ _ _ _ => none, fun _ _ _ => none⟩, T)
  answer := under G.oracle.answer (engine X)

end Setting
end SeedEngine
