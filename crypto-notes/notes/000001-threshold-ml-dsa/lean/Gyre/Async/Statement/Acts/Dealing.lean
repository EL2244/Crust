import Gyre.Async.Statement.Acts.Base
/-! # The acts of box D

This module defines the acts of box D (dealing). Each act names its session `s` and the number `b` of the dealing. The
adversary picks the act and its time, so a wait in the specification is no guard.

Rule R8 binds each act that reads a DEAL. The counted header comes from the held DEAL `b`. The lengths and call 0 of a
later dealing come from the held DEALs before it (rules X3 and D5). `au` says whether a party's signature passes.

Some rules only take acts away: the bar of rule D17, the leave of rule R12 to drop bodies, the caps of bytes A12 and
their refusals of frames to or from the dealer, and the last sentence of rule D10 with its condition on the good of
the asker. The adversary picks each act, so the model leaves these rules out. That serves claims on safety, and no
claim here says that an act is enabled.

In the specification, a complaint, help or relay names the counted header, and a member drops one that names another
header. Here it names the dealing and the dealer instead. Each member tests it under the header that its held DEAL
counts.

The caps of rule R17 only delay answers and tests of signatures, under either count that rule R17 allows. By rule R1
an input takes effect only after all its tests. So the model leaves these caps out. -/

namespace Gyre.Async

namespace Flag
/-- Rule D15: member `h` sends help exactly when it has convicted dealer `i` in this dealing. The flag sends help with no
conviction. -/
def helpUntested : Flag := ⟨24⟩
/-- Rule D10: the answer to `h` holds the leaf at `h` of member `l`. The flag sends every leaf of `root_l`. -/
def leavesAllPlaces : Flag := ⟨2303⟩
/-- Rule R5: a process makes each message once. The flag lets a member deal a dealing again. -/
def dealTwice : Flag := ⟨2307⟩
/-- Rule D16: member `r` tests helps until those of f + 1 positions pass. The flag takes f helps. -/
def helpFew : Flag := ⟨2310⟩
/-- Rule D16: a help passes if its leaf is valid and `k_h(0)` agrees with its total at `h`. The flag drops both tests. -/
def helpAnyItem : Flag := ⟨2326⟩
/-- Rule D9: a member says good only if it is the dealer, or if its own key, item and path pass under its own header. The
flag lets its statement say good on each own header. -/
def goodUntested : Flag := ⟨3550⟩
/-- Rule D11: member `h` forwards the leaf to `l`. The flag forwards the leaf to every member. -/
def forwardToAll : Flag := ⟨3551⟩
/-- Rule D14: if key and total disagree, the member convicts `i` in this dealing and sends a complaint to all members but
`i`. The flag sends the complaint also when key and total agree. -/
def complainOnPass : Flag := ⟨3552⟩
/-- Rule D14: a member uses `k_l(0)` and the total of the leaves only if they agree at `l`. The flag uses them without the
test. -/
def rebuildUntested : Flag := ⟨3553⟩
/-- Rule D3: the point of `l` is the value plus the entry at its place in the item of `l`. The flag sends the points
themselves as the item. -/
def dealNoPad : Flag := ⟨3554⟩
/-- Rule D5 and box P: to mask a value, a member publishes the value less its own mask at the place. The flag lets the
dealer publish its values with no mask. -/
def dealNoMasks : Flag := ⟨3555⟩
/-- Rule D3: the header names a set N of f members other than `i`. The flag lets the dealer take any list as N. -/
def dealAnyN : Flag := ⟨3824⟩
/-- Rule D5: call 0 hashes the hashes of DEAL 1 to b - 1. Rule R8: a member tests no frame that reads a decision that it
does not hold. The flag drops the test that the header names the held DEALs when a member tests what the dealer sent
it. -/
def goodAnyPrev : Flag := ⟨3825⟩
/-- Rule D13: a member uses only points that passed under the counted header. The flag uses points that passed under the
member's own header. -/
def ptsOwnHeader : Flag := ⟨3826⟩
/-- Rule D11: a member says done once it says good and has, for each member other than `i` and itself, counted a good on
that header or forwarded a valid leaf. The flag lets its statement say done on each own header. -/
def doneUntested : Flag := ⟨3827⟩
/-- Rules D14 to D16 test under the counted header. The flag tests a rebuilt key under the own header of `l`. -/
def rebuildOwnHeader : Flag := ⟨3828⟩
/-- Rule D14: a complaint holds valid stubs of its sender `l`. The flag `complaintAnyPosition` takes stubs of the position
that the first stub names. -/
def complaintAnyPosition : Flag := ⟨3829⟩
/-- Rules D14 to D16 test under the counted header. The flag tests helps under the own header of `r`. -/
def helpOwnHeader : Flag := ⟨3830⟩
/-- Rule D16: member `r` reads helps of f + 1 positions. Rule R9: each count is of distinct positions. The flag drops the
test that the positions are distinct members. -/
def helpRepeat : Flag := ⟨3831⟩
/-- Rule D6: dealer `i` sends each member `l` the header, `k_l`, the item and the path of its total. The flag sends each
member the key and item of the first member after `i`. -/
def dealWrongKey : Flag := ⟨3834⟩
/-- Rule D15: member `h` helps only if it said good on the counted header. The flag helps from the dealer's frame, whether
or not it passed. -/
def helpUnpassed : Flag := ⟨3835⟩
/-- Rule D14: a member convicts on a complaint only if its stubs are valid. The flag drops the test of the stubs. -/
def complaintAnyStubs : Flag := ⟨5103⟩
/-- Rule D16: member `r` waits for helps only after it has convicted dealer `i` in this dealing. The flag lets `r` relay
with no conviction. -/
def relayUnconvicted : Flag := ⟨5104⟩
/-- Rule D16: member `r` sends each `l` the values at `l`. The flag sends the values at 0. -/
def relayAtZero : Flag := ⟨5105⟩
/-- Rules D16 and R9: member `l` decodes relays from 2f + 1 senders on polynomials of degree f. The flag takes any f + 1
relays. -/
def relayFew : Flag := ⟨5106⟩
end Flag

/-- An act of box D. Each act names its session `s`. Each act other than `good` names the dealing's number `b`; for `good`
the header `H` carries it. `i` is a dealer, `h` a member that asks, and `l` a member that gets a leaf or complains.
`hs` lists the positions whose leaves, helps or relays the act reads. -/
inductive DealAct (P A : Type) where
  /-- The member deals dealing `b` with the keys `keys` and the set `N`. -/
  | deal (s : Sid P A) (b : ℕ) (keys : List (List A)) (N : List ℕ)
  /-- The member tests its key and item from dealer `i` under the header `H`. -/
  | good (s : Sid P A) (i : ℕ) (H : Header P A)
  /-- The member makes a statement on dealing `b`. It leaves out the dealers in `left` and does not yet say done on the
  dealers in `undone`. -/
  | state (s : Sid P A) (b : ℕ) (left : List ℕ := []) (undone : List ℕ := [])
  | ask (s : Sid P A) (b i : ℕ)
  | answer (s : Sid P A) (b h : ℕ)
  | forward (s : Sid P A) (b i l : ℕ)
  | rebuild (s : Sid P A) (b i : ℕ) (hs : List ℕ)
  | confirm (s : Sid P A) (b i l : ℕ)
  | help (s : Sid P A) (b i : ℕ)
  | relay (s : Sid P A) (b i l : ℕ) (hs : List ℕ)
  | helped (s : Sid P A) (b i : ℕ) (hs : List ℕ)

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

/-- Rule R4: a message from position `j` to position `l`. A member takes its own messages from memory. So a message to
itself becomes a `got` fact, and a message to another position becomes a `made` fact. -/
def toPosition (s : Sid P A) (j l : ℕ) (pay : Pay P A) : Fact P A := if l = j then .got s j pay else .made s l pay

/-- What a statement says, given what the member could say of each dealer in position order. It says nothing on the
dealers in `left`, and it says no done on the dealers in `undone`. -/
def lagged (left undone : List ℕ) (about : List (Option (Say P A))) : List (Option (Say P A)) :=
  about.zipIdx.map fun y => (y.1.filter fun _ => decide (y.2 + 1 ∉ left)).map fun z =>
    { z with done := z.done && decide (y.2 + 1 ∉ undone) }

omit [CommRing A] [DecidableEq A] [DecidableEq P] in
@[simp] theorem lagged_nil (about : List (Option (Say P A))) : lagged [] [] about = about := by
  have : ∀ y : Option (Say P A) × ℕ, ((y.1.filter fun _ => decide (y.2 + 1 ∉ ([] : List ℕ))).map fun z =>
      { z with done := z.done && decide (y.2 + 1 ∉ ([] : List ℕ)) }) = y.1 := fun y => by
    cases y.1 <;> simp [Option.filter]
  simp only [lagged, this, List.zipIdx_map_fst]

namespace Proc

variable (x : Proc P A)

/-- Rule R5: the member at position `j` has made a message of name `nm` to position `l`. For `l = j`, the test is whether
the member holds a frame of that name from `j`. -/
def madeTo (s : Sid P A) (j l : ℕ) (nm : Name) : Bool :=
  if l = j then (x.frame s j nm).isSome
  else x.mem.any fun y => match y with
    | .made s' l' pay => decide (s' = s ∧ l' = l ∧ pay.name = nm)
    | _ => false

/-- Rule D9: the member says good on the header `H` of dealer `i`. A good fact holds the dealer's own dealing, or a key
and item that passed.

By rule D9, a member says good on no further dealing of a party that it has convicted (rule D14) while it runs. The
model reads this ban against the order of the facts: a good stands if no conviction of that party came before it. This
covers the reading in which a member says good when its key and item pass. It also covers the reading in which it says
good when it signs, since the adversary may delay `actGood` until after the ban.

A ban covers all lives of a process (rule L6), and the game starts a new process with no ban for each life. An
informal argument shows that this removes no run. The adversary may delay `actGood` at the new process until its log
has DEAL `b`, and the statements are then those of the specification. -/
def saysGood (s : Sid P A) (i : ℕ) (H : Header P A) : Bool :=
  (x.goodOn s i H).isSome && !(s.party i).any (Proc.bans { x with mem := x.mem.dropWhile fun y => match y with
    | .good s' i' H' .. => !decide (s' = s ∧ i' = i ∧ H' = H)
    | _ => true })

end Proc

namespace Ctx

variable (c : Ctx K A P) (F : Faults) (au : P → Signed P A → Bool) (x : Proc P A)

/-- Rule R8 for box D: the process holds the DEALs before the dealing of `H`, and `H` was made on them. The dealing's
lengths (rule X3) and call 0 (rule D5) read these DEALs. So a key and item pass at the process only if this test
holds, unless the flag `goodAnyPrev` is on. -/
def onHeld (s : Sid P A) (H : Header P A) : Bool := decide (c.prevFor F x s H.b = some H.prev)

/-- Rules D12 and R8: the counted header of dealer `i` in the held DEAL `b`. The model lets a member read it also before a
frame has brought its bytes, which allows more runs. -/
def countedHere (s : Sid P A) (b i : ℕ) : Option (Header P A) :=
  (gateDeal F x s b).bind fun sts => countedAt F s b sts i

/-- The header under which keys, items and helps are tested. It is `H`. When the flag `g` is on, it is instead the
member's own first header of dealer `i` in dealing `H.b`, if the member has one. -/
def testHd (g : Flag) (s : Sid P A) (i : ℕ) (H : Header P A) : Header P A :=
  if F g then (x.firstHd s H.b i).getD H else H

/-- The parameters under which a member deals. They are `c`, except that under the flag `dealNoMasks` every mask is 0 in
`masked`. -/
def asDealer : Ctx K A P :=
  if F .dealNoMasks then
    { c with masked := fun s i prev N roots y => c.masked s i prev N roots fun v => match v with
      | .mask _ => 0
      | v => y v }
  else c

/-- Rules D1 to D6, with the part of rule D9 by which the dealer says good on its own dealing. A member deals dealing 1 on
joining (rule J6). It deals dealing 2 once it has fallen back and holds DEAL 1 (rule K9). It deals dealing 3 when DEAL
2 yields fewer values than box M needs (rule X3). Under the flag `mulUnfallen`, dealings 2 and 3 need none of these
conditions. A member deals each dealing once. It gives one key of f + 1 entries for each position.

The act names the keys. It also names `N`, any set of f members other than `i` (rule D3). That covers each choice that
the marks and cyclic order of rule D3 give, so the model keeps no marks. The dealer records its dealing, its first
header, its good and its own points. It sends each other member `l` the header, `k_l` and the item (rule D6). -/
def actDeal (s : Sid P A) (b : ℕ) (keys : List (List A)) (N : List ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (c.prevFor F x s b).bind fun prev =>
    let H := (c.asDealer F).mkHeader s y.1 prev N keys y.2
    if (F .dealTwice || (x.dealtHd s b).isNone) && decide (keys.length = s.n) &&
        keys.all (fun g => decide (g.length = s.f + 1)) && (F .dealAnyN || nOk s y.1 N) &&
        (decide (b = 1) || decide (b = 2) && x.has (.fellBack s) || decide (b = 3 ∧ c.circ.rows s prev ≠ 0) ||
          F .mulUnfallen && decide (b = 2 ∨ b = 3)) then
      some { facts := [.dealt s keys H, .first s y.1 H, .good s y.1 H [] [],
          .pts s y.1 H ((c.layout s prev).map fun v => c.dealPt s y.1 prev N keys y.2 v y.1)] ++
        (s.members.filter fun l => decide (l ≠ y.1)).map fun l =>
          let l' := if F .dealWrongKey then (s.cyc y.1).headD l else l
          .made s l (.deal H (keyOf keys l') (if F .dealNoPad then
            (c.itemVals s y.1 prev N l').map fun v => c.dealPt s y.1 prev N keys y.2 v l'
            else c.mkItem s y.1 prev N keys y.2 l')) }
    else none

/-- The facts of a key and item that passed at position `j`: the good fact, and the points that `j` takes from the key and
item. -/
def goodFacts (s : Sid P A) (i : ℕ) (H : Header P A) (j : ℕ) (key item : List A) : List (Fact P A) :=
  [.good s i H key item, .pts s i H ((c.layout s H.prev).map (c.ptFrom s i H j key item))]

/-- Rule D7 on the key and item of the dealer's frame. Rule D9 tests them under the member's own header, the one in this
frame (rule D6). Rule D13 lets a member use points that passed under the counted header. So the act takes `H` either
as the header in the frame or as the counted header. It requires that the member has no good on `H` yet and that
`onHeld` holds. It then tests the key and item under `testHd` with the flag `ptsOwnHeader`. -/
def actGood (s : Sid P A) (i : ℕ) (H : Header P A) : Option (Res P A) :=
  (c.live x s).bind fun y => (x.frame s i (1, none, H.b, 0)).bind fun pay => match pay with
    | .deal H' key item =>
      if decide (H = H' ∨ countedHere F x s H.b i = some H) && (x.goodOn s i H).isNone &&
          (F .goodAnyPrev || c.onHeld F x s H) && c.passLoose F s i (testHd F x .ptsOwnHeader s i H) y.1 key item then
        some { facts := c.goodFacts s i H y.1 key item } else none
    | _ => none

/-- The statements of member l on dealing b that the process holds, from any frame, newest first (rule D8). Some come in
frames that l sent itself. Others are items of an answer (rule D10), and the model tests those items one by one with
`stmtOk`, as bytes A12 requires. The model keeps every such statement. Rule D8 keeps two statements per signer and
dealing, plus each counted good. A corrupt signer can reach these statements in the model by what it sends, and an
honest signer's goods only grow. -/
def stmtsOf (s : Sid P A) (b l : ℕ) : List (Stmt P A) :=
  x.mem.flatMap fun y => match y with
    | .got s' h (.stmt st) => if s' = s ∧ h = l ∧ st.b = b then [st] else []
    | .got s' _ (.answer b' sts _) =>
      if s' = s ∧ b' = b then (sts.filter fun z => decide (z.1 = l) && stmtOk F au s b l z.2).map (·.2) else []
    | _ => []

/-- The earliest statement of member l that says good on the header `H` of dealer i, if there is one (rule D8). -/
def firstGood (s : Sid P A) (l i : ℕ) (H : Header P A) : Option (Stmt P A) :=
  (stmtsOf F au x s H.b l).reverse.find? fun st => st.goodOn i H

/-- Whether the member at position j counts a good of member l on the header `H` of dealer i (rule D8). A good counts from
a statement of any count, in any frame, except an answer's item that bytes A12 drops. It counts only at its dealer's
position and on the header that it names, and once counted it stays. The member counts its own good as soon as it says
good by rule D9, even before it signs, which allows more runs. -/
def countsGood (s : Sid P A) (j l i : ℕ) (H : Header P A) : Bool :=
  (decide (l = j) && x.saysGood s i H) || (firstGood F au x s l i H).isSome

/-- The number of members whose good the member at position j counts on the header `H` of dealer i. -/
def goodCount (s : Sid P A) (j i : ℕ) (H : Header P A) : ℕ :=
  (s.members.filter fun l => countsGood F au x s j l i H).length

/-- Whether the member at position j says done on the header `H` of dealer i (rule D11). It says done once it says good on
`H` and, for each member other than i and j, it meets one of two conditions:
- it counts a good of that member on `H`, or
- it has made a forward of that member's leaf for dealer i in dealing `H.b`.

A forward that waits under rule R4 counts, since the model asks only that the forward was made. -/
def saysDone (s : Sid P A) (j i : ℕ) (H : Header P A) : Bool :=
  x.saysGood s i H && s.members.all fun l =>
    decide (l = i ∨ l = j) || countsGood F au x s j l i H || x.madeTo s j l (3, none, H.b, i)

/-- What the member at position j says in a statement on dealing b (rule D8). For each dealer position, the list holds the
first header that the member holds from that dealer, with two bits: whether it says good on that header, and whether
it says done on it. The entry is `none` where the member holds no header from that dealer. The flags `goodUntested`
and `doneUntested` set the respective bit to true. -/
def aboutNow (s : Sid P A) (b j : ℕ) : List (Option (Say P A)) :=
  s.positions.map fun i => (x.firstHd s b i).map fun H =>
    ⟨H, F .goodUntested || x.saysGood s i H, F .doneUntested || saysDone F au x s j i H⟩

/-- The live member signs a statement on dealing b and sends it to all members (rule D8). The statement holds the session,
b, the member's position and life, and a count one above its last statement on b. It also holds what the member now
says (`aboutNow`), with the dealers in `left` left out and the dealers in `undone` not yet marked done (`lagged`). A
deal frame that waits under rule R14 may be left out of the first statement, and statements of others may wait as well
(rules R14, R17), so a done can come later. The act therefore takes any such lists.

The member signs only under these conditions:
- it has made its own dealing b;
- its log has no decision on DEAL b;
- the count is at most 4 times `s.n`;
- what it says differs from its last statement on b.

The specification signs anew when the dealing has grown. The model signs anew whenever what the member says has
changed, which allows more runs.
The specification signs and sends statements only until the log has DEAL b, and the model too signs nothing after
that. -/
def actState (s : Sid P A) (b : ℕ) (left undone : List ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y =>
    let st : Stmt P A := ⟨s, b, y.1, (s.life y.1).getD 0, ((x.lastSaid s b).map (·.count)).getD 0 + 1,
      lagged left undone (aboutNow F au x s b y.1)⟩
    if (x.dealtHd s b).isSome && ((x.lg s).decision s (.deal b)).isNone && decide (st.count ≤ 4 * s.n) &&
        (x.lastSaid s b).all fun old => decide (old.about ≠ st.about) then
      some { facts := .said st :: toAll s y.1 fun _ => .stmt st, sigs := [.stmt st] }
    else none

/-- The live member h asks dealer i about the members whose good it lacks (rule D10). The ask names the members other than
i whose good h does not count, and it refers to the first header that h holds from i. The member asks only under these
conditions:
- it counts its own good on that header;
- it counts at least T goods on that header, but fewer than `s.m`;
- it has not asked i before.

The adversary picks the time of each act, so the wait of the specification is no guard. The ask may name no member
when h lacks only the good of i, which allows more runs. The dealer asks itself in the same way, since as a member it
also answers its own ask. -/
def actAsk (s : Sid P A) (b i : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (x.firstHd s b i).bind fun H =>
    if countsGood F au x s y.1 y.1 i H && decide (s.t ≤ goodCount F au x s y.1 i H) &&
        decide (goodCount F au x s y.1 i H < s.m) && !x.madeTo s y.1 i (17, none, b, 0) then
      some { facts := [toPosition s y.1 i
        (.ask H (s.members.filter fun l => decide (l ≠ i) && !countsGood F au x s y.1 l i H))] }
    else none

/-- The live dealer i answers the ask of member h on dealing b (rule D10). It answers only under these conditions:
- the ask names the header of i's own dealing;
- the ask does not name i;
- the ask names at most `s.m - s.t` positions, all of them members (`memberSet`);
- i counts at least T goods on its own header;
- i has not answered h before.

For each named l, the answer holds l's first good on the header if i counts one, and otherwise leaf h of l (`leafAt`).
The specification also sets a condition on the asker's good. That condition only takes acts away, so the model leaves
it out. Rule R3 draws the named positions from the members other than i. The answer does not wait for an ask of i's
own. The flag `leavesAllPlaces` sends all leaves of the lacking members instead (`rootOf`). -/
def actAnswer (s : Sid P A) (b h : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (x.dealtHd s b).bind fun H => (x.frame s h (17, none, b, 0)).bind fun pay =>
    match pay with
    | .ask H' ls =>
      let lack := ls.filter fun l => (firstGood F au x s l y.1 H).isNone
      if decide (H' = H ∧ y.1 ∉ ls ∧ ls.length ≤ s.m - s.t ∧ s.t ≤ goodCount F au x s y.1 y.1 H) && memberSet s ls &&
          !x.madeTo s y.1 h (18, none, b, 0) then
        some { facts := [toPosition s y.1 h
          (.answer b (ls.filterMap fun l => (firstGood F au x s l y.1 H).map fun st => (l, st))
            (if F .leavesAllPlaces then lack.flatMap (rootOf H) else lack.filterMap fun l => leafAt s H l h))] }
      else none
    | _ => none

/-- The live member h forwards to member l, with the header, leaf h of l from dealer i's answer to its ask (rule D11). The
leaf must be valid under the first header that h holds from i (`leafOk`). Member h forwards only if it has asked i and
has not yet forwarded to l for this dealer and dealing. The dealer forwards leaf i of each named l in the same way,
from its answer to its own ask (rule D10). The flag `forwardToAll` sends the forward to all members. -/
def actForward (s : Sid P A) (b i l : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (x.firstHd s b i).bind fun H => (x.frame s i (18, none, b, 0)).bind fun pay =>
    match pay with
    | .answer _ _ lvs => (lvs.find? fun lf => c.leafOk F s i H l y.1 lf).bind fun lf =>
      if x.madeTo s y.1 i (17, none, b, 0) && !x.madeTo s y.1 l (3, none, b, i) then
        some { facts := if F .forwardToAll then toAll s y.1 fun _ => .forward i H lf
          else [toPosition s y.1 l (.forward i H lf)] }
      else none
    | _ => none

/-- The test of rule D14 at the process, on leaves or stubs of position l under the counted header `H` of dealer i. The
test passes when the value at 0 and l's rooted total agree at l (`agreeOn`). The test uses the lengths and call 0 of
the DEALs that the process holds (`onHeld`). In the specification, a header that was not made on these DEALs has
another hash (rule D6), so the process finds no counted header and tests nothing. In the model the test fails instead,
which adds runs. -/
def testHere (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (lvs : List (Leaf P A)) : Bool :=
  c.onHeld F x s H && c.agreeOn s i H l lvs

/-- A live member other than dealer i that lacks points under the counted header of i rebuilds them from forwarded leaves
(rule D14). Rule D14 asks for f + 1 valid leaves of the member at distinct positions, each forwarded by the position
at its place. The act takes the positions `hs`, reads the forwarded leaves whose place matches their sender, and
requires that they pass `leavesOk`. The act runs only under these conditions:
- the member holds the DEALs before dealing b (rule R8);
- the member has not yet sent a complaint on i in dealing b.

If the test `testHere` passes, the member records the key k_l(0) and the points rebuilt from the leaves and the item.
If the test fails, it convicts i in this dealing and sends all members other than i a complaint. The complaint holds
these stubs and the total with its path. A stub carries its slice in the model, since a hash determines its fields.
The flags `rebuildUntested`, `complainOnPass` and `rebuildOwnHeader` switch off, respectively, the test, the silence
on a pass, and the use of the counted header. -/
def actRebuild (s : Sid P A) (b i : ℕ) (hs : List ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (countedHere F x s b i).bind fun H => (s.party i).bind fun q =>
    let lvs := hs.filterMap fun h => (x.frame s h (3, none, b, i)).bind fun pay => match pay with
      | .forward _ _ lf => if lf.h = h then some lf else none
      | _ => none
    let complaints := (s.members.filter fun h => decide (h ≠ i)).map fun h => toPosition s y.1 h (.complaint i b lvs)
    if decide (y.1 ≠ i) && (x.ptsOn s i H).isNone && (c.prevFor F x s b).isSome && c.leavesOk F s i H y.1 lvs &&
        !(s.members.any fun h => x.madeTo s y.1 h (5, none, b, i)) then
      if F .rebuildUntested || c.testHere F x s i (testHd F x .rebuildOwnHeader s i H) y.1 lvs then
        some { facts := [.keyed s i H ((c.keyFrom s lvs).headD 0), .pts s i H ((c.layout s H.prev).map
            (c.ptFrom s i H y.1 (c.keyFrom s lvs) (c.itemFrom s i H y.1 lvs)))] ++
          (if F .complainOnPass then complaints else []) }
      else some { facts := .failed s b i q :: complaints }
    else none

/-- The stubs in the complaint of member l on dealer i in dealing b, if the process holds one that counts (rule D14). Only
complaints that no other rule drops are considered. Such a complaint counts exactly when it comes from position l, l
is not i, and the DEAL b at the gate (`gateDeal`) lacks a good of l on the counted header `H`. -/
def complaintOf (s : Sid P A) (b i : ℕ) (H : Header P A) (l : ℕ) : Option (List (Leaf P A)) :=
  (gateDeal F x s b).bind fun sts => (x.frame s l (5, none, b, i)).bind fun pay => match pay with
    | .complaint _ _ lvs =>
      if decide (l ≠ i) && !sts.any (fun z => decide (z.1 = l) && z.2.goodOn i H) then some lvs else none
    | _ => none

/-- A live member convicts dealer i in dealing b on a counted complaint of member l (rule D14). It convicts only under
these conditions:
- it holds the DEALs before dealing b;
- it has not yet convicted i in this dealing;
- the complaint holds valid stubs of l at distinct positions together with a rooted total (`stubsOk`; rule D14 asks
for exactly f + 1);
- the stubs' value at 0 and that total do not agree at l (`testHere` fails).

The member tests complaints on i until it has convicted i in this dealing. The flag `complaintAnyStubs` skips the
check of the stubs. The flag `complaintAnyPosition` checks them at the position of the first stub instead of at l. -/
def actConfirm (s : Sid P A) (b i l : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun _ => (countedHere F x s b i).bind fun H => (s.party i).bind fun q =>
    (complaintOf F x s b i H l).bind fun lvs =>
      if (c.prevFor F x s b).isSome && !x.has (.failed s b i q) && (F .complaintAnyStubs ||
          c.stubsOk F s i H (if F .complaintAnyPosition then (lvs.head?.map (·.l)).getD l else l) lvs) &&
          !c.testHere F x s i H l lvs then
        some { facts := [.failed s b i q] }
      else none

/-- The key and item that a member uses to help on the counted header `H` of dealer i (rule D15). The specification asks
that the member said good on the counted header. The model takes a key and item that passed under `H` (`goodOn`), also
after DEAL, which allows more runs. The flag `helpUnpassed` reads the key and item of the dealer's DEAL frame instead. -/
def helpWith (s : Sid P A) (b i : ℕ) (H : Header P A) : Option (List A × List A) :=
  if F .helpUnpassed then (x.frame s i (1, none, b, 0)).bind fun pay => match pay with
    | .deal _ key item => some (key, item)
    | _ => none
  else x.goodOn s i H

/-- A live member h other than dealer i sends each member r other than i its key k_h(0) and leaf r of h (rule D15). It
does so only under these conditions:
- it has convicted i in dealing b;
- it holds a key and item from `helpWith`;
- it has not yet sent a help on i in this dealing.

The flag `helpUntested` drops the need for a conviction. -/
def actHelp (s : Sid P A) (b i : ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (countedHere F x s b i).bind fun H => (s.party i).bind fun q =>
    (helpWith F x s b i H).bind fun g =>
      if (F .helpUntested || x.has (.failed s b i q)) && decide (y.1 ≠ i) &&
          !(s.members.any fun r => x.madeTo s y.1 r (6, none, b, i)) then
        some { facts := (s.members.filter fun r => decide (r ≠ i)).map fun r =>
          toPosition s y.1 r (.help i b (g.1.headD 0) (c.mkLeaf s i H.prev H.N y.1 g.1 g.2 r)) }
      else none

/-- The slice at r of the points of position h, taken from h's help on dealer i, if the help passes (rule D16). The help
passes when the leaf is valid and k_h(0) agrees with its total at h. The slice of h's points is the leaf's slice plus
the stream's slice at r. Position i has no root, so no leaf of i is valid. The flag `helpAnyItem` skips the test. The
flag `helpOwnHeader` changes the header that the test uses. -/
def helpFrom (s : Sid P A) (b i : ℕ) (H : Header P A) (r h : ℕ) : Option (List A) :=
  (x.frame s h (6, none, b, i)).bind fun pay => match pay with
    | .help _ _ k lf =>
      if F .helpAnyItem || c.leafOk F s i (testHd F x .helpOwnHeader s i H) h r lf &&
          c.agree s i (testHd F x .helpOwnHeader s i H) h k then
        some (List.zipWith (· + ·) lf.frag (c.slice s H.prev (fun v => c.stream s H.b i h [k] (.point v)) r))
      else none
    | _ => none

/-- A live member r sends a relay on dealer i in dealing b to member l (rule D16). The relay holds the values at l
interpolated (`atPosition`) from the helps of the positions `hs`. Helps wait (rule R14) until r has convicted i in
this dealing and holds helps of f + 1 positions, its own counted (rule R4). Member r then tests the helps until those
of f + 1 positions pass. The act names the positions for each l, which allows more runs.

The act runs only under these conditions:
- r has convicted i;
- the counted header rests on the DEALs that r holds;
- the complaint of l on i counts;
- the positions `hs` are f + 1 distinct members, each of whose helps passes;
- r has not yet sent a relay to l.

The flags `relayUnconvicted`, `helpRepeat`, `helpFew` and `relayAtZero` switch off, respectively, the need for a
conviction, the distinctness of the positions, the count f + 1 (allowing f), and the evaluation at l (using 0). -/
def actRelay (s : Sid P A) (b i l : ℕ) (hs : List ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (countedHere F x s b i).bind fun H => (s.party i).bind fun q =>
    if (F .relayUnconvicted || x.has (.failed s b i q)) && c.onHeld F x s H && (complaintOf F x s b i H l).isSome &&
        (F .helpRepeat || memberSet s hs) && decide (hs.length = if F .helpFew then s.f else s.f + 1) &&
        hs.all (fun h => (c.helpFrom F x s b i H y.1 h).isSome) && !x.madeTo s y.1 l (23, none, b, i) then
      some { facts := [toPosition s y.1 l (.relay i b (c.atPosition s.f (c.cols s H.prev).length hs
        (fun h => (c.helpFrom F x s b i H y.1 h).getD []) (if F .relayAtZero then 0 else l)))] }
    else none

/-- The vector that position `r` relays in session `s` for dealing `b` and member `i`. The function reads the frame of `r`
under the key `(23, none, b, i)`. It returns `none` when `r` holds no such frame or when the frame carries a payload
other than a relay. -/
def relayFrom (s : Sid P A) (b i r : ℕ) : Option (List A) :=
  (x.frame s r (23, none, b, i)).bind fun pay => match pay with
    | .relay _ _ xs => some xs
    | _ => none

/-- The act in which a member decodes its points from relays, under rule D16. The member decodes the relayed vectors under
its own counted header (rules R4 and R9), and the coefficients become its points. The act needs the following:
- the acting member is live and differs from `i`;
- a counted header `H` exists for dealing `b` and member `i`;
- the member holds no points for `i` under `H` yet;
- `H` lies on a held DEAL;
- `hs` is a set of distinct members of size 2f + 1;
- every member in `hs` has a relay;
- the relayed vectors have one length and lie on polynomials of degree f or less, as rule R9 reads.

The act then records the points decoded from the vectors of the first f + 1 members of `hs`. The flag `relayFew`
lowers the required size of `hs` to f + 1. Rule A12 refuses a relay that answers no complaint of the member's own. The
model leaves that refusal out, which allows more runs. -/
def actHelped (s : Sid P A) (b i : ℕ) (hs : List ℕ) : Option (Res P A) :=
  (c.live x s).bind fun y => (countedHere F x s b i).bind fun H =>
    let vec := fun r => (relayFrom x s b i r).getD []
    if decide (y.1 ≠ i) && (x.ptsOn s i H).isNone && c.onHeld F x s H && memberSet s hs &&
        decide (hs.length = if F .relayFew then s.f + 1 else 2 * s.f + 1) &&
        hs.all (fun r => (relayFrom x s b i r).isSome) && c.onDeg s.f (c.cols s H.prev).length hs vec then
      some { facts := [.pts s i H ((c.layout s H.prev).map (c.fromSlices s H.prev (hs.take (s.f + 1)) vec))] }
    else none

/-- One act of box D, the dealing. The function passes each act to its handler, and each act names its session `s` and the
number of its dealing. The acts that state, ask and answer also read `au`, which says whether a party's signature
passes. -/
def actDealing : DealAct P A → Option (Res P A)
  | .deal s b keys N => c.actDeal F x s b keys N
  | .good s i H => c.actGood F x s i H
  | .state s b left undone => c.actState F au x s b left undone
  | .ask s b i => c.actAsk F au x s b i
  | .answer s b h => c.actAnswer F au x s b h
  | .forward s b i l => c.actForward F x s b i l
  | .rebuild s b i hs => c.actRebuild F x s b i hs
  | .confirm s b i l => c.actConfirm F x s b i l
  | .help s b i => c.actHelp F x s b i
  | .relay s b i l hs => c.actRelay F x s b i l hs
  | .helped s b i hs => c.actHelped F x s b i hs

end Ctx

end Gyre.Async
