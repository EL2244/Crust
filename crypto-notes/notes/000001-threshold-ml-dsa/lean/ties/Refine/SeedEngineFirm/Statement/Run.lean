import Refine.SeedEngineFirm.Statement.Message
/-! # A party in a firm batch or run

Section 3 of specs/exact-robust.md and the opening of section 5: starts, growth, take, finish, and the claims on the calls. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Function (update)
open seed_engine.firm.crew (Crew)
open seed_engine.run.firm (Phase)

/-- The name of a firm batch. -/
def firmName (q : name.Request) (held : Bytes) : Bytes := digest "seed-engine/firm-name" (bytes q.kid.val ++ bytes q.setup.val ++
  (le 4 q.preparers.val ++ digest "seed-engine/firm-held" held ++ digest "seed-engine/firm-salts" (q.salts.val.map (bytes ·.val)).flatten ++
    bytes q.body.val))
/-- The number of the tally of Join. -/
def joinNo : ℕ := 2 ^ 16 - 1
/-- A reply moves the masks of a place, and a run keeps their points. Each reply is stored. -/
def shows (P : Plan) (p : ℕ) (e : Vec) (m : Mem) : Mem :=
  let s := step P p
  let m := ((s.mask.bind fun a => s.out.map fun o => (a, o) :: s.also.val).getD []).foldl (init := m) fun m a => { m with
    points := update (if P.run then m.points else update m.points a.1.val .none) a.2.val ((m.points a.1.val).add e)
    values := update m.values a.1.val .none }
  { m with publics := put s.public e m.publics }
/-- The pieces of n bytes of all members of U, from the own one and the list of the others. -/
def withOwn (U j n : ℕ) (own list : Bytes) : List Bytes :=
  (listed U).map fun l => if l = j then own else piece list (n * (besides U j).idxOf l) n

namespace Member
variable (aes : Cipher) (k : keys.Keys)
/-! ## Starts -/
def fresh (y : Online) (crew : Option Crew) (phase : Phase) (coins : Bytes) : Member :=
  ⟨y, crew, phase, [y.rid], [[]], [], (coins.take 32, coins.drop 32), none, [], [], none⟩
/-- The start of a batch, with the commit of Join. -/
def start (c : Crew) (s : name.Salt) (q : name.Request) (held : Bytes) (P : Plan) (coins : Bytes) : Except Abort (Member × Bytes) :=
  if Admits q k s ∧ P.parties.preparers = q.preparers ∧ c.preparers = q.preparers ∧ c.setup = k.«name» ∧ c.me = k.me ∧ c.kid = q.kid ∧
      P.run = false ∧ P.terms = k.terms ∧ GuardedAs P k ∧ q.outsiders.val = 0 then
    let id := firmName q held; let none' (_ : ℕ) : Vec := .none
    let x := fresh ⟨⟨P, k.me.val, bytes k.«name».val, id, id, .Joined, 0, ⟨none', none', none', none', []⟩, none, [], none, [], [],
      (List.range (rounds P + 1)).map (waitsAt P), printOf k, List.replicate 32 0⟩, [], []⟩ (some c) .Joining coins
    let a := x.commit (tallyName id 0 joinNo) joinNo [.K] [(x.words aes k 0)[0]!.scale (weightsAt P.terms (preparers P) x.me 0)]
    .ok (a.2, a.1)
  else .error .Order
/-- The start of a run. -/
def «open» (id : Bytes) (names : List Bytes) (P : Plan) (coins : Bytes) : Except Abort Member :=
  (Online.start aes k id names P).map (fresh · none .Working coins)
variable (x : Member)
/-- A run takes a plan after a reply. Outside Working a refusal changes nothing. -/
def grow (P : Plan) : Move Unit :=
  if x.now = .Working then ends ((x.toOnline.grow aes k P).1, { x with toOnline := (x.toOnline.grow aes k P).2 }) else (.error .Order, x)

/-! ## take -/
def takeRoot (b : Bytes) : Move Unit := match x.tally with
  | some p => if b.length = 64 ∧ p.root = none then (.ok (), { x with tally := some { p with root := some b } }) else (.error .Malformed, x)
  | none => (.error .Malformed, x)
/-- Step 3 of the tally: the list with the own entry gives the root, and each ring sums to zero. -/
def Passes (rings : List Ring) (list : Bytes) : Prop := ∃ p ∈ x.tally, let U := preparers x.plan
  let all := withOwn U x.me p.entry.length p.entry list
  p.revealed ∧ list.length = p.entry.length * ((listed U).length - 1) ∧
    p.root = some (rootOf p.label p.view (List.zipWith (commitOf p.label p.view) (listed U) all)) ∧
    ∃ v ∈ all.mapM (entryOf rings), Cancel rings v
/-- The root of Join, or its list. At the pass sources and masks are drawn, and the note of the lock is handed in. -/
def joining (reply : Bytes) : Halts (Move Unit) :=
  if x.sent[0]! = [] then pure (x.takeRoot reply)
  else if x.Passes [.K] reply then do
    let P := x.plan
    let m := Batch.drawn aes P k .Mask x.rid (Batch.drawn aes P k .Source x.rid x.mem)
    need (P.link.isSome → StartNeeds P x.me m)
    let m := if P.link.isSome then linkStart P x.me m else m
    let note := bitsOf 512 (number (lockOf x.rid x.me (x.secret (2 ^ 16))))
    pure (.ok (), { x with mem := { m with handed := update m.handed (locks P)[(listed (preparers P)).idxOf x.me]! note }
                           link := if P.link.isSome then some (.start P) else x.link, tally := none, phase := .Working, stage := .Ready })
  else pure (.error .Test, { x with tally := none, phase := .Apart })
/-- The memory after the places up to the first malformed one. -/
def afterPlaces (reply : Bytes) : Mem :=
  ((List.range (places x.plan (x.done + 1)).length).takeWhile fun i => (x.openedAt reply i).isSome).foldl (init := x.mem) fun m i =>
    shows x.plan (places x.plan (x.done + 1))[i]! ((x.openedAt reply i).getD default).1 m
/-- The list of check c. A pass locks a batch, and a failure closes batch or run. -/
def tallied (c : ℕ) (list : Bytes) : Move Unit :=
  let good := x.Passes (ringsOf x.plan c) list
  (if good then .ok () else .error .Test, { x with
    tally := none, passed := (x.passed ++ List.replicate (c + 1 - x.passed.length) false).set c (decide good)
    phase := if ¬ good then .Closed else if x.plan.run then x.phase else .Locked })
def takeTail (r : ℕ) (b : Bytes) : Move Unit :=
  let a := if (commitIn x.plan r).isSome then x.takeRoot b else (.ok (), x)
  if a.1 ≠ .ok () then a else (revealIn x.plan r).elim a (a.2.tallied · b)
/-- The levels of round r, up to the first whose coin is a node. -/
def fold (r : ℕ) : Halts (Bool × List Work) := x.works.foldlM (init := (true, [])) fun a u =>
  let t := testAt x.plan u.check u.ring
  if a.1 then do
    need (t.weighed.val < r)
    if r - t.weighed.val ≤ t.levels.val.length then do
      need (u.level = r - t.weighed.val - 1 ∧ Slots.GroupsThere x.plan t x.mem u.level ∧ Slots.KeptThere x.plan t x.mem u.level)
      let b ← draws (u.claims.fold x.plan t x.mem u.level (coinsOf x.views[r]! u.check t.ring))
      pure (b.isSome, a.2 ++ [b.elim u fun σ => { u with level := u.level + 1, claims := σ }])
    else pure (true, a.2 ++ [u])
  else pure (false, a.2 ++ [u])
/-- The reply to a round: places, public bytes and the tail, which stays outside the chain. -/
def taken (reply : Bytes) : Halts (Move Unit) :=
  let P := x.plan; let r := x.done + 1
  if x.stage ≠ .Sent then pure (.error .Order, x) else if reply.length ≠ repliedFirm P r x.me then pure (.error .Malformed, x)
  else if ∃ i < (places P r).length, x.openedAt reply i = none then pure (.error .Malformed, { x with mem := x.afterPlaces reply })
  else do
    let more := piece reply (repliedTo P r x.me) (appended P r)
    let g := digest "seed-engine/chain" (le 2 r ++ x.g ++ rebuilt P r x.me reply x.lists ++ more)
    let y : Member := { x with mem := x.afterPlaces reply, g, done := r, stage := .Ready, views := x.views ++ [g]
                               more := if 0 < appended P r then more else x.more }
    let link ← y.toParty.weigh
    let a := takeTail { y with link } r (reply.drop (repliedTo P r x.me + appended P r))
    if a.1 ≠ .ok () then pure a else do
      let b ← a.2.fold r
      pure (if b.1 then .ok () else .error .Test, { a.2 with works := b.2 })
/-- A failed tally keeps all points. A refusal on other keys or in another phase changes nothing. -/
def take (reply : Bytes) : Halts (Move Unit) :=
  if x.On k ∧ (x.now = .Joining ∨ x.now = .Working) then
    (fun a => if a.2.phase = x.phase then ends a else a) <$> if x.now = .Joining then x.joining aes k reply else x.taken reply
  else pure (.error .Order, x)

/-! ## The other calls -/
def settle : Move Unit := ends (if x.stage = .Ready then (.ok (), { x with toParty := x.form }) else (.error .Order, x))
/-- The reply to the note of preparer j. -/
def noteOf (j : ℕ) : Vec := Check.shownAt x.plan x.mem (locks x.plan)[(listed (preparers x.plan)).idxOf j]!
/-- The preimages of all others. A pass erases the wires of link and check and the keys of sets, and a refusal changes nothing. -/
def finish (reply : Bytes) : Halts (Move Bytes) :=
  let others := besides (preparers x.plan) x.me
  let erase (v : ℕ → Vec) (w : ℕ) : Vec := if x.plan.own_wires.val ≤ w then .none else v w
  if x.now ≠ .Locked ∨ x.stage ≠ .Verdict then pure (.error .Order, x)
  else if reply.length ≠ 32 * others.length then pure (.error .Malformed, x) else do
    need (x.plan.run = false ∧ ∀ j ∈ others, (x.noteOf j).There)
    if ∀ j ∈ others, encode (deg x.plan) .Bit (x.noteOf j) = lockOf x.rid j (piece reply (32 * others.idxOf j) 32) then
      pure (.ok x.g, { x with phase := .Ready, stage := .Passed, link := none, crew := none
                              mem.points := erase x.mem.points, mem.values := erase x.mem.values })
    else pure (.error .Test, x)
/-- The opening of a batch, after the pass of Join and before the lock. -/
def openBatch : Move Unit :=
  if x.plan.run = false ∧ (x.now = .Working ∨ x.now = .Closed) then
    (.ok (), { x with phase := .Dead, tally := none, works := [], key := noKey, mem.values := fun _ => .none, asked := some 0 })
  else (.error .Order, x)
/-- The party after a call that changes the state of the engine alone. -/
abbrev on (y : Party) : Member := { x with toParty := y }
end Member

/-! ## Claims -/
/-- **Starts.** start_firm returns on all requests, and open_firm on all names. The crew is any of the right shape: that its keys are those
of the seeds, and that coins are secret and serve each name once, are duties of the caller. -/
def StartsFirm : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ k P (coins : Array U8 64#usize), Either k → FirmOk P →
  (∀ c s q (held : Slice U8), Manned P.terms c → q.body.val.length < 2 ^ 32 → run.firm.Run.start_firm k c s (q, held) P coins ⦃ o =>
    Matches (fun a b => Acts a.1 b.1 ∧ Same a.2 b.2) o (Member.start aes k c s q (bytes held.val) P (bytes coins.val)) ⦄) ∧
  ∀ id (names : Slice (Array U8 64#usize)), run.firm.Run.open_firm k id names P coins ⦃ o =>
    Matches Acts o (Member.open aes k (bytes id.val) (names.val.map (bytes ·.val)) P (bytes coins.val)) ⦄

/-- grow returns if both plans keep the rules. -/
def GrowsFirm : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ k P r x, Either k → FirmOk P → FirmOk x.plan → Acts r x →
  run.after.Run.grow r k P ⦃ o r' => Matches Done o (x.grow aes k P).1 ∧ Acts r' (x.grow aes k P).2 ⦄

/-- **take reads all bytes** as the machine does, wherever it does not halt. -/
def TakesFirm : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ k r x (reply : Slice U8) a, Either k → FirmOk x.plan → Acts r x →
  x.take aes k (bytes reply.val) = .ok a → run.Run.take r k reply ⦃ o r' => Matches Done o a.1 ∧ Acts r' a.2 ⦄

/-- **send gives the message** of the machine. -/
def SendsFirm : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ k r x a, Either k → FirmOk x.plan → Acts r x →
  x.send aes k = .ok a → run.Run.send r k ⦃ o r' => Matches Same o a.1 ∧ Acts r' a.2 ⦄

/-- settle, stop, close and finish. -/
def EndsFirm : Prop := Words64 → ∀ r x, FirmOk x.plan → Acts r x →
  run.Run.settle r ⦃ o r' => Matches Done o x.settle.1 ∧ Acts r' x.settle.2 ⦄ ∧ run.Run.stop r ⦃ r' => Acts r' x.stop ⦄ ∧
  run.firm.Run.close r ⦃ r' => Acts r' x.close ⦄ ∧ ∀ (reply : Slice U8) a, x.finish (bytes reply.val) = .ok a →
    run.Run.finish r reply ⦃ o r' => Matches (fun d b => bytes d.val = b) o a.1 ∧ Acts r' a.2 ⦄

/-- The calls that give values return if the caller keeps its duties, as in a batch of the engine. -/
def TakesGiftsFirm : Prop := Words64 → ∀ r x, FirmOk x.plan → Acts r x → ∀ (i : Usize) c, let m := deg x.plan
  (∀ l : alloc.vec.Vec U64,
    (x.MayGive i.val .Bit c → l.val.length = m * ((c + 63) / 64) →
      run.Run.give_bits r i l ⦃ r' => Acts r' (x.on (x.toParty.give i.val (.k (lanesOf m m c l.val)))) ⦄) ∧
    (l.val.length = (c + 63) / 64 →
      (x.MayShow i.val c → run.Run.give_public r i l ⦃ r' => Acts r' (x.on (x.toParty.show i.val (.k (lanesOf m 1 c l.val)))) ⦄) ∧
      (x.MayEnter i.val .Bit c → run.Run.enter_bits r i l ⦃ r' => Acts r' (x.on (x.enter i.val (.k (lanesOf m 1 c l.val)))) ⦄)) ∧
    ∀ n, x.MayGive i.val (.Z n) c → l.val.length = m * c → let h := held x.plan n.val
      run.Run.give_wide r i l ⦃ r' => Acts r' (x.on (x.toParty.give i.val (.two h (pointsZ m h m c l.val)))) ⦄) ∧
  (∀ l : alloc.vec.Vec U32, l.val.length = c →
    (Red l.val →
      (x.MayGive i.val .Residue c → run.Run.give_residues r i l ⦃ r' => Acts r' (x.on (x.toParty.give i.val (.q (l.val.map res)))) ⦄) ∧
      (x.MayEnter i.val .Residue c → run.Run.enter_residues r i l ⦃ r' => Acts r' (x.on (x.enter i.val (.q (l.val.map res)))) ⦄) ∧
      (x.MayHand i.val .Residue c → run.Run.hand_residues r i l ⦃ r' => Acts r' (x.on (x.hand i.val (.q (l.val.map res)))) ⦄)) ∧
    (x.MayGive i.val .Short c → RedS l.val →
      run.Run.give_residues r i l ⦃ r' => Acts r' (x.on (x.toParty.give i.val (.ten (l.val.map resS)))) ⦄) ∧
    (x.MayPick i.val c → run.Run.give_picks r i l ⦃ r' => Acts r' (x.on (x.toParty.show i.val (.lanes (nats l.val)))) ⦄)) ∧
  (∀ l : alloc.vec.Vec fp.P, l.val.length = c → RedPs l.val → x.MayGive i.val .P26 c →
    run.Run.give_p r i l ⦃ r' => Acts r' (x.on (x.toParty.give i.val (.p26 (elsP l.val)))) ⦄) ∧
  (∀ l : alloc.vec.Vec k.K, l.val.length = c → x.MayGive i.val .K c →
    run.Run.give_k r i l ⦃ r' => Acts r' (x.on (x.toParty.give i.val (.k (elsK l.val)))) ⦄) ∧
  ∀ l : alloc.vec.Vec fq.F, l.val.length = c → RedF l.val → x.MayGive i.val .F c →
    run.Run.give_f r i l ⦃ r' => Acts r' (x.on (x.toParty.give i.val (.f (elsF l.val)))) ⦄

/-- The calls that read the state. -/
def TellsFirm : Prop := Words64 → ∀ r x, FirmOk x.plan → Acts r x → TellsOn r x.toParty ∧
  (∀ k, run.Run.fits r k ⦃ b => (b = true ↔ x.On k) ⦄) ∧ run.firm.Run.phase r ⦃ p => p = x.now ⦄ ∧
  run.firm.Run.views r ⦃ l => l.val.map (bytes ·.val) = x.views ⦄ ∧ run.firm.Run.appended r ⦃ b => bytes b.val = x.more ⦄ ∧ ∀ i : Usize,
    run.firm.Run.has_passed r i ⦃ b => b = x.passed.getD i.val false ⦄ ∧ run.firm.Run.sent r i ⦃ b => bytes b.val = x.sent.getD i.val [] ⦄

end Refine.SeedEngineFirm
