import Refine.MoulinHelped.Join.Base
import Shared.Games.Base.Mean
open MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {β γ : Type}

def replyPre (k : Kit G) (l : Link G) (c : ℕ) (common private' : Bytes)
    (κ : MoulinHelped.Task G → Link G → Cut G → Broadcast G → Finset (Party G) → W G β) : W G β := do
  let t := l.task; let s ← get
  need' l.isOpen
  modify fun s => { s with links := s.links.set c { l with isOpen := false } }
  let some x := l.cut common private' | failure
  if let some y := x.listed l.party then need' (y.2 = (← l.entry l.last y.1))
  let bad ← l.spoiled x
  let sid ← if l.n = 0 then Hash "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid
  let m ← l.facts x s common
  let v := viewed (if l.n = 0 then sid else l.digest) common m
  let l := { l with sid := sid, n := l.n + 1, digest := ← Hash v.1 v.2 }
  let l ← if l.n = 1 then l.keyed k x s else pure l
  let a ← if l.n = 3 ∧ t.attempts ≠ 0 then MoulinHelped.down (.sec (.ask (.g (label "audit") (encode [sid, x.word])))) else pure 0
  let r := l.common x s a common
  let l := { l with ditherSalt := if l.n = 2 then x.word else l.ditherSalt, audited := if l.n = 3 then r.audited else l.audited
                    masked := if l.n = 19 ∧ l.attempts = 0 ∧ l.task.attempts ≠ 0 then decoded l.task r.list else l.masked }
  κ t l x (marked m r) bad
def replyPost (c : ℕ) (t : MoulinHelped.Task G) (l : Link G) (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) : W G Bytes := do
  let before ← MoulinHelped.down .look
  let said := l.deposits (← MoulinHelped.down (.step l r ⟨fun _ => none, l.received x, bad⟩))
  let now ← MoulinHelped.down .look
  let at' := if before.1.length < now.1.length then .inr before.1.length else l.runBelow
  if before.2.length < now.2.length then
    modify fun s => { s with stored := (now.2.take 1).map (fun y => (l.party, l.digest, y.2, l.keys)) ++ s.stored }
  let live := match at'.getRight?.bind (now.1[·]?) with | some (.testValue y) => (List.range 32).countP (y · ≠ none) | _ => l.live
  let picks := match at'.getRight?.bind (now.1[·]?) with
    | some (.testValue y) => (List.range 32).flatMap fun τ => (y τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat | _ => []
  let taken := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range live).countP fun n => (y 0 n).1 = 1
  let l := if before.1.length < now.1.length ∧ t.slots ≠ 0 then { l with task := t.afterCommit, n := 17 } else l
  Link.put { l with runBelow := at', live := live, taken := taken, picks := picks } c said
def replyOwe (c : ℕ) (t : MoulinHelped.Task G) (l : Link G) (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) : W G Bytes :=
  l.owing r >>= fun l => replyPost c t l x r bad
theorem owe_idle {l : Link G} (h : l.fast = false ∨ l.attempts = 0) (hn : ¬ l.Loaded) (c t x r bad) :
    replyOwe c t l x r bad = replyPost c t l x r bad := by rw [replyOwe, owing_idle h hn, pure_bind]
def stepIn (l : Link G) (κ : List (Party G × PairStreams × PairStreams) → List Pair → Vals → Low G γ) : Low G γ := do
  let other := ((l.task.partyList ++ l.task.receiverList).erase l.party).filter fun j => l.n = 1 ∧ (¬ false ∨ j ∈ G.corrupt ∨ j ∈ l.apart)
  let named ← other.mapM fun j => (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party
  let d ← if l.n = 2 ∧ ¬ false then l.seeds.zipIdx.mapM fun (x, c) => safely (.dither x (l.dither c) l.task.roundingRow) else pure []
  let v ← if l.n = 23 ∧ l.task matches .keygen _ ∧ ¬ false then safely .wideMask else pure 0
  κ named d v
theorem vault_step_eq (l : Link G) (r : Broadcast G) (p : Private G) :
    Vault.answer false (.step l r p) = l.runBelow.elim (fun e => stepIn l fun named d v =>
      bare (.reply e r { p with named := (named.lookup ·) } (d.getD · 0) v))
      (fun e => if l.fast then do bare (.fastNext e r ((← l.pads false) + l.extra)) else bare (.next e r p)) := rfl
theorem reply_pre_post (k : Kit G) (l : Link G) (c : ℕ) (common private' : Bytes) :
    l.reply k c common private' = replyPre k l c common private' (replyOwe c) := by
  unfold Link.reply replyPre replyOwe replyPost; simp only [marked_list]; rfl

def takePre (K : Kem) (common private' : Bytes)
    (κ : ℕ → Cut G → Broadcast G → Finset (Party G) → Here G → Run G γ) : Run G γ := do
  let H ← get; let l := H.l; let t := l.task
  let some x := l.cut common private' | lift (halt .malformed)
  if let some y := x.listed l.party then lift (need (y.2 = (← lift (H.entry l.last y.1))) .changed)
  let bad ← lift (H.spoiled x)
  let sid ← lift (if l.n = 0 then hashAt "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid)
  let dg ← lift (hashAt "view" [if l.n = 0 then sid else l.digest, common])
  let n := l.n
  let l := { l with sid := sid, n := n + 1, digest := dg }
  let H ← lift (if n = 0 then { H with l := l }.keyed K x else pure { H with l := l })
  let a ← lift (if n = 2 ∧ t.attempts ≠ 0 then gAt "audit" [sid, x.word] else pure 0)
  let r := l.common x { pk := fun _ => [] } a common
  let l := { l with ditherSalt := (if n = 1 then x.word else l.ditherSalt), audited := (if n = 2 then r.audited else l.audited) }
  let H := { H with l := l }
  κ n x r bad H
def takeMid (n : ℕ) (x : Cut G) (r : Broadcast G) (H : Here G) (κ : Here G → Run G γ) : Run G γ := do
  let l := H.l; let t := l.task
  let named ← lift (if n = 0 then ((t.partyList ++ t.receiverList).erase l.party).mapM fun j =>
      (fun x y => (j, x, y)) <$> H.arc j l.party j <*> H.arc j j l.party else pure [])
  let d ← lift (if n = 1 then H.seeds.zipIdx.mapM fun (y, c) =>
      (fun v => ditherOf t.roundingRow (nth v)) <$> each 8 fun j => gAt "dither" (y :: l.dither c ++ [le 2 j]) else pure [])
  let nm : Party G → Option (PairStreams × PairStreams) := if n = 0 then fun j => named.lookup j else H.named
  let hd : Bool → Party G → Vals := t.receives n H.handed (l.received x)
  let dt : ℕ → Pair := if n = 1 then fun c => d.getD c 0 else H.dith
  let wd ← lift (if n = 22 ∧ t matches .keygen _ then do
      let u ← query .fresh
      (fun v => wideOf v) <$> each 4 fun j => gAt "draw" [u.read 0 64, text "wide", le 2 j]
    else pure H.wide)
  let tk : ℕ := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range l.live).countP fun n => (y 0 n).1 = 1
  let H : Here G := { H with l := { l with taken := tk }, named := nm, handed := hd, dith := dt, wide := wd, past := r :: H.past }
  set H
  κ H
def takeEnd (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (H : Here G) : Run G (Broadcast G × (Party G → Vals)) := do
  let l := H.l; let t := l.task
  let lst := if H.spread then l.received x false else r.list
  lift (need (¬ (H.lists ∧ lst l.party ≠ l.last.entry l.party)) (.failed .inconsistent))
  match ((H.echo.erase l.party).filter (· ∈ bad)).min with
  | some j => if t.attempts = 0 then lift (halt .falseTag) else do
      let _ ← lift (query (.leave (some (le 1 (t.number j))))); lift (halt .blame)
  | none => pure (r, lst)
def takeRest (n : ℕ) (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (H : Here G) :
    Run G (Broadcast G × (Party G → Vals)) := takeMid n x r H (takeEnd x r bad)
def takeOld (K : Kem) (common private' : Bytes) : Run G (Broadcast G × (Party G → Vals)) := takePre K common private' takeRest
theorem take_pre_rest (K : Kem) (common private' : Bytes) :
    (takeOld K common private' : Run G _) = takePre K common private' takeRest := rfl
theorem take_rest_eq (n : ℕ) (x : Cut G) (r : Broadcast G) (bad : Finset (Party G)) (H : Here G) :
    takeRest n x r bad H = takeMid n x r H (takeEnd x r bad) := rfl
/-- The tests of a reply, without the test of the audit's draw. -/
def Here.takeHead0 (common private' : Bytes) : Run G (Landing G) := do
  let H ← get; let l := H.l; let t := l.task
  let some x := l.cut common private' | lift (halt .malformed)
  if let some y := x.listed l.party then lift (need (y.2 = (← lift (H.entry l.last y.1))) .changed)
  let bad ← lift (H.spoiled x)
  let sid ← lift (if l.n = 0 then hashAt "rid" (l.parts ++ (t.partyList ++ t.receiverList).map x.bytes) else pure l.sid)
  let dg ← lift (hashAt "view" [if l.n = 0 then sid else l.digest, common])
  let n := l.n
  let l := { l with sid := sid, n := n + 1, digest := dg }
  let a ← lift (if n = 2 ∧ t.attempts ≠ 0 then gAt "audit" [sid, x.word] else pure 0)
  let r := l.common x { pk := fun _ => [] } a common
  let l := { l with ditherSalt := (if n = 1 then x.word else l.ditherSalt), audited := (if n = 2 then r.audited else l.audited) }
  let lst := if H.spread then l.received x false else r.list
  lift (need (¬ (H.lists ∧ lst l.party ≠ l.last.entry l.party)) (.failed .inconsistent))
  match ((H.echo.erase l.party).filter (· ∈ bad)).min with
  | some j => if t.attempts = 0 then lift (halt .falseTag) else do
      let _ ← lift (query (.leave (some (le 1 (t.number j))))); lift (halt .blame)
  | none => do
    set { H with l := l }
    pure ⟨n, x, r, lst⟩
def Here.take0 (K : Kem) (common private' : Bytes) : Run G (Broadcast G × (Party G → Vals)) :=
  Here.takeHead0 common private' >>= Here.takeTail K
end Refine.Helped
