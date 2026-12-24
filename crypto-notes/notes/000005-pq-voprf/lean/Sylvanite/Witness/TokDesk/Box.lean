import Sylvanite.Witness.Par
import Sylvanite.Spec.Tokens.DeskClaims
import Sylvanite.Proof.Defs.Tokens.DeskCoarse
import Sylvanite.Proof.Impl.Tokens.ClientWitness
/-!
A family of token clients over the face of Spec/Tokens/Desk.lean: the clerk of DeskCoarse.lean and the model of
machine.rs, each rule with a switch, over an OPRF that accepts a key under its own name and a response that starts
with 0. Tokens have nonces, by number. The steps have no coins, so the kernel runs them.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model Impl Impl.Tok Impl.Tok.Cl Engine Gate Tok.Ind Client Function

deriving instance DecidableEq for Inp, Cred, Wallet

/-! ### The setting: a day, leads up to ten minutes, a week's window, a list with two keys under any date, and its first version dated 0 -/

def K : Kind := Tok.kinds[0]
def lim : Limits := ⟨9, 8, 0, 100, 3600⟩
abbrev day : ℕ := 86400
def fine (c : accept.Config) : Prop := c.window.val = 604800 ∧ c.sealed = false
/-- The newer key comes first and starts at noon of day 9; the older one ends with day 20. -/
def listed : Directory := ⟨[], [⟨0x5303, 3 :: .replicate num(digestBytes) 4, 820800, 4000000⟩, ⟨0x5303, .replicate num(digestBytes + 1) 3, 0, 1814400⟩]⟩
/-- Its text. -/
def listing : Bytes := be num(listingLen) num(listingText)
theorem listing_eq : listing = listed.json := by decide +kernel
/-- The first version of the list, with the older key alone. -/
def older : Directory := ⟨[], listed.keys.tail⟩
def lists : Keys.Lists where
  H := Unit
  X := Unit
  init := ()
  next _ _ _ := ()
  Read _ d n := dirV d = listed ∨ dirV d = older ∧ n ≤ 604800
  S _ e := entryV e ∈ listed.keys
def feed : Feed lists := ⟨none, fun _ _ x => (vV x).drop 8 = listed.json ∨ vV x = be 8 0 ++ older.json⟩

abbrev Purse := Wallet ℕ Unit
abbrev Act := Client.Action ℕ Unit Purse
abbrev Evt := Client.Event ℕ Unit Purse

variable (B : Lib)

/-- The rules. `home` is the shelf for the tokens of a period; `roomy` the test of the settings; `shared` makes visits fail
while a refill has the lease; `clear` puts the first nonce into the request; `hold` is the length of the lease; `mask` hides a part of the state from `look`. Record 6 is for variants. -/
structure Mach where
  start : Config B → Memory → ℕ → Bytes → Bytes → ℕ → Next B ℕ Unit Purse := Client.start
  step : Config B → Memory → At B ℕ Unit → Evt → Next B ℕ Unit Purse := Client.step
  home : ℕ → ℕ := (· % 3)
  due : ℕ → Bool := fun n => 3600 ≤ n % day ∧ n % day < day - 7200
  life : ℕ → ℕ := fun op => if op = 1 then 3600 else 300
  timely : (began date : ℕ) → Bool := fun n d => n - n % day + day - 7200 ≤ min (d + 604800) top ∧ d ≤ n - n % day + 2 * day
  (roomy leased barring : Bool := true)
  (shared clear : Bool := false)
  hold : ℕ := 3900
  mask : Mem → Mem := id

structure Holder where
  cfg : Option (accept.Config × Fin 3001) := none
  records : ℕ → Bytes := fun _ => []
  stock : ℕ → Purse := fun _ => ⟨0, []⟩
  lease : ℕ × ℕ := (0, 0)
  bar : Bool := false
  key : Option Bytes := none

structure Seat where
  (owner op : ℕ)
  site : Bytes
  (started dead holds drawn : Bool := false)
  (shelf began last version till : ℕ := 0)
  stage : Stage := .idle
  mem : Memory := {}
  pos : At B ℕ Unit := .idle
  todo : Act := .list
  opened : List ℕ := []

/-- The OPRF has the keys validated, the sessions (outputs, and whether Finalize is still to come) and the errors. -/
structure St where
  users : ℕ → Holder := fun _ => {}
  seats : ℕ → Option (Seat B) := fun _ => none
  (count now nonces rejected : ℕ := 0)
  issued : Issued := fun _ => none
  newest : Option Bytes := none
  keys : List Bytes := []
  sessions : List (Option (ℕ × Bool)) := []

variable {B}

def settings (B : Lib) (c : accept.Config) : Config B :=
  ⟨K, vV c.issuer, vV c.base, vV c.request_url, vV c.key_base, c.origins.map fun l => vsV l.val,
    c.cells.val.map cellV, c.batch.val, c.window.val, c.period.val, c.failures.val, c.sealed⟩
def piles (c : Config B) : List (Bytes × Bytes) := c.cells.map fun x => (digest c x, x.ext)

def event (ev : machine.Event) : Evt := (eventV ev).plain.map (fun _ => 0) (fun _ => ()) fun _ => ⟨0, []⟩

/-- A header has the number of the nonce, key id, digest and extensions. A form above 7 has the number of a nonce. -/
def told (clear : Bool) (now : ℕ) (s : Seat B) : Option Out :=
  match s.todo with
  | .read r => some (.read r) | .swap r .. => some (.swap r) | .readW => some (.read 2) | .swapW .. => some (.swap 2)
  | .get u n => some (.get u n (s.last - now))
  | .post u f b n => some (.post u (f + match s.pos with | .post _ _ (j :: _) => if clear then 8 * (j + 1) else 0 | _ => 0) b n (s.last - now))
  | .header x => some (.header (be 8 x.inp.nonce ++ x.inp.keyId ++ x.inp.digest ++ x.ext))
  | .count n => some (.count n) | .fail e => some (.fail e)
  | _ => none

def within : Act → Bool
  | .random _ | .seal _ | .check .. | .validate .. | .load .. | .blind .. | .finalize _ => true
  | _ => false
def posts : Act → Bool | .post .. => true | _ => false
def raises : Act → Bool | .swap 3 .. => true | _ => false

variable (μ : Mach B)

def Seat.emit (now : ℕ) (s : Seat B) : Option Out :=
  match s.stage with
  | .idle | .pass => told μ.clear now s
  | .list => some .file
  | .peek => some (.read 4) | .take => some (.swap 4) | .release => some (.put 4)
  | .barred => some (.read 5) | .unbar | .barring => some (.put 5)

/-- The machine has moved to `y`. A stalled operation sends nothing (engine.rs). -/
def Seat.enter (s : Seat B) (y : Next B ℕ Unit Purse) (now : ℕ) : Seat B :=
  let timed := raises y.2.2 ∧ s.drawn = false ∨ posts y.2.2
  let y := if (s.began + 3000 < now ∨ now + 3000 < s.began) ∧ timed then stop y.1 .network else y
  let stop := s.began + μ.life s.op
  { s with
    mem := y.1, pos := y.2.1, todo := y.2.2
    last := if raises y.2.2 ∧ s.drawn = false then min stop (now + 300) else stop
    stage := match y.2.2 with
      | .header _ | .count _ | .fail _ => if s.holds then .release else .idle
      | .swap r .. => if r = 0 ∧ μ.leased then .peek else if r = 0 ∧ μ.barring then .unbar else .pass
      | .swapW .. => if s.op = 1 ∧ μ.barring then .barred else .pass
      | .list => .list
      | .read _ | .readW | .get .. | .post .. => .pass
      | _ => .idle }

def St.set (w : St B) (h : ℕ) (s : Seat B) : St B := { w with seats := update w.seats h (some s) }
def St.store (w : St B) (n : ℕ) (u : Holder) : St B := { w with users := update w.users n u }

/-- The result of the action under way. -/
def perform (w : St B) (s : Seat B) (ev : Evt) (fault : Option Bool) (now : ℕ) : Evt × St B × Seat B :=
  let u := w.users s.owner
  let bad : Evt := .failed (.oprf 0)
  match s.todo with
  | .random n => if fault.isSome then (bad, w, s) else (.nonces ((List.range n).map (w.nonces + ·)), { w with nonces := w.nonces + n }, s)
  | .validate ref pk => if pk = ref ∧ num(digestBytes) ≤ pk.length then (.bytes pk, { w with keys := w.keys ++ [ref] }, s) else (bad, w, s)
  | .blind .. => if fault.isSome then (bad, w, s) else
      let ok := match s.pos with | .blind _ e .. => decide (e.key ∈ w.keys) | _ => false
      (if ok then .bytes [] else bad, { w with sessions := w.sessions ++ [if ok then some (K.outputs, true) else none] },
        { s with opened := s.opened ++ [w.sessions.length] })
  | .finalize r => match s.opened with
    | [] => (bad, w, s)
    | j :: rest => let s := { s with opened := rest }
      match w.sessions[j]? with
      | some (some (n, fresh)) => if 7200 ≤ w.rejected then (bad, w, s) else
        let ok := fresh ∧ r.head? = some 0
        (if ok then .outputs (.replicate K.outputs ()) else bad,
          { w with sessions := w.sessions.set j (some (n, false)), rejected := w.rejected + if ok then 0 else 1 }, s)
      | _ => (bad, w, s)
  | .seal _ | .check .. | .load .. => (bad, w, s)
  | .readW => (if fault.isSome ∨ μ.shared ∧ s.op = 0 ∧ now ≤ u.lease.2 then .failed .store
      else .wallet (u.stock s.shelf) (some (u.stock s.shelf)), w, s)
  | .swapW old new => (if fault.isSome then .failed .store else .flag (old = u.stock s.shelf),
      if old = u.stock s.shelf ∧ fault ≠ some false then w.store s.owner { u with stock := update u.stock s.shelf new } else w, s)
  | .read r => (if fault.isSome then .failed .store else .bytes (u.records r), w, s)
  | .swap r old new => (if fault.isSome then .failed .store else .flag (u.records r = old),
      if u.records r = old ∧ fault ≠ some false then w.store s.owner { u with
        records := update u.records r new
        key := match s.pos with | .keySwap _ e => some e.key | _ => u.key } else w, s)
  | _ => (ev, w, s)

def move (c : Config B) (w : St B) (s : Seat B) (ev : Evt) (fault : Option Bool) (now : ℕ) : St B × Seat B :=
  let (e, w, s') := perform μ w s ev fault now
  let y := μ.step c s.mem s.pos e
  (match s.pos, y.2.1 with
    | .list .., .dueSwap p => p.key.elim w fun e => { w with issued := update w.issued (p.now / day + 1) e.key, newest := e.key }
    | _, _ => w, Seat.enter μ { s' with drawn := s.drawn || s.todo matches .random _ } y now)

def drive (c : Config B) (broken : Option ℕ) (now : ℕ) : (fuel : ℕ) → St B × Seat B → St B × Seat B
  | fuel + 1, (w, s) => if within s.todo then drive c broken now fuel (move μ c w s (.failed (.oprf 0))
      (if broken = some (16 - fuel) ∧ (s.todo matches .random _ | .blind ..) then some false else none) now) else (w, s)
  | 0, x => x

def finish (h now : ℕ) (x : St B × Seat B) : Option Out × St B :=
  let o := x.2.emit μ now; (o, x.1.set h { x.2 with dead := o.isNone })

def give (c : Config B) (w : St B) (h : ℕ) (s : Seat B) (ev : Evt) (fault : Option Bool) (broken : Option ℕ) (now : ℕ) :
    Option Out × St B := finish μ h now (drive μ c broken now 17 (move μ c w s ev fault now))

def answer (c : Config B) (w : St B) (h : ℕ) (s : Seat B) (x : Reply) (now : ℕ) : Option Out × St B :=
  let u := w.users s.owner
  let wrote := x.fault ≠ some false
  let goes (w : St B) (s : Seat B) (ok : Bool) (stage : Stage) : Option Out × St B :=
    if x.fault = none ∧ ok then (Seat.emit μ now { s with stage }, w.set h { s with stage })
    else give μ c w h s (.failed (.oprf 0)) (some false) x.broken now
  if s.last < now then (some (.fail .store), w.set h { s with stage := .idle }) else
  match s.stage with
  | .list => give μ c w h s (match event x.ev with
      | .bytes t => if 8 ≤ t.length ∧ μ.timely s.began (beVal (t.take 8)) then .bytes t else .failed .directory
      | e => e) none x.broken now
  | .barring => goes (if wrote then w.store s.owner { u with bar := true } else w) s true .pass
  | .unbar => goes (if wrote then w.store s.owner { u with bar := false } else w) s true .pass
  | .barred => goes w s (!u.bar) .pass
  | .peek => goes w { s with version := x.fault.elim u.lease.1 fun _ => s.version, till := u.lease.2 } (u.lease.2 < now) .take
  | .take => let hit := u.lease = (s.version, s.till)
    goes (if hit ∧ wrote then w.store s.owner { u with lease := (s.version + 1, s.began + μ.hold) } else w)
      { s with holds := x.fault = none ∧ hit } hit (if μ.barring then .unbar else .pass)
  | .release => (told μ.clear now s,
      (if wrote then w.store s.owner { u with lease := (s.version + 2, 0) } else w).set h { s with stage := .idle })
  | _ => give μ c w h s (event x.ev) (if s.todo matches .read _ | .swap .. | .readW | .swapW .. then x.fault else none) x.broken now

def Holder.mem (u : Holder) (newest : Option Bytes) (t : ℕ) (c : accept.Config × Fin 3001) : Mem where
  lead := c.2
  tried i := ((B.readTimes (u.records 0)).getD [])[i.val]? = some (era day t * day + 1)
  kept := u.key.isSome ∧ u.key = newest
  purse b i := let m := era day t + b.toNat
    .ofNat _ ((u.stock (μ.home m)).held.countP fun x =>
      some ((x.inp.digest, x.ext), x.ends) = (piles (settings B c.1))[i.val]?.map (·, (m + 1) * day))
  lease := .ofNat _ (u.lease.2 + 1 - c.2 - max t 1)

/-- `valid` is the part of the test of the settings that no variant changes. Only bundled lists are played. -/
def box (valid : accept.Config → Bool) : ∀ q : Query lists, St B → q.Ans × St B
  | .setup n c lead, w =>
    if (w.users n).cfg = none ∧ w.count < 9 ∧ lead.val ≤ 600 ∧ valid c ∧ (μ.roomy → c.cells.length ≤ c.failures.val / 2) then
      (true, { w.store n { cfg := some (c, lead) } with count := w.count + 1 }) else (false, w)
  | .make n h op site, w => if (w.seats h).isNone ∧ (w.users n).cfg.isSome ∧ op.val ∈ [0, 1, 3] then
      (true, w.set h { owner := n, op := op.val, site := vV site }) else (false, w)
  | .start h field j, w => match (w.seats h).bind fun s => (w.users s.owner).cfg.map (s, ·) with
    | some (s, c) =>
      let now := w.now + c.2 + j
      let x := ((bv field).headD 0).toNat
      if ¬ (j ≤ 300 ∧ w.now + 900 < 8280000 ∧ (s.stage = .idle ∨ s.op = 0) ∧ s.dead = false) then (none, w) else
      if s.started ∧ s.op ≠ 0 ∨ s.op = 1 ∧ ¬ μ.due now ∨ s.op = 3 ∧ ¬ ((bv field).length = 1 ∧ x < 3) then (some (.count 0), w) else
      let s := { s with
        started := true, began := now, drawn := false, opened := []
        shelf := if s.op = 3 then x else if s.op = 0 ∧ s.mem.shown then s.shelf else μ.home (now / day + if s.op = 1 then 1 else 0) }
      let s' := s.enter μ (μ.start (settings B c.1) s.mem s.op (bv field) s.site now) now
      finish μ h now (w, if s.op = 3 ∧ μ.barring then { s' with stage := .barring } else s')
    | none => (none, w)
  | .go h x, w => match (w.seats h).bind fun s => (w.users s.owner).cfg.map (s, ·) with
    | some (s, c) =>
      if s.stage = .idle ∨ 300 < x.jitter ∨ s.stage = .list ∧ (match event x.ev with | .bytes t => t.drop 8 != listing && t != be 8 0 ++ older.json | _ => false : Bool)
      then (none, w) else answer μ (settings B c.1) w h s x (w.now + c.2 + x.jitter)
    | none => (none, w)
  | .ask x, w => let t := x.elim (fun t => if w.now < t ∧ t < 2 ^ 62 then t else w.now) fun _ => w.now
    (((t, ()), w.issued), { w with now := t })
  | .look n, w => ((w.users n).cfg.map fun c => (c.1, μ.mask ((w.users n).mem μ w.newest w.now c)), w)

end Sylvanite.Tok.Desk.Weak
