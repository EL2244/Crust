import Pingo.Engine.Statement.Lemmas
import Pingo.Engine.Proof.Link
import Common.Tools.OracleTable
/-! The middle games. One host serves both: it keeps the simulator's log, and a pair of rules says how the sum at a
completion and the bits at a first pass are made. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}

variable (G) in
/-- The table of the oracles. -/
abbrev Tb := Tab (Hash.Ans G)

/-- The digest in an answer. -/
def dig : (z : G.Hash) → Hash.Ans G z → G.Dg
  | .name _, a => a
  | .chain .., a => a.1

/-- No two calls have given one digest. -/
def Clean (T : Tb G) : Prop := ∀ z z' a a', T z = some a → T z' = some a' → dig z a = dig z' a' → z = z'

/-- The table holds the calls that lead from the name of `x` to the view. -/
inductive Chain (T : Tb G) (x : G.Name) (L : G.Lay) : G.View → Prop
  | base {pid : G.Dg} {list : Fin G.T → G.Nonce} : G.parse x = some (L, list) → T (.name x) = some pid → Chain T x L ⟨pid, []⟩
  | step {v : G.View} {e : G.Str} {m : G.Msg} {g : G.Dg} {c : G.Coins} : Chain T x L v → v.len < last L →
      G.read L (v.len + 1) e = some m → T (.chain (v.len + 1) v.now e) = some (g, c) →
      Chain T x L (v.snoc (keep L (v.len + 1) m) c g)

/-- The view after its first `r` replies. -/
def cut (v : G.View) (r : ℕ) : G.View := ⟨v.pid, v.steps.take r⟩

variable (G) in
/-- The input of the name, the layout, the place and the newest view on which a run has sent. -/
structure Entry where
  x : G.Name
  L : G.Lay
  j : Fin G.T
  v : G.View

variable (G) in
/-- The state of a middle game. No answer reads `hist` or `early`. -/
structure Mid where
  tab : Tb G
  known : Option G.Table
  runs : G.Runs
  log : G.Log
  shown : G.Dg → Option (G.Group → G.Bits)
  hist : G.Party → G.Nonce → Option (Entry G)
  early : G.Name → Prop

variable (G) in
/-- The first state. -/
def Mid.first : Mid G :=
  ⟨fun _ => none, none, fun _ _ => .unused, ⟨fun _ _ _ => none, fun _ _ => none, fun _ _ => none⟩, fun _ => none,
    fun _ _ => none, fun _ => False⟩

/-- The known streams. -/
def Mid.table (s : Mid G) : G.Table := s.known.getD (Classical.arbitrary _)

variable (G) in
/-- How the sum at a completion and the bits at a first pass are made, given the known streams. -/
structure Rules where
  sum : G.Table → G.Log → G.Lay → G.View → PMF G.Msg
  bits : G.Table → G.Dg → G.Group → G.Bits

/-- What is sent for the signer at place `j` on the view `v`. -/
def Rules.send (ρ : Rules G) (known : G.Table) (s : G.Log) (L : G.Lay) (j : Fin G.T) (v : G.View) : PMF (G.Out × G.Log) :=
  if v.len < last L then
    if Others L j (s.sent (v.len + 1) v.now) then (ρ.sum known s L v).map fun τ => s.round known L j v τ 0
    else (unif G.Msg).map fun u => s.round known L j v 0 u
  else (unif (Fin G.T → G.F)).map (s.verdict known L j v)

/-- The state after a run has sent on the view of `h`, with the log `l`. -/
def Mid.after (s : Mid G) (i : G.Party) (ν : G.Nonce) (h : Entry G) (l : G.Log) : Mid G :=
  { s with
    runs := s.runs.set i ν (.live h.L h.j h.v), log := l,
    hist := fun i' ν' => if i' = i ∧ ν' = ν then some h else s.hist i' ν' }

/-- The run sends on the view of `h`. -/
def Mid.sends (s : Mid G) (ρ : Rules G) (i : G.Party) (ν : G.Nonce) (h : Entry G) : PMF (G.Out × Mid G) :=
  (ρ.send s.table s.log h.L h.j h.v).map fun o => (o.1, s.after i ν h o.2)

/-- The run stops. -/
def Mid.stop (s : Mid G) (i : G.Party) (ν : G.Nonce) : Mid G := { s with runs := s.runs.set i ν .stopped }

/-- The run passes on the view `v`, and the bits `b` are shown if no run has passed on its name. -/
def Mid.pass (s : Mid G) (i : G.Party) (ν : G.Nonce) (v : G.View) (b : G.Group → G.Bits) : Mid G :=
  { s with
    runs := s.runs.set i ν (.passed v.pid (shownCoins v.seen, v.now)),
    shown := update s.shown v.pid (some ((s.shown v.pid).getD b)) }

/-- The state with another table of the oracles. -/
def Mid.at (s : Mid G) (T : Tb G) : Mid G := { s with tab := T }

/-- The host of the middle games. -/
def gen (ρ : Rules G) : (c : G.Call) → Mid G → PMF (Call.Ans G c × Mid G)
  | .hash z, s => (ro (Hash.law G) z s.tab).map fun r => (r.1, s.at r.2)
  | .fix k, s => .pure ((), if s.known.isSome then s else
      { s with known := some k, early := fun x => s.tab (.name x) ≠ none })
  | .draw i, s =>
    if i ∉ G.corrupt ∧ s.known.isSome then
      (unif G.Nonce).map fun ν => (some ν, { s with runs := if s.runs i ν = .unused then s.runs.set i ν .drawn else s.runs })
    else .pure (none, s)
  | .start i ν x, s =>
    if s.runs i ν = .drawn then
      match opens i ν x with
      | none => .pure (none, s.stop i ν)
      | some (L, j) => (ro (Hash.law G) (.name x) s.tab).bind fun r =>
        ((s.at r.2).sends ρ i ν ⟨x, L, j, ⟨r.1, []⟩⟩).map fun o => (some (r.1, o.1), o.2)
    else .pure (none, s)
  | .reply i ν e, s =>
    match s.runs i ν, s.hist i ν with
    | .live L j v, some h =>
      if v.len < last L then (lawWith (ro (Hash.law G)) (advance call L v e) s.tab).bind fun r =>
        match r.1 with
        | none => .pure (.stop, (s.at r.2).stop i ν)
        | some v' => (s.at r.2).sends ρ i ν ⟨h.x, L, j, v'⟩
      else .pure (.stop, s)
    | _, _ => .pure (.stop, s)
  | .verdict i ν y, s =>
    match s.runs i ν with
    | .live L j v =>
      if v.len < last L then .pure ((), s)
      else if s.log.Passes s.table L j v y then .pure ((), s.pass i ν v (ρ.bits s.table v.pid))
      else .pure ((), s.stop i ν)
    | _ => .pure ((), s)
  | .result i ν, s => .pure ((s.runs i ν).output, s)
  | .bits A pid, s => .pure ((s.shown pid).map (· A), s)

/-- The rules of the middle game of proofs/pingo-coin.md: the true reply, and the bits of the streams. -/
def midRules (hid : G.Table) : Rules G where
  sum known _ L v := .pure (truth L (v.len + 1) v.seen (values L (hid.mix known) v.pid))
  bits known pid := pick (hid.bits pid) (known.bits pid)

variable (G) in
/-- The hidden bits and, for each name, fair bits for the coins. -/
abbrev Spare := (G.Dg → G.Group → G.Bits) × (G.Dg → G.Att → G.circ.Fair → Bit)

instance : Fintype (Spare G) := inferInstance
instance : Nonempty (Spare G) := inferInstance

/-- The masked coins of a pool. -/
def Spare.masked (ω : Spare G) (known : G.Table) (L : G.Lay) (pid : G.Dg) : G.Att → Coin.Score :=
  Pool.masked ⟨L, fun a => (G.circ.coin (ω.2 pid a) : ℤ), ∅, none⟩ (pick (ω.1 pid) (known.bits pid))

/-- The rules of the simulator, with all coins drawn at the start. -/
def simRules (ω : Spare G) : Rules G where
  sum known s L v := (unif G.Msg).map (s.sum (ω.masked known L v.pid) L v)
  bits known pid := pick (ω.1 pid) (known.bits pid)

/-- The run of `h` has sent round `r` under the digest `g`. -/
def Entry.Sent (h : Entry G) (r : ℕ) (g : G.Dg) : Prop :=
  1 ≤ r ∧ r ≤ h.v.len + 1 ∧ r ≤ last h.L ∧ g = h.v.digest (r - 1)

/-- All honest signers have an entry. -/
def All {β : Type} (L : G.Lay) (s : Fin G.T → Option β) : Prop := ∀ l, Honest L l → (s l).isSome

/-- The structure of a state off collisions. -/
structure Inv (s : Mid G) : Prop where
  clean : Clean s.tab
  entry : ∀ i ν h, s.hist i ν = some h → i ∉ G.corrupt ∧ s.known.isSome ∧ opens i ν h.x = some (h.L, h.j) ∧
    Chain s.tab h.x h.L h.v ∧ Clear h.L h.v.seen ∧ s.runs i ν ≠ .unused ∧ s.runs i ν ≠ .drawn
  live : ∀ i ν L j v, s.runs i ν = .live L j v → ∃ x, s.hist i ν = some ⟨x, L, j, v⟩
  drawn : ∀ i ν, s.runs i ν = .drawn → i ∉ G.corrupt ∧ s.known.isSome
  sent : ∀ r g j, (s.log.sent r g j).isSome ↔ ∃ i ν h, s.hist i ν = some h ∧ h.j = j ∧ h.Sent r g
  told : ∀ g j, (s.log.told g j).isSome ↔ ∃ i ν h, s.hist i ν = some h ∧ h.j = j ∧ h.v.len = last h.L ∧ g = h.v.now
  sums : ∀ r g, (s.log.drawn r g).isSome ↔ ∃ i ν h, s.hist i ν = some h ∧ h.Sent r g ∧ All h.L (s.log.sent r g)
  passed : ∀ i ν pid out, s.runs i ν = .passed pid out → ∃ h, s.hist i ν = some h ∧ pid = h.v.pid ∧
    h.v.len = last h.L ∧ All h.L (s.log.told h.v.now) ∧ s.log.Agrees h.v ∧ out = (shownCoins h.v.seen, h.v.now)
  shown : ∀ pid, (s.shown pid).isSome ↔ s.runs.Passed pid

/-- The run is about to send on the view of `h`: its first message, or the next one after a reply. -/
structure Ready (s : Mid G) (i : G.Party) (ν : G.Nonce) (h : Entry G) : Prop where
  honest : i ∉ G.corrupt
  fixed : s.known.isSome
  opens : opens i ν h.x = some (h.L, h.j)
  chain : Chain s.tab h.x h.L h.v
  clear : Clear h.L h.v.seen
  next : (s.runs i ν = .drawn ∧ s.hist i ν = none ∧ h.v.len = 0) ∨
    ∃ r, h.v.len = r + 1 ∧ s.runs i ν = .live h.L h.j (cut h.v r) ∧ s.hist i ν = some ⟨h.x, h.L, h.j, cut h.v r⟩

/-- The messages in the log are those of the real engine on the streams `t`. -/
def Matches (s : Mid G) (t : G.Table) : Prop := ∀ i ν h, s.hist i ν = some h →
  (∀ r ≤ h.v.len, r < last h.L → s.log.sent (r + 1) (h.v.digest r) h.j = some (message h.L (cut h.v r) t h.j)) ∧
  (h.v.len = last h.L → s.log.told h.v.now h.j = some fun w => if w = h.j then 0 else toward h.L h.v t w h.j)

/-- The sums in the log are the true replies, and the shown bits are those of the streams. -/
def Truths (s : Mid G) (hid : G.Table) : Prop :=
  (∀ i ν h, s.hist i ν = some h → ∀ r ≤ h.v.len, r < last h.L → ∀ τ, s.log.drawn (r + 1) (h.v.digest r) = some τ →
    τ = truth h.L (r + 1) (cut h.v r).seen (values h.L (hid.mix s.table) h.v.pid)) ∧
  ∀ pid b, s.shown pid = some b → b = pick (hid.bits pid) (s.table.bits pid)

/-- The sums in the log hold the bits of the masked coins at open places, where all earlier replies equal the drawn sums, and
the shown bits are those of `ω`. -/
def Digits (s : Mid G) (ω : Spare G) : Prop :=
  (∀ i ν h, s.hist i ν = some h → ∀ r ≤ h.v.len, r < last h.L → ∀ τ, s.log.drawn (r + 1) (h.v.digest r) = some τ →
    s.log.Agrees (cut h.v r) → ∀ l a, G.circ.round (G.circ.out l) = r + 1 → a ∈ h.L.atts →
      τ.1 (G.circ.out l) a = digit (ω.masked s.table h.L h.v.pid a) l) ∧
  ∀ pid b, s.shown pid = some b → b = pick (ω.1 pid) (s.table.bits pid)

/-- All honest signers of the layout have started on the input `x`. -/
def Started (s : Mid G) (x : G.Name) (L : G.Lay) : Prop :=
  ∀ j, Honest L j → ∃ ν h, s.hist (L.S j) ν = some h ∧ h.x = x

/-- The input was hashed before the streams were fixed, or they are not fixed yet. -/
def Early (s : Mid G) (x : G.Name) : Prop := s.known = none ∨ s.early x

/-- No call was lucky, and no early name has all its honest signers. -/
def Alert (s : Mid G) (hid : G.Table) : Prop :=
  (∀ x L v, Chain s.tab x L v → ¬ Early s x → Caught L v.seen (values L (hid.mix s.table) v.pid)) ∧
  ∀ x L list, G.parse x = some (L, list) → Early s x → ¬ Started s x L

/-- The chance that a test lets a signer pass that may not pass. -/
def hit : G.Call → Mid G → ℝ≥0∞
  | .verdict i ν _, s =>
    match s.runs i ν with
    | .live L _ v => if v.len < last L then 0 else 1 / Fintype.card G.F
    | _ => 0
  | _, _ => 0

end Pingo.Engine.Proof
