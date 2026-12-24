import Pingo.Powers.Statement.Lemmas
import Pingo.Powers.Proof.Link
import Common.Tools.OracleTable
/-! The middle games. One host serves all: it keeps the simulator's log, and rules say how the sum at a completion and the
points at a first pass are made. -/
noncomputable section
namespace Pingo.Powers.Proof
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
  | step {v : G.View} {e : G.Str} {m : G.Msg} {g : G.Dg} {c : G.Coins} : Chain T x L v → v.len < 31 →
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
/-- The layout and the view of a first pass, and the points of all places. -/
structure Shown where
  L : G.Lay
  v : G.View
  pts : Fin G.T → G.Output

variable (G) in
/-- The state of a middle game. No answer reads `hist` or `early`. -/
structure Mid where
  tab : Tb G
  known : Option G.Table
  runs : G.Runs
  log : G.Log
  shown : G.Dg → Option (Shown G)
  hist : G.Party → G.Nonce → Option (Entry G)
  early : G.Name → Prop

variable (G) in
/-- The first state. -/
def Mid.first : Mid G :=
  ⟨fun _ => none, none, fun _ _ => .unused, ⟨fun _ _ _ => none, fun _ _ => none, fun _ _ => none⟩, fun _ => none,
    fun _ _ => none, fun _ => False⟩

/-- The known streams. -/
def Mid.table (s : Mid G) : G.Table := s.known.getD 0

variable (G) in
/-- How the sum at a completion and the points at a first pass are made, given the known streams, and the hidden pieces. -/
structure Rules where
  sum : G.Table → G.Log → G.Lay → G.View → PMF G.Msg
  pts : G.Table → G.Lay → G.View → Fin G.T → G.Output
  secrets : G.Secrets

/-- What is sent for the holder at place `j` on the view `v`. -/
def Rules.send (ρ : Rules G) (known : G.Table) (s : G.Log) (L : G.Lay) (j : Fin G.T) (v : G.View) : PMF (G.Out × G.Log) :=
  if v.len < 31 then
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

/-- The run passes on the view `v`, and the points `b` are fixed if no run has passed on its name. -/
def Mid.pass (s : Mid G) (i : G.Party) (ν : G.Nonce) (L : G.Lay) (j : Fin G.T) (v : G.View) (b : Fin G.T → G.Output) : Mid G :=
  { s with
    runs := s.runs.set i ν (.passed v.pid (((s.shown v.pid).getD ⟨L, v, b⟩).pts j)),
    shown := update s.shown v.pid (some ((s.shown v.pid).getD ⟨L, v, b⟩)) }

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
      if v.len < 31 then (lawWith (ro (Hash.law G)) (advance call L v e) s.tab).bind fun r =>
        match r.1 with
        | none => .pure (.stop, (s.at r.2).stop i ν)
        | some v' => (s.at r.2).sends ρ i ν ⟨h.x, L, j, v'⟩
      else .pure (.stop, s)
    | _, _ => .pure (.stop, s)
  | .verdict i ν y, s =>
    match s.runs i ν with
    | .live L j v =>
      if v.len < 31 then .pure ((), s)
      else if s.log.Passes s.table L j v y then .pure ((), s.pass i ν L j v (ρ.pts s.table L v))
      else .pure ((), s.stop i ν)
    | _ => .pure ((), s)
  | .result i ν, s => .pure ((s.runs i ν).output, s)
  | .pieces A pid, s =>
    .pure (if s.runs.Passed pid then some fun p => mix ρ.secrets s.table.secrets (pid, p) A else none, s)
  | .plain A x, s => (ro (Hash.law G) (.name x) s.tab).map fun r =>
    (if s.known.isSome ∧ G.parse x = none then some (mix ρ.secrets s.table.secrets (r.1, none) A) else none, s.at r.2)

/-- The points of all places on the streams `t`. -/
def truePts (L : G.Lay) (v : G.View) (t : G.Table) : Fin G.T → G.Output := fun j => powers L v.seen (points L j t v.pid)

/-- The points that the functionality gives for the values that the streams `t` name. -/
def namedPts (L : G.Lay) (v : G.View) (t : G.Table) : Fin G.T → G.Output := issued L t.secrets v.pid (named L v t)

/-- The rules of the middle game of proofs/pingo-helpers-ahead.md: the true reply, and the points of the streams. -/
def midRules (hid : G.Table) : Rules G where
  sum known _ L v := .pure (truth L (v.len + 1) v.seen (values L (mix hid known) v.pid))
  pts known L v := truePts L v (mix hid known)
  secrets := hid.secrets

/-- The rules of the simulator over the functionality. -/
def simRules (hid : G.Table) : Rules G where
  sum _ _ L v := (unif G.Msg).map (keep L (v.len + 1))
  pts known L v := namedPts L v (mix hid known)
  secrets := hid.secrets

/-- The run of `h` has sent round `r` under the digest `g`. -/
def Entry.Sent (h : Entry G) (r : ℕ) (g : G.Dg) : Prop :=
  1 ≤ r ∧ r ≤ h.v.len + 1 ∧ r ≤ 31 ∧ g = h.v.digest (r - 1)

/-- All honest holders have an entry. -/
def All {β : Type} (L : G.Lay) (s : Fin G.T → Option β) : Prop := ∀ l, Honest L l → (s l).isSome

/-- The structure of a state off collisions. -/
structure Inv (s : Mid G) : Prop where
  clean : Clean s.tab
  entry : ∀ i ν h, s.hist i ν = some h → i ∉ G.corrupt ∧ s.known.isSome ∧ opens i ν h.x = some (h.L, h.j) ∧
    Chain s.tab h.x h.L h.v ∧ Kept h.L h.v.seen ∧ s.runs i ν ≠ .unused ∧ s.runs i ν ≠ .drawn
  live : ∀ i ν L j v, s.runs i ν = .live L j v → ∃ x, s.hist i ν = some ⟨x, L, j, v⟩
  drawn : ∀ i ν, s.runs i ν = .drawn → i ∉ G.corrupt ∧ s.known.isSome
  sent : ∀ r g j, (s.log.sent r g j).isSome ↔ ∃ i ν h, s.hist i ν = some h ∧ h.j = j ∧ h.Sent r g
  told : ∀ g j, (s.log.told g j).isSome ↔ ∃ i ν h, s.hist i ν = some h ∧ h.j = j ∧ h.v.len = 31 ∧ g = h.v.now
  sums : ∀ r g, (s.log.drawn r g).isSome ↔ ∃ i ν h, s.hist i ν = some h ∧ h.Sent r g ∧ All h.L (s.log.sent r g)
  passed : ∀ i ν pid out, s.runs i ν = .passed pid out → ∃ h, s.hist i ν = some h ∧ pid = h.v.pid ∧
    h.v.len = 31 ∧ All h.L (s.log.told h.v.now) ∧ s.log.Agrees h.v ∧ ∃ b, s.shown pid = some ⟨h.L, h.v, b⟩ ∧ out = b h.j
  shown : ∀ pid, (s.shown pid).isSome ↔ s.runs.Passed pid

/-- The run is about to send on the view of `h`: its first message, or the next one after a reply. -/
structure Ready (s : Mid G) (i : G.Party) (ν : G.Nonce) (h : Entry G) : Prop where
  honest : i ∉ G.corrupt
  fixed : s.known.isSome
  opens : opens i ν h.x = some (h.L, h.j)
  chain : Chain s.tab h.x h.L h.v
  clear : Kept h.L h.v.seen
  next : (s.runs i ν = .drawn ∧ s.hist i ν = none ∧ h.v.len = 0) ∨
    ∃ r, h.v.len = r + 1 ∧ s.runs i ν = .live h.L h.j (cut h.v r) ∧ s.hist i ν = some ⟨h.x, h.L, h.j, cut h.v r⟩

/-- The messages in the log are those of the real engine on the streams `t`. -/
def Matches (s : Mid G) (t : G.Table) : Prop := ∀ i ν h, s.hist i ν = some h →
  (∀ r ≤ h.v.len, r < 31 → s.log.sent (r + 1) (h.v.digest r) h.j = some (message h.L (cut h.v r) t h.j)) ∧
  (h.v.len = 31 → s.log.told h.v.now h.j = some fun w => if w = h.j then 0 else toward h.L h.v t w h.j)

/-- The points that have been fixed are those of the rule `f`. -/
def Shows (s : Mid G) (f : G.Lay → G.View → Fin G.T → G.Output) : Prop := ∀ pid z, s.shown pid = some z → z.pts = f z.L z.v

/-- The sums in the log are the true replies, and the fixed points are those of the streams. -/
def Truths (s : Mid G) (hid : G.Table) : Prop :=
  (∀ i ν h, s.hist i ν = some h → ∀ r ≤ h.v.len, r < 31 → ∀ τ, s.log.drawn (r + 1) (h.v.digest r) = some τ →
    τ = truth h.L (r + 1) (cut h.v r).seen (values h.L (mix hid s.table) h.v.pid)) ∧
  Shows s fun L v => truePts L v (mix hid s.table)

/-- All honest holders of the layout have started on the input `x`. -/
def Started (s : Mid G) (x : G.Name) (L : G.Lay) : Prop :=
  ∀ j, Honest L j → ∃ ν h, s.hist (L.S j) ν = some h ∧ h.x = x

/-- The input was hashed before the streams were fixed, or they are not fixed yet. -/
def Early (s : Mid G) (x : G.Name) : Prop := s.known = none ∨ s.early x

/-- If the view holds the weights and a reply before round 31 is false, `D` is no constant. -/
def Caught (L : G.Lay) (v : G.Seen) (I : G.Inputs) : Prop :=
  30 ≤ v.length → EarlyError L (errors L v I) → ∃ m ≠ 0, (check L (errors L v I) (weight v)).coeff m ≠ 0

/-- No call was lucky, and no early name has all its honest holders. -/
def Alert (s : Mid G) (hid : G.Table) : Prop :=
  (∀ x L v, Chain s.tab x L v → ¬ Early s x → Caught L v.seen (values L (mix hid s.table) v.pid)) ∧
  ∀ x L list, G.parse x = some (L, list) → Early s x → ¬ Started s x L

/-- The chance that a test lets a holder pass that may not pass. -/
def hit : G.Call → Mid G → ℝ≥0∞
  | .verdict i ν _, s =>
    match s.runs i ν with
    | .live _ _ v => if v.len < 31 then 0 else 1 / Fintype.card G.F
    | _ => 0
  | _, _ => 0

/-- A position that the send on the view must find uniform lies outside `P`. -/
def Flawed (P : G.Label → G.Group → Prop) (L : G.Lay) (j : Fin G.T) (v : G.View) : Prop :=
  if v.len < 31 then ∃ p, Uses L (v.len + 1) p ∧ (¬ P (.mask v.pid (round (v.len + 1)) p) (starGroup L) ∨
    ∃ l ≠ j, ¬ P (.pad (round (v.len + 1)) v.now p) (pair L j l))
  else ∃ w, ¬ P (.blind v.now w) (starGroup L) ∨ ∃ l ≠ j, ¬ P (.verdict v.now w) (pair L j l)

/-- The errors of a view against the sums in the log. -/
def drawnErrors (l : G.Log) (v : G.View) : ℕ → G.Msg := fun r => reply v.seen r - (l.drawn r (v.digest (r - 1))).getD 0

/-- The polynomial of the view is not zero and vanishes at the secrets. -/
def Root (σ : G.Secrets) (l : G.Log) (L : G.Lay) (v : G.View) : Prop :=
  check L (drawnErrors l v) (weight v.seen) ≠ 0 ∧
    MvPolynomial.eval (fun p => value fun U : Sets G.T G.f => σ (v.pid, p) (group L U)) (check L (drawnErrors l v) (weight v.seen)) = 0

/-- All sends found their positions in `P`, and no complete Verdict met a root. -/
def Sound (P : G.Label → G.Group → Prop) (σ : G.Secrets) (s : Mid G) : Prop := ∀ i ν h, s.hist i ν = some h →
  (∀ r ≤ h.v.len, ¬ Flawed P h.L h.j (cut h.v r)) ∧
    (h.v.len = 31 → All h.L (s.log.told h.v.now) → ¬ Root (mix σ s.table.secrets) s.log h.L h.v)

/-- Labels of blinds and pads, and labels of masks. -/
def IsLink : G.Label → Prop
  | .secret .. | .mask .. => False
  | _ => True
def IsMask : G.Label → Prop
  | .mask .. => True
  | _ => False

/-- The table with its blinds and pads, or its masks, taken from `u` at the positions in `P`. -/
def links (P : G.Label → G.Group → Prop) (t u : G.Table) : G.Table := redraw (fun ℓ A => IsLink ℓ ∧ P ℓ A) t u
def masks (P : G.Label → G.Group → Prop) (t u : G.Table) : G.Table := redraw (fun ℓ A => IsMask ℓ ∧ P ℓ A) t u

end Pingo.Powers.Proof
