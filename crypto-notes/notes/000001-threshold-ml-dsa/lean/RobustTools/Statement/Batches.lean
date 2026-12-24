import RobustTools.Statement.Locks
import SeedEngine.Statement.Simulator
/-! # Tools for robust signers on seeds: batches with tallies, locks and openings

A batch runs the rounds of the engine on seeds, with three changes. Join and the last step of the check are tallies of all preparers.
A preparer notes the hash of a secret string in round 1, locks in the act of its pass, and takes its outputs when it is ready. A
preparer that has passed Join and has not locked may open the batch. It then shows its streams under this name but those of words,
its points of carried wires and its private values, the pads and the values for covers of each round that it has sent, and its entry in
the last tally. By our reading each claim in the clear that section 3 of proofs/exact-robust.md allows is a function of these values. No
claim states this. The word of Join shows in its reveal only, and no act shows its pieces.

This file holds the parties. `front` is the order of acts, which parties and simulator share, and a `Core` computes what is sent. The model
is that of `SeedEngine.Statement.Real`: known streams are named once, hidden ones are uniform, and all hashes are random oracles with
classical calls. Pads and covers are the streams of the keys `k_B`, after the step to uniform streams. Accounts, signatures and disputes on
keys stand outside, and so do the rules on items, timers and restarts. A reply to round 1 is a string that also holds the notes. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting

/-- Salts of tallies, strings of locks, the entry that parties hand in, the notes in a reply, and a number that no check ring falls below. -/
structure Extra (G : Setting) where
  (Salt Seed : Type)
  [salt : Fintype Salt] [salt' : Nonempty Salt] [seed : Fintype Seed] [seed' : Nonempty Seed]
  entry : G.Entry
  notes : G.Str → G.H → G.Dg
  least : ℕ
  large : ∀ c, least ≤ Fintype.card (G.ring c).Λ

attribute [instance] Extra.salt Extra.salt' Extra.seed Extra.seed'

namespace Extra
variable {G : Setting} [G.Chosen] (E : Extra G)
/-- The tallies. A key is a name, with the last digest of a view for the check and none for Join. -/
abbrev tallies : Tallying G.H G.f :=
  { Key := G.Dg × Option G.Dg, Blind := G.Dg × Bool, Rg := G.Rg, Salt := E.Salt, Dg := G.Dg, S := Unit, K := fun c => (G.ring c).Λ,
    I := fun _ => G.Tested, pts := fun c => (G.ring c).pts, base := (), corrupt := G.corrupt, hidden := holding G.f G.corrupt,
    slots := fun c => ⟨fun _ => (G.ring c).slot G.base, fun _ => (G.ring c).isSlot G.base, fun _ _ h => absurd rfl h⟩
    least := E.least, large := E.large, plain := False }
abbrev commits := E.tallies.commits
abbrev locks := E.tallies.locks E.Seed
/-- The streams of words by key, and of blinds by name. -/
abbrev Marks := (E.tallies.Key → (c : G.Rg) → G.Sets → Coeffs G.H (G.ring c).Λ) × (G.Dg → G.Sets → E.tallies.Blinds)
set_option synthInstance.maxSize 2048 in
instance : Fintype E.Marks := inferInstance
instance : Nonempty E.Marks := ⟨0, 0⟩
variable {E}
/-- Words of the sets that hold `C` and blinds of `C⁺` from `hid`, and all others from `known`. -/
def Marks.mix (hid known : E.Marks) : E.Marks :=
  (fun κ c U => if G.corrupt ⊆ U.1 then hid.1 κ c U else known.1 κ c U, fun n => Setting.pick (hid.2 n G.plus) (known.2 n))

/-- The steps of a run. -/
inductive Phase | joining | live | closing | locked | ready | failed | dead | over
variable (G) in
/-- What is public of a run: the request, the view, the step, the number of rounds sent, and the notes in the view. -/
structure Course where (req : G.Request) (view : G.View) (phase : Phase) (rounds : ℕ) (notes : G.H → G.Dg)
/-- The key of Join, or of the check. -/
def tag (check : Bool) (v : G.View) : G.Dg × Option G.Dg := (v.rid, if check then some v.now else none)
/-- The frame: all preparers, and the ring `K` for Join. -/
def frame (X : G.Profile) (check : Bool) (P : G.Program) (v : G.View) : E.tallies.Frame :=
  ⟨P.preparers, if check then X.rings P else {.two}, (v.rid, check)⟩
/-- The entry `m_j` in the world `W` of `j`. Join has no tested wire. -/
def entryOf (X : G.Profile) (check : Bool) (P : G.Program) (v : G.View) (W : G.World) (k : E.Marks) (j : G.H) : E.tallies.Entry := fun c =>
  if c ∈ (frame (E := E) X check P v).rings then (if check then P.blinded c (some j) W v.seen (k.2 v.rid · c) else 0) +
    (G.ring c).pts.weight ((G.ring c).slot G.base) P.preparers j * word (E.tallies.slots c) P.preparers {()} (k.1 (tag check v) c) j
  else 0
variable (E) in
/-- What a party shows when it opens. -/
structure Opened where
  (src : G.Sets → Option G.Stream) (side : G.Sets → Option G.Side) (blind : G.Sets → Option E.tallies.Blinds)
  (car : G.Cars) (vals : G.Vals) (priv : G.Priv)
/-- The streams of the sets without `j`. -/
def without {β : Type} (j : G.H) (t : G.Sets → β) : G.Sets → Option β := fun U => if j ∈ U.1 then none else some (t U)
def opened (L : G.Live) (t : G.Table) (b : G.Sets → E.tallies.Blinds) (j : G.H) : E.Opened :=
  ⟨without j (t.src L.view.rid), without j (t.side L.view.rid), without j b, L.car, L.vals, L.priv⟩
variable (G) in
/-- The pads of a party with each other holder, and the values of its keys for covers, under the label of one round. -/
abbrev Pads := (G.H → G.Msg) × (Finset G.H → (b : G.Bundle) → (G.carrier b).T)
def padsOf (t : G.Table) (j : G.H) (r : ℕ) (g : G.Dg) : Pads G := (fun l => t.pad r g s(j, l), fun B => if j ∈ B then t.cover r g B else 0)

variable (E) in
/-- The calls of the environment, beside those of the three hashes. A run is named by its party and the number of its salt. -/
inductive Ask
  | fix (known : G.Program → G.Table) (marks : E.Marks)
  | draw (i : G.H)
  | start (i : G.H) (x : G.Name) (priv : G.Priv)
  | root (i : G.H) (n : ℕ) (ρ : G.Dg)
  | list (i : G.H) (n : ℕ) (l : G.H → E.tallies.Entry × E.Salt)
  | reply (i : G.H) (n : ℕ) (e : G.Str)
  | ready (i : G.H) (n : ℕ) (pre : G.H → E.Seed)
  | «open» (i : G.H) (n : ℕ)
  | pads (i : G.H) (n r : ℕ)
  | entry (i : G.H) (n : ℕ)
  | result (i : G.H) (n : ℕ)
variable (E) in
inductive Answer
  | refused | done | stop | salt (a : Option G.Dg) | started (rid : G.Dg) (h : Option G.Dg) | reveal (m : E.tallies.Entry × E.Salt)
  | round (m : G.Msg) (note : Option G.Dg) | commit (h : Option G.Dg) | locked (s : Option E.Seed) | opened (o : E.Opened)
  | pads (p : Pads G) | entry (m : Option E.tallies.Entry) | result (r : Option G.Result)
variable (E) in
/-- The hashes for tallies and for locks. -/
abbrev Hash := E.commits.Hash ⊕ E.locks.Hash
variable (E) in
abbrev Call := (G.Hash ⊕ E.Hash) ⊕ E.Ask
variable (E) in
abbrev Call.Ans : E.Call → Type := Two (Two (Setting.Hash.Ans G) fun _ => G.Dg) fun _ => E.Answer
variable (E) in
/-- The public course of all runs, with the seats of tallies and the locks, which hold entries, salts and strings also before they are shown. -/
structure Mem where (runs : G.H → ℕ → Option (Course G)) (tally : E.commits.State) (locks : E.locks.State)
def Mem.start : E.Mem := ⟨fun _ _ => none, .start _, .start _⟩
def Mem.put (m : E.Mem) (i : G.H) (n : ℕ) (u : Course G) : E.Mem := { m with runs := Setting.put m.runs i n (some u) }

variable (E) in
/-- What stands behind the order of acts, with a state of the type `τ`. `reply` gives nothing at a stop, and no message after the last
round. `entry` also tells whether the entry fixes the honest sum. -/
structure Core (Q : Type) (R : Q → Type) (τ : Type) where
  fix : (G.Program → G.Table) → E.Marks → τ → Prog Q R τ
  draw : G.H → τ → Prog Q R (Option G.Dg × τ)
  start : G.H → G.Name → G.Priv → τ → Prog Q R (Option (ℕ × G.Request × G.Dg) × τ)
  go : G.H → ℕ → τ → Prog Q R (G.Msg × τ)
  reply : G.H → ℕ → G.Str → τ → Prog Q R (Option (G.View × Option G.Msg) × τ)
  entry : E.Mem → G.H → ℕ → Bool → Course G → τ → Prog Q R ((E.tallies.Entry × Prop) × τ)
  finish : G.H → ℕ → τ → Prog Q R τ
  result : G.H → ℕ → τ → Prog Q R (Option G.Result)
  shows : E.Mem → G.H → ℕ → Course G → τ → Prog Q R (Option E.Opened × τ)
  pads : G.H → ℕ → G.Dg → Course G → τ → Pads G

section Front
variable {Q τ : Type} {R : Q → Type} (X : G.Profile) (hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)) (hash' : E.Hash → Prog Q R G.Dg)
  (core : E.Core Q R τ) (strict : Prop)
/-- Party `i` commits to its entry. -/
def commits' (m : E.Mem) (i : G.H) (n : ℕ) (check : Bool) (u : Course G) (x : τ) : Prog Q R (Option G.Dg × E.Mem × τ) :=
  let κ := tag check u.view
  let a := frame (E := E) X check u.req.prog u.view
  if m.tally.Open κ i a then do
    let y ← core.entry m i n check u x
    let r ← (Committing.State.commitTo { m.tally with tight := update m.tally.tight κ y.1.2 } κ i a y.1.1).via fun z => hash' (.inl z)
    pure (r.1, { m.put i n u with tally := r.2 }, y.2)
  else pure (none, m.put i n { u with phase := .over }, x)
/-- A step of locks. -/
def latches (m : E.Mem) (a : E.locks.Act) : Prog Q R (a.Ans × E.Mem) :=
  (fun r => (r.1, { m with locks := r.2 })) <$> (Locking.steps strict a m.locks).via fun z => hash' (.inr z)
/-- The order of acts. If `strict` holds, a party that may not pass a tally fails, and so does a test of preimages before all have locked. -/
def front : (c : E.Call) → E.Mem × τ → Prog Q R (Call.Ans E c × E.Mem × τ)
  | .inl (.inl z), s => (·, s) <$> hash z
  | .inl (.inr z), s => (·, s) <$> hash' z
  | .inr ask, (m, x) =>
    let no : Prog Q R (E.Answer × E.Mem × τ) := pure (.refused, m, x)
    let run (i : G.H) (n : ℕ) (k : Course G → Prog Q R (E.Answer × E.Mem × τ)) := (m.runs i n).elim no k
    match ask with
    | .fix known marks => (.done, m, ·) <$> core.fix known marks x
    | .draw i => (fun y => (.salt y.1, m, y.2)) <$> core.draw i x
    | .start i name priv => do
      match ← core.start i name priv x with
      | (some (n, y, rid), x) =>
        (fun r => (.started rid r.1, r.2)) <$> commits' X hash' core m i n false ⟨y, ⟨rid, []⟩, .joining, 0, fun _ => rid⟩ x
      | (none, x) => pure (.refused, m, x)
    | .root i n ρ => run i n fun u => if u.phase = .joining ∨ u.phase = .closing then
        let r := m.tally.reveal (tag (u.phase = .closing) u.view) i ρ
        pure (r.1.elim .refused .reveal, { m with tally := r.2 }, x) else no
    | .list i n l => run i n fun u => if u.phase = .joining ∨ u.phase = .closing then do
        let r ← (m.tally.test (tag (u.phase = .closing) u.view) strict i l).via fun z => hash' (.inl z)
        let m := { m with tally := r.2 }
        if r.1 = none then pure (.refused, m, x) else
        if r.1 ≠ some True then pure (.stop, m.put i n { u with phase := if u.phase = .closing then .failed else .over }, x) else
        if u.phase = .closing then
          (fun y => (.locked y.1, y.2.put i n { u with phase := .locked }, x)) <$> latches hash' strict m (.lock (u.view.rid, true) i)
        else do
          let h ← latches hash' strict m (.note (u.view.rid, true) i)
          let y ← core.go i n x
          pure (.round y.1 h.1, h.2.put i n { u with phase := .live, rounds := 1 }, y.2)
      else no
    | .reply i n e => run i n fun u => if u.phase = .live then
        let notes := if u.view.len = 0 then E.notes e else u.notes
        if (m.locks.noted (u.view.rid, true) i).map (·.2) ≠ some (notes i) then pure (.stop, m.put i n { u with phase := .failed }, x) else do
        match ← core.reply i n e x with
        | (none, x) => pure (.stop, m.put i n { u with phase := .failed }, x)
        | (some (v, some y), x) => pure (.round y none, m.put i n { u with view := v, rounds := u.rounds + 1, notes := notes }, x)
        | (some (v, none), x) =>
          (fun r => (.commit r.1, r.2)) <$> commits' X hash' core m i n true { u with view := v, phase := .closing, notes := notes } x
      else no
    | .ready i n pre => run i n fun u => if u.phase = .locked then do
        let r ← latches hash' strict m (.test (u.view.rid, true) u.req.prog.preparers u.notes pre)
        if r.1 then (.done, r.2.put i n { u with phase := .ready }, ·) <$> core.finish i n x else pure (.refused, r.2, x)
      else no
    | .open i n => run i n fun u => if u.phase = .live ∨ u.phase = .closing ∨ u.phase = .failed then
        (fun y => (y.1.elim .refused .opened, { m.put i n { u with phase := .dead } with
          tally := { m.tally with freed := update m.tally.freed (u.view.rid, true) True } }, y.2)) <$> core.shows m i n u x
      else no
    | .pads i n r => run i n fun u => if u.phase = .dead ∧ 1 ≤ r ∧ r ≤ u.rounds then
        pure (.pads (core.pads i r (u.view.upto (r - 1)).now u x), m, x) else no
    | .entry i n => run i n fun u => if u.phase = .dead then
        let r := m.tally.give (tag true u.view) i
        pure (.entry r.1, { m with tally := r.2 }, x) else no
    | .result i n => (.result ·, m, x) <$> core.result i n x
end Front

/-! ## The parties -/

variable (E) in
/-- The secret state of the honest parties. -/
structure Held where
  (hid : G.Table × E.Marks) (known : Option ((G.Program → G.Table) × E.Marks)) (count : G.H → ℕ) (salt : G.H → Option G.Dg)
  (runs : G.H → ℕ → Option G.Live) (out : G.H → ℕ → Option G.Result) (memory : G.H → G.Dg → (s : G.S) → G.Out s → Option (G.Held s))
def Held.table (s : E.Held) (P : G.Program) : G.Table := s.hid.1.mix ((s.known.map (·.1 P)).getD s.hid.1)
def Held.marks (s : E.Held) : E.Marks := s.hid.2.mix ((s.known.map (·.2)).getD s.hid.2)
/-- The message of the round after the view, or nothing after the last round. -/
def speaks (X : G.Profile) (L : G.Live) (t : G.Table) (j : G.H) : Prog G.Hash (Setting.Hash.Ans G) (Option G.Msg × G.Live) :=
  if L.view.len < L.req.prog.last then (fun o => (some o.2.sent, o.2)) <$> L.send X t j E.entry else pure (none, L)
/-- It takes a reply and speaks. -/
def hears (X : G.Profile) (L : G.Live) (t : G.Table) (j : G.H) (e : G.Str) :
    Prog G.Hash (Setting.Hash.Ans G) (Option (G.View × Option G.Msg) × G.Live) := do
  match ← advance call X L.req.prog j L.view L.sent e with
  | none => pure (none, L)
  | some v => (fun o => (some (v, o.1), o.2)) <$> speaks (E := E) X { L with view := v } t j
/-- What honest parties compute, where `hash` reaches the hash of the engine. -/
def parties {Q : Type} {R : Q → Type} (X : G.Profile) (hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)) : E.Core Q R E.Held where
  fix k k' s := pure { s with known := some (s.known.getD (k, k')) }
  draw i s := if i ∉ G.corrupt ∧ s.known.isSome then
      (fun a => (some a, { s with count := update s.count i (s.count i + 1), salt := update s.salt i (some a) })) <$> sample (unif G.Dg)
    else pure (none, s)
  start i x priv s := match X.parse x with
    | none => pure (none, s)
    | some y => if y.Fits i (s.salt i) priv (fun g k o => (s.memory i g k o).bind (·.address)) (fun _ _ => none) then do
        let rid : G.Dg ← hash (.name x)
        let held (k : G.S) (c : G.Car k) := (y.prog.reads k c).bind fun _ => s.memory i (y.source k c).1 k (y.source k c).2
        let L : G.Live := ⟨y, priv, fun k c => (held k c).bind (·.value), fun k c => ((held k c).map (·.point)).getD 0, 0, ⟨rid, []⟩, 0,
          fun _ => none⟩
        pure (some (s.count i, y, rid), { s with salt := update s.salt i none, runs := Setting.put s.runs i (s.count i) (some L) })
      else pure (none, s)
  go i n s := (s.runs i n).elim (pure (0, s)) fun L =>
    (fun o => (o.1.getD 0, { s with runs := Setting.put s.runs i n (some o.2) })) <$> (speaks (E := E) X L (s.table L.req.prog) i).via hash
  reply i n e s := (s.runs i n).elim (pure (none, s)) fun L =>
    (fun o => (o.1, { s with runs := Setting.put s.runs i n (some o.2) })) <$> (hears (E := E) X L (s.table L.req.prog) i e).via hash
  entry _ i n check u s := pure ((((s.runs i n).map fun L =>
    entryOf X check u.req.prog u.view (L.world (s.table u.req.prog)) s.marks i).getD 0, True), s)
  finish i n s := pure <| (s.runs i n).elim s fun L =>
    let out := L.result (s.table L.req.prog) i
    { s with out := Setting.put s.out i n (some out), memory := update s.memory i (update (s.memory i) out.digest out.held) }
  result i n s := pure (s.out i n)
  shows _ i n u s := pure ((s.runs i n).map fun L => opened L (s.table u.req.prog) (s.marks.2 u.view.rid) i, s)
  pads i r g u s := padsOf (s.table u.req.prog) i r g

variable (E) in
/-- The hashes for tallies and locks, as random oracles beside an environment. -/
def beside {Q : Type} {R : Q → Type} (W : Env Q R) : Env (Q ⊕ E.Hash) (Two R fun _ => G.Dg) where
  σ := W.σ × (E.Hash → Option G.Dg)
  start := W.start.map (·, fun _ => none)
  answer
    | .inl z, s => (W.answer z s.1).map fun r => (r.1, r.2, s.2)
    | .inr z, s => ((Env.random fun _ : E.Hash => unif G.Dg).answer z s.2).map fun r => (r.1, s.1, r.2)
variable (E) in
/-- The result of an environment against the honest parties, on uniform hidden streams. -/
def real (X : G.Profile) {α : Type} (A : Prog E.Call (Call.Ans E) α) : PMF α :=
  let hash (z : G.Hash) := call (R := Two (Setting.Hash.Ans G) fun _ : E.Hash => G.Dg) (.inl z)
  (unif (G.Table × E.Marks)).bind fun t => (E.beside G.oracle).law <| Prod.fst <$>
    A.serve (front X hash (fun z => call (R := Two (Setting.Hash.Ans G) fun _ => G.Dg) (.inr z)) (parties X hash) False)
      (.start, ⟨t, none, 0, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ _ _ => none⟩)
end Extra
end RobustTools
