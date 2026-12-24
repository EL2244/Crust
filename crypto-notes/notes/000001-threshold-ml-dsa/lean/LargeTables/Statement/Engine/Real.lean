import LargeTables.Statement.Engine.Batch
import Common.Tools.Law

/-! # The engine for large groups: the protocol

The *environment* is any program that makes the calls of Call. It plays the corrupt holders C and the coordinator, and it stands for all honest code
outside the engine. The set C' is the set C⁺ ⊇ C of f holders that the proof picks.

**The premises of proofs/seed-engine-large.md as the model.** They amend those of section 5 of proofs/seed-engine.md.
* (P1) The environment names all *known* streams, once and before the first salt, as each program reads them. Known are the streams that deal under a
  key with a holder in C', own keys among them, and pads and MACs with a corrupt end.
* (P2) Hidden streams are uniform, and only honest code reads them. The step from keys and a PRF to such streams is no part of the bound.
* (P3) The environment stores a wire once, as points that fit its degree. Carried wires come from batches of the game.
* (P4) Salts and notes are uniform, and no memory is copied. A restart, a timeout or an erased wire makes a party refuse, so the environment can play
  these itself.
* H' is a random oracle with classical calls. The digest moves at public replies only, where proofs/seed-engine.md also hashes the empty ones. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine

namespace Setting
variable (G : Setting)
/-- A request: the program and the salts. -/
structure Request where (prog : G.Program) (salt : G.H → G.Dg)
/-- The request that an input holds, if it names this set-up and follows the profile. -/
abbrev Profile := G.Name → Option G.Request

/-- Calls of H'. -/
inductive Hash | name (x : G.Name) | chain (r : ℕ) (g : G.Dg) (e : G.Pub) | form (g : G.Dg)
@[reducible] def Hash.Ans : G.Hash → Type | .name _ => G.Dg | .chain .. => G.Dg × G.Coins | .form _ => G.Coins
def Hash.law : (z : G.Hash) → PMF (Hash.Ans G z)
  | .name _ => (unif G.Dg : PMF G.Dg) | .chain .. => (unif (G.Dg × G.Coins) : PMF (G.Dg × G.Coins)) | .form _ => (unif G.Coins : PMF G.Coins)
/-- The random oracle. -/
def oracle : Env G.Hash (Hash.Ans G) := Env.random (Hash.law G)
abbrev Code := Prog G.Hash (Hash.Ans G)

/-- All streams, by label. A MAC names its use (Join, first echo, second echo, or one of two lists), the digest, sender and receiver in this order, and
in a list the points of the sender. -/
structure Table where
  deal : G.Dg → G.Streams
  mac : Fin 3 → G.Dg → G.H → G.H → G.Mac
  list : Bool → G.Dg → G.H → G.H → G.Ver → G.Mac
  pad : G.Dg → Sym2 G.H → (ρ : G.Rg) → G.Value ρ → G.V ρ
  level : G.Dg → Sym2 G.H → Fin G.top → (ρ : G.Rg) → Fin 14 → G.Λ ρ
  blind : G.Dg → Sym2 G.H → G.Ver
instance : Fintype G.Ver := inferInstance
instance : Fintype G.Streams := inferInstance
instance : Fintype (G.H → G.H → G.Ver → G.Mac) := inferInstance
instance : Fintype (Sym2 G.H → (ρ : G.Rg) → G.Value ρ → G.V ρ) := inferInstance
instance : Fintype (Sym2 G.H → Fin G.top → (ρ : G.Rg) → Fin 14 → G.Λ ρ) := inferInstance
set_option synthInstance.maxSize 4096 in
instance : Fintype G.Table := Fintype.ofEquiv _ (proxy_equiv% G.Table)
instance : Nonempty G.Table := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

/-- What a party sends. -/
inductive Sent
  | stop
  | deal (macs : G.H → G.Mac) (list : G.Listed)
  | places (macs : G.H → G.Mac) (veiled : (ρ : G.Rg) → G.Cover ρ → G.P ρ) (valued : (ρ : G.Rg) → G.Value ρ → G.V ρ)
      (lifted : (ρ : G.Rg) → G.Lift ρ → G.P G.bit × G.P ρ)
  | note (n : G.Mac) | level (m : (ρ : G.Rg) → Fin 14 → G.Λ ρ) | echo (macs : G.H → G.Mac)
  | form (macs : G.H → G.Mac) (point : G.Ver) (opened : (ρ : G.Rg) → (G.kind ρ).Wide)
  | blind (m : G.Ver) | last (macs : G.H → G.Mac) (point : G.Ver)
/-- What the coordinator returns. The sum of MACs in a reply with slices is read in rounds 1 and 2. -/
inductive Reply
  | slices (sum : G.Mac) (y : G.Pts) | notes (n : G.H → G.Mac) | level (e : (ρ : G.Rg) → Fin 14 → G.Λ ρ) | echo (sum : G.Mac)
  | form (sum : G.Mac) (points : G.H → G.Ver) (y : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide) | blind (e : G.Ver) | last (sum : G.Mac) (points : G.H → G.Ver)
/-- The outputs at a party: the slots in use and the point. -/
abbrev Outs := (ρ : G.Rg) → G.Wire ρ → Option (Finset G.σ × G.P ρ)
/-- A run at a party, which has taken this number of replies. -/
structure Live where
  prog : G.Program
  rid : G.Dg
  priv : G.Priv
  given : (ρ : G.Rg) → G.Wire ρ → G.P ρ
  taken : ℕ := 0
  slices : G.Pts := 0
  seen : G.Seen := []
  now : G.Dg := rid
  note : G.Mac := 0
  formCoins : G.Coins := 0
inductive Run | unused | live (L : G.Live) | stopped (L : G.Live) | passed (L : G.Live)

variable {G} (C C' : Finset G.H)
/-- The streams that honest parties read. -/
def Table.mix (hid known : G.Table) : G.Table :=
  let quiet (a : Sym2 G.H) : Prop := ∀ j ∈ a, j ∉ C
  { deal g k := if Disjoint (G.members k) C' then hid.deal g k else known.deal g k
    mac u g j l := if quiet s(j, l) then hid.mac u g j l else known.mac u g j l
    list u g j l := if quiet s(j, l) then hid.list u g j l else known.list u g j l
    pad g a := if quiet a then hid.pad g a else known.pad g a
    level g a := if quiet a then hid.level g a else known.level g a
    blind g a := if quiet a then hid.blind g a else known.blind g a }
/-- The signed pads of j with all other holders. -/
def padded {β : Type} [AddCommGroup β] (j : G.H) (π : Sym2 G.H → β) : β := ∑ l ∈ univ.erase j, signed j l (π s(j, l))

namespace Live
variable (L : G.Live) (t : G.Table) (j : G.H)
def drafts : G.Drafts := L.prog.draft L.rid j (t.deal L.rid, L.priv)
def points : G.Pts := L.prog.points j (L.drafts t j) L.given L.slices
/-- The number of replies up to the last level. -/
def levels : ℕ := L.prog.depth + 1 + L.prog.height
/-- The point of a list: y, or μ_*. -/
def listed (last : Bool) : G.Ver := if last then L.prog.lastPoint (L.points t j) else L.prog.formPoint j (L.points t j) L.formCoins
/-- The reply to Open. -/
def opened : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide := match L.seen[L.prog.height + 1]? with | some (.opened _ y, _) => y | _ => 0
/-- The reply to Blind. -/
def blinded : G.Ver := match L.seen[L.prog.height + 2]? with | some (.blind e, _) => e | _ => 0
/-- **The message** after the replies so far. -/
def message : G.Sent :=
  let P := L.prog; let d := L.drafts t j; let y := L.points t j; let r := L.taken + 1
  let toward (m : G.H → G.Mac) : G.H → G.Mac := fun l => if l = j then 0 else m l
  if r = 1 then .deal (toward (t.mac 0 L.rid j)) (P.list L.rid j (t.deal L.rid, L.priv))
  else if r ≤ P.depth then .places (if r = 2 then toward (t.mac 1 L.rid j) else 0) (P.veiled d y r)
    (fun ρ v => ((P.valued j d y r ρ v).map (· + padded j (t.pad L.rid · ρ v))).getD 0) (P.lifted d y r)
  else if L.taken = P.depth then .note L.note
  else if L.taken < L.levels then let i := L.taken - P.depth - 1
    .level fun ρ m => if h : i < G.top then ((P.levelTerm j y L.seen i ρ m).map (· + padded j (t.level L.now · ⟨i, h⟩ ρ m))).getD 0 else 0
  else if L.taken = L.levels then .echo (toward (t.mac 2 L.now j))
  else if L.taken = L.levels + 1 then .form (toward (t.list false L.now j · (L.listed t j false))) (L.listed t j false) (P.openTerm y L.seen d)
  else if L.taken = L.levels + 2 then .blind fun ρ => if ρ ∈ P.rings then P.blindTerm j y L.seen L.opened ρ + padded j (t.blind L.now · ρ) else 0
  else .last (toward (t.list true L.now j · (L.listed t j true))) (L.listed t j true)
/-- The points of all holders in a list of degree d, computed from those that are shown. -/
def computed (d : ℕ) (y : G.H → G.Ver) : G.H → G.Ver := fun l ρ => if ρ ∈ L.prog.rings then listAt ρ d y ((G.kind ρ).pts.x l) else 0
/-- **The test of a list:** the own point stands, and the sum is that of the MACs of all others, each on its point as given or computed. -/
def Holds (last : Bool) (d : ℕ) (sum : G.Mac) (y : G.H → G.Ver) : Prop :=
  L.computed d y j = L.listed t j last ∧ sum = ∑ l ∈ univ.erase j, t.list last L.now l j (L.computed d y l)
/-- One call of the chain. -/
def chain (e : G.Pub) : G.Code G.Live := (fun a : G.Dg × G.Coins => { L with
  taken := L.taken + 1, seen := L.seen ++ [(e, a.2)], now := a.1 }) <$> call (Hash.chain L.seen.length L.now e)
/-- **A party takes the reply** to its last message, or stops. It draws its note when it has taken its last slice. -/
def take : G.Reply → G.Code (Option G.Live)
  | .slices sum y => let r := L.taken + 1
    if r ≤ L.prog.depth ∧ (∀ u : Fin 3, r = u.val + 1 → r ≤ 2 → sum = ∑ l ∈ univ.erase j, t.mac u L.rid l j) then do
      let n ← if r = L.prog.depth then sample (unif G.Mac) else pure 0
      pure (some { L with taken := r, note := n, slices := fun ρ x => if L.prog.slice x = r then y ρ x else L.slices ρ x })
    else pure none
  | .notes n => if L.taken = L.prog.depth ∧ n j = L.note then some <$> L.chain (.notes n) else pure none
  | .level e => if L.prog.depth < L.taken ∧ L.taken < L.levels then (fun L' : G.Live =>
      if ∃ ρ ∈ L.prog.rings, L.seen.length ≤ (L.prog.blocks ρ).length ∧ Meets (G.kind ρ).node (L'.seen.coins L.seen.length ρ).2 then none else some L') <$> L.chain (.level e) else pure none
  | .echo sum => if L.taken = L.levels ∧ sum = ∑ l ∈ univ.erase j, t.mac 2 L.now l j then
      (fun c : G.Coins => some { L with taken := L.taken + 1, formCoins := c }) <$> call (Hash.form L.now) else pure none
  | .form sum y o => if L.taken = L.levels + 1 ∧ L.Holds t j false G.f' sum y then some <$> L.chain (.opened (L.computed G.f' y) o) else pure none
  | .blind e => if L.taken = L.levels + 2 then some <$> L.chain (.blind e) else pure none
  | .last sum y => pure (if L.taken = L.levels + 3 ∧ L.Holds t j true G.f sum y ∧
      ∀ ρ ∈ L.prog.rings, listAt ρ G.f y ((G.kind ρ).slots.a G.base) + L.blinded ρ = 0 then some { L with taken := L.taken + 1 } else none)
/-- The reply, and then the next message or the pass. -/
def step (e : G.Reply) : G.Code (G.Sent × G.Run) := (fun
  | none => (.stop, .stopped L)
  | some L' => if L'.taken = L.levels + 4 then (.stop, .passed L') else (L'.message t j, .live L')) <$> L.take t j e
/-- What a party keeps at its pass. -/
def outs : G.Outs := fun ρ x => if L.prog.output ρ x then some ((L.prog.shape ρ x).used, L.points t j ρ (.prog x)) else none
end Live

/-! ## The calls of the environment -/
variable (G) in
/-- A run is named by its party i and the number n of the salt that it took. -/
inductive Call
  | hash (z : G.Hash)
  | fix (known : G.Program → G.Table)
  | store (ρ : G.Rg) (l : G.Stored ρ) (y : G.H → G.P ρ)
  | draw (i : G.H)
  /-- A party gets a request and its private values, forms the name, and sends round 1. -/
  | start (i : G.H) (x : G.Name) (priv : G.Priv)
  | reply (i : G.H) (n : ℕ) (e : G.Reply)
  /-- The last digest and the outputs of a run that has passed. -/
  | result (i : G.H) (n : ℕ)
variable (G) in
@[reducible] def Call.Ans : G.Call → Type
  | .hash z => Hash.Ans G z | .fix _ | .store .. => Unit | .draw _ => Option G.Dg | .start .. => Option (G.Dg × G.Sent) | .reply .. => G.Sent
  | .result .. => Option (G.Dg × G.Outs)
variable (G) in
/-- The stored wires. -/
abbrev Store := (ρ : G.Rg) → G.Stored ρ → Option (G.H → G.P ρ)
/-- Stores points that fit their degree, once. -/
def Store.put (t : G.Store) (ρ : G.Rg) (l : G.Stored ρ) (y : G.H → G.P ρ) : G.Store :=
  if t ρ l = none ∧ (G.kind ρ).Fits univ (G.f + #(G.storedAt ρ l) - 1) y then update t ρ (update (t ρ) l (some y)) else t
/-- The points of j on the given wires of a program, from the store and from the outputs that it holds by last digest. A wire is given only **in the slots
that were kept with it.** Its domain is not kept. The functionality computes on the elements that stand in the slots, so a use of the theorem shows the domains
of given wires itself. A wire is not erased, and any number of programs may carry it. -/
def Program.given (P : G.Program) (j : G.H) (t : G.Store) (held : G.Dg → G.Outs) (ρ : G.Rg) (x : G.Wire ρ) : Option (G.P ρ) :=
  match P.role ρ x with
  | .stored l => if G.storedAt ρ l = (P.shape ρ x).used then (t ρ l).map (· j) else none
  | .carried ρ' g x' m => (held g ρ' x').bind fun o => if o.1 = (P.shape ρ x).used then some (m.map o.2) else none
  | _ => some 0
/-- A family with one entry changed. -/
def put {β : Type} (s : G.H → ℕ → β) (i : G.H) (n : ℕ) (b : β) : G.H → ℕ → β := update s i (update (s i) n b)

variable (G) in
/-- The salts of honest parties: the number drawn, and the newest one until it is used. -/
structure Salts where (count : G.H → ℕ := 0) (newest : G.H → Option G.Dg := fun _ => none)
def Salts.draw (s : G.Salts) (i : G.H) (a : G.Dg) : G.Salts := ⟨update s.count i (s.count i + 1), update s.newest i (some a)⟩
def Salts.spend (s : G.Salts) (i : G.H) : G.Salts := { s with newest := update s.newest i none }

variable (G) in
/-- The runs of honest parties, on the hidden and the known streams. -/
structure Parties where
  hid : G.Table
  known : Option (G.Program → G.Table) := none
  runs : G.H → ℕ → G.Run := fun _ _ => .unused
namespace Parties
variable (s : G.Parties)
def table (P : G.Program) : G.Table := Table.mix C C' s.hid (s.known.getD (fun _ => s.hid) P)
def fix (k : G.Program → G.Table) : G.Parties := { s with known := some (s.known.getD k) }
/-- A run begins and sends round 1. -/
def begin (i : G.H) (n : ℕ) (L : G.Live) : G.Sent × G.Parties := (L.message (s.table C C' L.prog) i, { s with runs := put s.runs i n (.live L) })
/-- A live run takes a reply. -/
def reply (i : G.H) (n : ℕ) (e : G.Reply) : G.Code (G.Sent × G.Parties) := match s.runs i n with
  | .live L => (fun o => (o.1, { s with runs := put s.runs i n o.2 })) <$> L.step (s.table C C' L.prog) i e
  | _ => pure (.stop, s)
/-- The result of a run that has passed. -/
def result (i : G.H) (n : ℕ) : Option (G.Dg × G.Outs) := match s.runs i n with
  | .passed L => some (L.now, L.outs (s.table C C' L.prog) i)
  | _ => none
end Parties

variable (G) in
/-- The state of the real world. The memory holds outputs by last digest. -/
structure Real where
  parties : G.Parties
  store : G.Store := fun _ _ => none
  salts : G.Salts := {}
  memory : G.H → G.Dg → G.Outs := fun _ _ _ _ => none

/-- The honest parties, as a program for each call. -/
def engine (X : G.Profile) : (c : G.Call) → G.Real → G.Code (Call.Ans G c × G.Real)
  | .hash z, s => (·, s) <$> call z
  | .fix k, s => pure ((), { s with parties := s.parties.fix k })
  | .store ρ l y, s => pure ((), { s with store := s.store.put ρ l y })
  | .draw i, s => if i ∉ C ∧ s.parties.known.isSome then (fun a => (some a, { s with salts := s.salts.draw i a })) <$> sample (unif G.Dg)
      else pure (none, s)
  | .start i x priv, s => match X x with
    | none => pure (none, s)
    | some y => let given := y.prog.given i s.store (s.memory i)
      if s.salts.newest i = some (y.salt i) ∧ ∀ ρ x, (given ρ x).isSome then (fun rid : G.Dg =>
        let o := s.parties.begin C C' i (s.salts.count i) { prog := y.prog, rid, priv, given := fun ρ x => (given ρ x).getD 0 }
        (some (rid, o.1), { s with parties := o.2, salts := s.salts.spend i })) <$> call (Hash.name x)
      else pure (none, s)
  | .reply i n e, s => (fun o => (o.1, { s with parties := o.2, memory := match s.parties.runs i n, o.2.result C C' i n with
      | .live _, some r => update s.memory i (update (s.memory i) r.1 r.2)
      | _, _ => s.memory })) <$> s.parties.reply C C' i n e
  | .result i n, s => pure (s.parties.result C C' i n, s)

/-- The real world: uniform hidden streams, the honest parties, and the random oracle. -/
def real (X : G.Profile) : Env G.Call (Call.Ans G) where
  σ := G.Real × G.oracle.σ
  start := (unif G.Table).bind fun t => G.oracle.start.map fun T => ({ parties := { hid := t } }, T)
  answer := under G.oracle.answer (engine C C' X)

end Setting
end LargeTables
