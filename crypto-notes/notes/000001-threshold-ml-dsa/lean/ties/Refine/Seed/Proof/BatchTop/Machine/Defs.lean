import Refine.Seed.Proof.BatchTop.Base

/-! # What the game keeps of a member, and one round's data -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec keysWidth ranks squaresList

variable {st : setup.Setup} {G : Given st}

/-- A dealing as bytes give it: no part outside the parties, and no response outside the nodes. -/
def Canon (h : In (frame G).toCore Dig → Dig) (A : Finset F) (i : F) (d : Dealing F (τ G)) : Prop :=
  (∀ l ∉ parties st, d.1 l = h (.part none)) ∧ ∀ κ x, x ∉ shownAt st A i κ → d.2 κ x = 0
/-- A context whose name, if it has one, is that of m's batch. -/
def Own (m : Member F (τ G)) (k : Ctx (τ G)) : Prop := ∀ n, k = .name n → n = (m.batch, m.out)
/-- A point and a part without the places that the code does not send. -/
def cutPoint (a : ℕ) (κ : Bool) (p : Point F (τ G)) : Point F (types st) := (cut a κ p.1, p.2)
def partDown (a : ℕ) (p : Part F (τ G)) : Part F (types st) := (ctBytes p.1, fun κ => (p.2 κ).map (cutPoint a κ))
def cutShares (a : ℕ) (u : Bool → Batch.Places st → F) : Bool → Batch.Places st → F := fun κ => cut a κ (u κ)
/-- A message without its part. -/
def strip (x : Log.Message) : Log.Message := { x with part := none }
/-- Two trails that differ in parts alone. -/
def Alike (t u : Trail) : Prop := t.posted = u.posted ∧ t.read = u.read ∧ ∀ s l, (t.first s l).map strip = (u.first s l).map strip

variable (T : Posts) (Nm : Names st) (y : Y G)
/-- The calls under which a member's state is read between rounds. -/
def rest (m : Member F (τ G)) (sk : Key) (j : F) : Calls :=
  callsOf T Nm [] m y (frameOf (host y).plan m).joins 0 (fun _ => none) sk j
/-- The body of party l's post x, as the code's machine reads it. -/
def bodyA (m : Member F (τ G)) (j : F) (s : Step) (l : F) (x : Log.Message) : Body F (types st) :=
  (bodyOf (reading y.2.2.1 T [] m) st (proc G j) (bare m) s l x).1

/-- What the game keeps of party j's member m and trail t while nothing has met or been forged. -/
structure Good (j : F) (m : Member F (τ G)) (t : Trail) : Prop where
  out : G.first ⊆ m.out ∧ m.out ⊆ committee st
  fresh : m.last = none → m = { batch := m.batch, out := m.out, found := m.found } ∧ t = {}
  joined : m.last ≠ none → m.batch.val ≤ st.f.val ∧ #m.out ≤ st.f.val ∧ j ∈ committee st \ m.out
  inv : ∀ c, (start st c).batch = m.batch → (start st c).out = m.out →
    Inv (rest T Nm y m 0 j) st (ground G) (proc G j) c (down y.2.2.1 T Nm [] m t j) t
  digits : 25 ≤ last st (bare m) → m.digits.isSome
  seen : ∀ s l, ∀ x ∈ t.first s l, ∃ k, Own m k ∧ m.seen s l = some (k, bodyUp y.2.2.1 x.id l (bodyA T y m j s l x))
  unseen : ∀ s l, t.first s l = none → m.seen s l = none
  held : ∀ l, ∀ d ∈ m.held l, m.joins.isSome ∧ Canon y.2.2.1 (committee st \ m.out) l d
  squares : ∀ u ∈ m.squares, ∀ s, square st s = none → u s = 0

/-- The data of one round: party j takes the delivery b in the state g, with sk the seed of its key and c its carry. -/
structure SettingOf (P N Y g : Type) where
  T : P
  Nm : N
  vk : Holder → Vk
  y : Y
  g : g
  j : F
  b : List ℕ
  sk : Key
  c : session.Carry
abbrev Setting (G : Given st) := SettingOf Posts (Names st) (Y G) (Ghost G)

namespace Setting
variable (S : Setting G)
abbrev h := S.y.2.2.1
abbrev m := S.g.σ.mem S.j
abbrev t := S.g.trail S.j
abbrev A := committee st \ S.m.out
abbrev π := proc G S.j
/-- The game's side: plan, inbox, tables, environment, contexts, posts and result. -/
abbrev q := (host S.y).plan
abbrev i := inboxOf S.T S.Nm S.vk S.j S.b S.y S.g
abbrev tb := (host S.y).tablesOf S.m S.i
abbrev e := (host S.y).env S.j
abbrev K := contexts S.T S.Nm S.vk S.g.known S.m S.t S.j S.b S.y
abbrev P (s : Step) (l : F) := postAt S.h S.T S.Nm S.vk S.g.known S.m S.j S.b (S.K s) s l
abbrev out := _root_.Seed.Phase.round S.q S.tb S.e S.m S.i
abbrev trailTo (m' : Member F (τ G)) := BatchTop.trailTo S.T S.Nm S.vk S.g.known S.m S.t S.j S.b S.y m'
/-- The code's side. -/
abbrev H := callsAt S.T S.Nm S.vk S.j S.b S.y S.g S.sk
abbrev d := down S.h S.T S.Nm S.g.known S.m S.t S.j
abbrev qA := planOf S.H st (ground G) S.d
abbrev iA := Batch.inboxOf S.H st (ground G) S.π S.d S.c S.t S.b
abbrev KA := Batch.contexts S.H st (ground G) S.π S.d S.c S.t S.b
abbrev PA (s : Step) (l : F) := postOf S.H st S.π S.d S.c S.b (S.KA s) s l
abbrev outA := next S.H st (ground G) S.π S.d S.c S.t S.b
/-- A state of the round as the code's: its notes are the trail's first posts, or those of the delivery. -/
def dn (n : Member F (τ G)) : Member F (types st) :=
  down S.h S.T S.Nm S.g.known n { first := fun s l => S.t.first s l <|> S.P s l } S.j

/-- The party is open and good, and the carry is that of its batch. -/
structure Fine : Prop where
  ok : Ok G
  good : Good S.T S.Nm S.y S.j S.m S.t
  bytes : Bytes S.b
  slice : ∃ u : Slice U8, Rust.nats u.val = S.b
  live : ¬ Closed S.vk S.j S.g.σ
  batch : (start st S.c).batch = S.m.batch
  left : (start st S.c).out = S.m.out
  keys : S.c.keys = (carryOf G S.vk S.j).keys
/-- The clauses of Meets on marks, slices and parts fail. -/
structure Apart : Prop where
  marks : (marks S.h).Nodup
  came : ∀ s l, ∀ x ∈ S.i.1 s l, ∀ z, x.2.2.2 = some z → S.h (.slice (some z)) ∉ (BatchTop.marks S.h).take 3
  made : ∀ m' o l z, outcome S.T S.Nm S.vk S.j S.b S.y S.g = .moves m' (some o) → o.2.2.2 l = some z →
    S.h (.slice (some z)) ∉ (BatchTop.marks S.h).take 3
  again : S.m.last = some .reveal → ∀ l r z, trueSlices S.q S.tb (catchUp S.q S.m S.i)
    (seedsIn S.q S.m (view S.q S.m S.i).1) l r = some z → S.h (.slice (some z)) ∉ (BatchTop.marks S.h).take 3
  twins : ∀ p ∈ fresh S.T S.Nm S.vk S.j S.b S.y S.g, ∀ p' ∈ fresh S.T S.Nm S.vk S.j S.b S.y S.g,
    cutPart (#S.A) p = cutPart (#S.A) p' → p = p'
/-- The other clauses fail too, and a post of slices in the party's own name is not of the special kind. -/
structure Calm : Prop extends Apart S where
  clashes : ¬ Clashes S.H st (ground G) S.π S.d S.c S.t S.b
  repeats : ¬ Repeats S.H st (ground G) S.π S.d S.c S.t S.b
  mimics : S.m.last = some .reveal → ¬ Mimics S.H st (ground G) S.π S.d S.c S.t S.b
  own : S.m.last = some .spread → ∀ x ∈ S.P .spread S.j, x.parts.length = st.n.val →
    x.body = [] ∧ ∀ l ∈ committee st, Batch.digestsOf S.H st x.parts l ≠ S.h (.part (some (failing G)))
  special : S.m.last = some .reveal → ∀ l, ∀ x ∈ (S.trailTo (catchUp S.q S.m S.i)).first .spread l,
    x.id ≠ S.h (.slice (trueSlices S.q S.tb (catchUp S.q S.m S.i) (seedsIn S.q S.m (view S.q S.m S.i).1) l l))
  junk : S.m.last = some .reveal → ∀ l, ∀ x ∈ S.m.held l,
    junk S.T S.Nm S.vk S.j S.b S.y S.g l ≠ some (S.q.id (runOf S.q S.m) l x)

/-- The code's result u follows the game's result v: the same next state and the same bytes. -/
def Rel (u : _root_.Seed.Phase.Out F (types st)) (v : _root_.Seed.Phase.Out F (τ G)) : Prop := match v with
  | none => u = none
  | some (m', o) => ∃ a oA, u = some (a, oA) ∧
      (m'.last = none → o = none ∧ oA = none ∧ S.m.last = some .reveal ∧
        m' = { batch := m'.batch, out := m'.out, found := m'.found } ∧
        a = { batch := m'.batch, out := m'.out, found := m'.found } ∧ m'.batch.val = S.m.batch.val + 1 ∧
        S.m.out ⊆ m'.out ∧ m'.out ⊆ committee st) ∧
      (m'.last ≠ none → a = S.dn m' ∧ m'.batch = S.m.batch ∧ m'.out = S.m.out) ∧
      match o, oA with
      | none, none => True
      | some o, some oA => contextOf st oA.1 = contextOf st (ctxDown S.Nm S.m o.1) ∧
          (o.1 matches .sid ↔ m'.last = some .show) ∧
          bodyBytes st S.π a oA.2.1 = bodyBytes st S.π (bare m') (postDown o).2.1 ∧ partsBytes st a oA = partsOf m' o
      | _, _ => False
def Follows : Prop := S.Rel S.outA S.out
/-- A state of the round that differs from the member's in its notes alone. -/
def Noting (n : Member F (τ G)) : Prop := n = { S.m with seen := n.seen, twice := n.twice }
/-- The posts that the member reads, on each side. -/
abbrev X := (view S.q S.m S.i).1
abbrev XA := (view S.qA S.d S.iA).1
end Setting

end Refine.Seed.BatchTop.Proof.Machine
