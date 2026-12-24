import Shamir.Protocol.Defs
/-! One toss of one check, and the offsets that draw it afresh. -/
namespace Faest.Shamir.Miss
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses)
open List (finRange range)
variable {n : Nat}

/-- The steps of a check: its first comparison, the step that takes the values of each place, and its last comparison. -/
structure Pos where
  (b q cm : Nat)
  p : Plan
  ps : List Product
  tk : Nat → Nat
  parts : Nat → Bool
  taken : Item → Nat

def Pos.f (Y : Pos) : Nat := Y.p.folds.length
/-- The last step of toss s. -/
def Pos.tf (Y : Pos) (s : Nat) : Nat := Y.tk (2 * s) + 1 + if Y.parts (2 * s) then 1 else 0
def Pos.rs (Y : Pos) (s : Nat) : Nat := Y.tk (2 * s + 1) + 1
def Pos.last (Y : Pos) : Nat := Y.cm + 1 + if Y.parts (2 * Y.f + 3) then 1 else 0

def posOf (St : Settings n) (inputs : Party → Nat) (a : List Instr) : Pos :=
  let base := (St.path inputs a).length
  let off (m : Nat) := ((range m).flatMap (St.stage a (freshWires inputs a))).length
  { b := base + 1, q := a.length, cm := base + off (2 * (St.plan a).folds.length + 3), p := St.plan a, ps := unchecked a
    tk m := base + off m + if m = 0 ∨ St.refill a m ≠ [] then 4 else 0
    parts := St.parts a, taken := St.taken a }

structure Chk (path : List (Op n)) (Y : Pos) : Prop where
  cmp : opAt path Y.b = .compare
  take : ∀ m, m < 2 * Y.f + 3 → opAt path (Y.tk m) = .take ((needs Y.q Y.p m).map fun it => (it, Y.taken it))
  first : Y.b < Y.tk 0
  toss0 : ∀ s, s ≤ Y.f + 1 → opAt path (Y.tk (2 * s) + 1) = if Y.parts (2 * s) then .spread (.toss Y.q Y.p s true) else .toss Y.q Y.p s false
  toss : ∀ s, s ≤ Y.f + 1 → opAt path (Y.tf s) = .toss Y.q Y.p s (Y.parts (2 * s))
  resh : ∀ s, s ≤ Y.f → opAt path (Y.rs s) = .reshare Y.q Y.p Y.ps s
  ord1 : ∀ s, s ≤ Y.f → Y.tf s < Y.tk (2 * s + 1)
  ord2 : ∀ s, s ≤ Y.f → Y.rs s < Y.tk (2 * (s + 1))
  ord3 : Y.tf (Y.f + 1) < Y.cm
  cmp2 : opAt path Y.cm = .compare
  ver : opAt path Y.last = .verify Y.q Y.p Y.ps (Y.parts (2 * Y.f + 3))
  valid : Y.p.Valid Y.ps

/-- A check follows the instructions a. -/
def IsChk (C : Choice n) (opened : Bits) (a : List Instr) : Prop := ∃ c, Three.follow C.listing opened = a ++ .check :: c

/-- Toss s of the check Y, with the accepted γ at each step. -/
structure Site where
  Y : Pos
  s : Nat
  γ : Nat → Tag → Nat → K

namespace Site
variable (S : Site)

/-- The step in which shares of the toss are sent. -/
def r : Nat := S.Y.tk (2 * S.s) + 1
def id (k : Nat) : Nat := S.Y.taken (.toss S.Y.q S.s k)
def At (path : List (Op n)) : Prop := Chk path S.Y ∧ S.s ≤ S.Y.f + 1

def stockVal (v : Nat → K) : Item → K
  | .stock id => ((range (S.Y.p.tossed S.s)).find? (S.id · = id)).elim 0 v
  | _ => 0

def val (path : List (Op n)) (v : Nat → K) (t : Nat) : Item → K
  | .pad c => match opAt path (t + 3) with
    | .certify _ s mono fresh => combination s mono (S.γ (t + 3) c) fresh (S.stockVal v)
    | _ => 0
  | it => S.stockVal v it

def theta (path : List (Op n)) (lead : Fin n) (v : Nat → K) : Offsets n :=
  ⟨fun r t i => if i = lead then (opAt path r).draws[t]?.elim 0 (S.val path v r ·.1) else 0, fun _ _ _ => 0, fun _ _ => false⟩

structure Rel {G : Committee n} (path : List (Op n)) (H : Members n) (w : Nat → K) (t : Nat) (i : Fin n) (x y : Local n G.ν) : Prop where
  share : ∀ it, (∀ k, it ≠ .toss S.Y.q S.s k) → (∀ c, it ≠ .pad c) → (∀ id, it ≠ .stock id) → y.share it = x.share it
  stock : ∀ k, k < S.Y.p.tossed S.s → S.id k ∈ (path.take t).flatMap Op.stocked → ∀ p,
    y.share (.stock (S.id k)) p = x.share (.stock (S.id k)) p + (G.scheme.one H).scale (w k) i p
  pub : y.pub = x.pub
  tosses : y.tosses = x.tosses
  gamma : y.gamma = x.gamma
  published : y.published = x.published

def HasG {G : Committee n} (F : Full G) : Prop := ∃ i, F.Honest i ∧ (∀ u c s, u < S.r → F.op u = .gamma c s → F.passes u i = true) ∧
  S.γ = fun t => if t ≤ S.r then (F.state t i).gamma else fun _ _ => 0

def Link (I : Inst n) (out : Output) (τ τ' : I.Ω) (w : Nat → K) : Prop := ∀ sent,
  let F := I.full τ (fun _ _ => []) sent out
  let F' := I.full τ' (fun _ _ => []) sent out
  S.HasG F → S.HasG F' ∧ (∀ a t i, t ≤ S.r → (F'.reach a t i ↔ F.reach a t i)) ∧ (∀ a t i, t < S.r → F'.seen a i t = F.seen a i t) ∧
    ∀ t i, t ≤ S.r → F.Honest i → S.Rel F.path F.H w t i (F.state t i) (F'.state t i)

/-- Two runs have the same past at the toss. -/
structure Meet {G : Committee n} (F F' : Full G) (a : Sent n) (w : Nat → K) : Prop where
  corrupt : F'.corrupt = F.corrupt
  path : F'.path = F.path
  out : F'.out = F.out
  sub : Sub a F.sent
  sub' : Sub a F'.sent
  first : ∃ i, F.reach a S.r i
  past : ∀ t j, t ≤ S.r → F.reach a t j → F'.reach a t j ∧ S.Rel F.path F.H w t j (F.state t j) (F'.state t j)

end Site

def Wrong {G : Committee n} (F : Full G) (Y : Pos) : Prop :=
  ∃ t, F.memory Y.b Y.q Y.ps (.z t) ≠ F.memory Y.b Y.q Y.ps (.x t) * F.memory Y.b Y.q Y.ps (.y t)

def Dirty {G : Committee n} (C : Choice n) (P : Program) (F : Full G) (a : List Instr) : Prop :=
  IsChk C F.out.opened a ∧ Wrong F (posOf C.settings P.inputs a)

def Key {G : Committee n} (C : Choice n) (P : Program) (F : Full G) (S : Site) : Prop :=
  S.At F.path ∧ (∃ a, S.Y = posOf C.settings P.inputs a ∧ Dirty C P F a ∧ ∀ a', a'.length < a.length → ¬ Dirty C P F a') ∧
    (∃ i, F.reach F.sent S.r i) ∧ S.HasG F

structure Stable {G : Committee n} (F : Full G) (Y : Pos) : Prop where
  wire : ∀ t j w, Y.b ≤ t → t ≤ Y.last → (F.state t j).share (.wire w) = (F.state Y.b j).share (.wire w)
  pub : ∀ t j, Y.b ≤ t → t ≤ Y.last → (F.state t j).pub = (F.state Y.b j).pub
  part : ∀ j l, (F.state Y.last j).share (.part Y.q l) = (F.state (Y.rs Y.f) j).share (.part Y.q l)
  resh : ∀ s slot j k, s ≤ Y.f → slot ∈ Y.p.slots s →
    (F.state Y.last j).share (.reshared Y.q s slot) k = (F.state (Y.rs s) j).share (.reshared Y.q s slot) k +
      G.scheme.unit.scale ((F.inbox (Y.rs s) j).total .big (.sum ((Y.p.slots s).idxOf slot))) j k
  toss : ∀ s t j, s ≤ Y.f + 1 → Y.tf s < t → t ≤ Y.last →
    (F.state t j).tosses Y.q s = ((G.values j (F.op (Y.tf s)) (F.inbox (Y.tf s) j)).getD · 0)
  published : ∀ s j, s ≤ Y.f → (F.state (Y.rs s + 1) j).published = (F.state (Y.rs s) j).published ++
    (range (Y.p.slots s).length).map fun k => (F.inbox (Y.rs s) j).total .big (.sum k)
  /-- where an entry of a toss was drawn and certified -/
  source : ∀ s k, s ≤ Y.f + 1 → k < Y.p.tossed s → ∃ d c m mono fresh, d + 3 < Y.tk (2 * s) ∧ F.op (d + 1) = .compare ∧
    F.op (d + 3) = .certify c m mono fresh ∧ (Item.stock (Y.taken (.toss Y.q s k)), Subfield.big) ∈ fresh ∧
    Y.taken (.toss Y.q s k) ∈ (F.path.take (d + 1)).flatMap Op.stocked ∧ ∀ j,
      (F.state (d + 3) j).share (.stock (Y.taken (.toss Y.q s k))) = (F.state (d + 1) j).share (.stock (Y.taken (.toss Y.q s k))) ∧
      ∀ t, Y.tk (2 * s) < t → t ≤ Y.tf s → (F.state t j).share (.toss Y.q s k) = (F.state (d + 1) j).share (.stock (Y.taken (.toss Y.q s k)))

/-- What the steps of any path look like. -/
structure Shape (path : List (Op n)) : Prop where
  take : ∀ t l, opAt path t = .take l → ∀ e ∈ l, (∀ id, e.1 ≠ .stock id) ∧ (∀ c, e.1 ≠ .pad c)
  draws : ∀ t, ∀ e ∈ (opAt path t).draws, (∃ w, e.1 = .wire w) ∨ e.2 = .big
  spread : ∀ t o, opAt path t = .spread o → (∃ q p s, o = .toss q p s true) ∨ (∃ q p ps, o = .verify q p ps true) ∨ ∃ x b, o = .opening x b true
  certify : ∀ u c s mono fr, opAt path u = .certify c s mono fr → ∃ t y fresh, ∃ ids : List Nat, u = t + 3 ∧
    opAt path t = .draw (ids.map (fun id => (Item.stock id, Subfield.big)) ++ (.pad c :: (range s).map (Item.gamma c)).map (·, .big)) y ∧
    opAt path (t + 1) = .compare ∧ opAt path (t + 2) = .gamma c s ∧ fr = fresh ++ ids.map (fun id => (Item.stock id, Subfield.big)) ∧
    ∀ e ∈ fresh, ∃ w, e.1 = .wire w
  nodup : ∀ t l, opAt path t = .take l → (l.map (·.2)).Nodup
  apart : ∀ t t' l l', opAt path t = .take l → opAt path t' = .take l' → t ≠ t' → ∀ e ∈ l, ∀ e' ∈ l', e.2 ≠ e'.2
  layer : ∀ t ps k via u, opAt path t = .layer ps k via u → (ps.map (·.name)).Nodup

structure ShapeFacts {G : Committee n} (F : Full G) (C : Choice n) (P : Program) : Prop where
  shape : Shape F.path
  chk : ∀ a, IsChk C F.out.opened a → Chk F.path (posOf C.settings P.inputs a) ∧ Stable F (posOf C.settings P.inputs a)
  verify : ∀ r q p ps b, F.op r = .verify q p ps b → ∃ a, IsChk C F.out.opened a ∧ r = (posOf C.settings P.inputs a).last
  order : ∀ a a', IsChk C F.out.opened a → IsChk C F.out.opened a' → a'.length < a.length →
    (posOf C.settings P.inputs a').last < (posOf C.settings P.inputs a).b
  unique : ∀ a a', IsChk C F.out.opened a → IsChk C F.out.opened a' → a'.length = a.length → a' = a

def ShapeStep : Prop := ∀ n (G : Committee n) (F : Full G) C P D, F.Good C P D → ShapeFacts F C P

def LinkStep : Prop := ∀ n (I : Inst n) shift, I.Shifts shift → ∀ (S : Site) out lead τ v, S.At (I.path out) →
  firstHonest I.corrupt (n - I.G.scheme.d) lead = true → S.Link I out τ (τ ^^^ shift (I.path out) (S.theta (I.path out) lead v)) v

def MeetStep : Prop := ∀ n (I : Inst n) box final, I.Adaptive box final → ∀ (S : Site) τ τ' w,
  Key I.C I.P (I.sim box τ (final τ)) S → S.Link I (I.sim box τ (final τ)).out τ τ' w →
  (∃ a, S.Meet (I.sim box τ (final τ)) (I.sim box τ' (final τ')) a w) ∧ Key I.C I.P (I.sim box τ' (final τ')) S

end Faest.Shamir.Miss
