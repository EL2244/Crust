import Shamir.Protocol.Twin
/-! The offsets that turn the simulator's run into the true one, given the hidden values of the wires. -/
namespace Faest.Shamir.Cpl
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses)
open List (finRange range)
variable {n : Nat} {G : Committee n} (R : Full G) (hw : Wire → K)

/-- The additive shares |v 1^H_i| of v. -/
def spread (v : K) (i : Fin n) : K := sum ((G.scheme.one R.H).scale v i)

/-- Member i at step r, with h added to the values of its sharings. -/
def lift (h : Item → K) (r : Nat) (i : Fin n) : Me G :=
  { R.me r i with share := fun it p => (R.state r i).share it p + (G.scheme.one R.H).scale (h it) i p }

def core (me : Me G) (p : Product) : K := dot (me.operand p p.x) (me.operand p p.y) + sum (me.operand p p.a)
def inn (me : Me G) (q : Nat) (p : Plan) (ps : List Product) (s : Nat) (slot : Nat × Nat) : K :=
  sum fun k => Three.inner (p.sum (me.tosses q) s slot) (me.memory q ps k)

def ofWires : Item → K | .wire w => hw w | _ => 0

def diff (r : Nat) (p : Product) (i : Fin n) : K := core (lift R (ofWires hw) r i) p + core (R.me r i) p

open Classical in
/-- Some step with the property, if there is one. -/
noncomputable def someStep (Q : Nat → Prop) : Option Nat := if h : ∃ r, Q r then some h.choose else none

def IsVerify (path : List (Op n)) (q m : Nat) : Prop := opAt path m = .compare ∧ ∃ p ps b, (opAt path (m + 1)).core = .verify q p ps b
def IsReshare (path : List (Op n)) (q s r : Nat) : Prop := ∃ p ps, opAt path r = .reshare q p ps s
def IsCertify (path : List (Op n)) (c : Tag) (r : Nat) : Prop := ∃ s mono fresh, opAt path (r + 1) = .certify c s mono fresh

def takes : Op n → List (Item × Nat) | .take l => l | _ => []
/-- What a stocked value is used for. -/
def role (path : List (Op n)) (id : Nat) : Option Item := ((path.flatMap takes).find? (·.2 = id)).map (·.1)

open Classical in
/-- The first honest member that accepts all tosses of a check. -/
noncomputable def witness (q : Nat) : Option (Fin n) :=
  (finRange n).find? fun i => decide (R.Honest i ∧ ∀ r p s b, R.op r = .toss q p s b → R.passes r i = true)

/-- The hidden operands of a check. -/
def hiddenMemory (pub : Name → K) (ps : List Product) : Memory
  | .x t => Memory.load ps (fun l => l ⟨hw, pub⟩ + l ⟨fun _ => 0, pub⟩) (.x t)
  | .y t => Memory.load ps (fun l => l ⟨hw, pub⟩ + l ⟨fun _ => 0, pub⟩) (.y t)
  | _ => 0

def partOf (s : Local n G.ν) (l : Nat) : Op n → K
  | .verify q p ps _ =>
    (if l < p.length then p.scale (s.tosses q 0) l else 1).inverse * ((p.revealed (s.tosses q)).getD l fun _ => 0) (hiddenMemory hw s.pub ps)
  | _ => 0

noncomputable def hpart (q l : Nat) : K := match someStep (IsVerify R.path q), witness R q with
  | some m, some i => partOf hw (R.state (m + 1) i) l (R.op (m + 1)).core
  | _, _ => 0

noncomputable def withParts : Item → K | .wire w => hw w | .part q l => hpart R hw q l | _ => 0

noncomputable def rediffAt (r : Nat) (slot : Nat × Nat) (i : Fin n) : K := match R.op r with
  | .reshare q p ps s => if slot ∈ p.slots s then inn (lift R (withParts R hw) r i) q p ps s slot + inn (R.me r i) q p ps s slot else 0
  | _ => 0

noncomputable def rediff (q s : Nat) (slot : Nat × Nat) (i : Fin n) : K :=
  (someStep (IsReshare R.path q s)).elim 0 (rediffAt R hw · slot i)

noncomputable def hrole : Item → K
  | .reshared q s slot => sum (rediff R hw q s slot)
  | it => withParts R hw it

noncomputable def orole (i : Fin n) : Item → K
  | .reshared q s slot => rediff R hw q s slot i
  | it => spread R (withParts R hw it) i

noncomputable def hstock : Item → K
  | .stock id => (role R.path id).elim 0 (hrole R hw)
  | it => hrole R hw it

/-- γ of the first honest member that accepts it in step r. -/
def gammaAt (r : Nat) (c : Tag) : Nat → K :=
  ((finRange n).find? fun i => !R.corrupt i && R.passes r i).elim (fun _ => 0) fun i => (R.state (r + 1) i).gamma c

noncomputable def hpadAt (r : Nat) : K := match R.op (r + 1) with
  | .certify c s mono fresh => combination s mono (gammaAt R r c) fresh (hstock R hw)
  | _ => 0

noncomputable def hpad (c : Tag) : K := (someStep (IsCertify R.path c)).elim 0 (hpadAt R hw)

noncomputable def hall : Item → K | .pad c => hpad R hw c | it => hstock R hw it

noncomputable def oall (i : Fin n) : Item → K
  | .stock id => (role R.path id).elim 0 (orole R hw i)
  | it => spread R (hall R hw it) i

noncomputable def theta (x : Party → Nat → Bool) : Offsets n where
  o r t i := match R.op r with
    | .layer ps .. => (ordinary ps)[t]?.elim 0 (diff R hw r · i)
    | .draw l _ => l[t]?.elim 0 fun e => e.2.proj (oall R hw i e.1)
    | _ => 0
  z r t i := (R.op r).products[t]?.elim 0 fun p => if p.masked then diff R hw r p i + spread R (hw (.mask p.name)) i else 0
  x := x

def outWire (p : Product) : Wire := if p.masked then .mask p.name else .result p.name

def base (x : Party → Nat → Bool) (c : Nat → Bool) : Wire → K
  | .input a b => .ofBool (x a b)
  | .coin j => .ofBool (c j)
  | _ => 0

structure Solves (x : Party → Nat → Bool) (c : Nat → Bool) : Prop where
  made : ∀ r p, p ∈ (R.op r).products → hw (outWire p) = sum (diff R hw r p)
  rest : ∀ w, (∀ r p, p ∈ (R.op r).products → w ≠ outWire p) → hw w = base x c w

structure HidFacts (θ : Offsets n) (C : Choice n) (P : Program) : Prop where
  wire : ∀ a b r w, Three.follow C.listing R.out.opened = a ++ b → (C.settings.path P.inputs a).length ≤ r → Defined P.inputs a w →
    θ.hid R.path r (.wire w) = hw w
  drawn : ∀ b l u e r, R.op b = .draw l u → e ∈ l → b < r → θ.hid R.path r e.1 = hall R hw e.1
  taken : ∀ b l it id r, R.op b = .take l → (it, id) ∈ l → b < r → θ.hid R.path r it = hrole R hw it
  plus : ∀ b l q s slot id r i, R.op b = .take l → (Item.reshared q s slot, id) ∈ l → b < r →
    θ.hidPlus R.path r (.reshared q s slot) i = rediff R hw q s slot i

def Item.IsRole : Item → Prop | .toss .. | .reshared .. | .part .. => True | _ => False

/-- Step r belongs to the check that follows the instructions a. -/
structure InCheck (C : Choice n) (P : Program) (a : List Instr) (r q : Nat) (p : Plan) (ps : List Product) : Prop where
  branch : ∃ b, Three.follow C.listing R.out.opened = a ++ .check :: b
  le : (C.settings.path P.inputs a).length ≤ r
  plan : p.Valid ps
  ps : ps = unchecked a

def Taken (r : Nat) (it : Item) : Prop := ∃ t l id, t < r ∧ R.op t = .take l ∧ (it, id) ∈ l

/-- The facts about a path that this part of the proof uses. -/
structure Shape (C : Choice n) (P : Program) : Prop where
  draw : ∀ r l u e, R.op r = .draw l u → e ∈ l → (∃ j, l = [(.wire (.coin j), .F2)]) ∨ (∃ m A, l = [(.wire (.mask m), A)]) ∨
    e.2 = .big ∧ ((∃ id, e.1 = .stock id) ∨ (∃ c, e.1 = .pad c) ∨ ∃ c k, e.1 = .gamma c k)
  certify : ∀ r c s mono fresh, R.op r = .certify c s mono fresh → ∃ b l u, r = b + 3 ∧ R.op b = .draw l u ∧ R.op (b + 2) = .gamma c s ∧
    (Item.pad c, Subfield.big) ∈ l ∧ ∀ e ∈ fresh, (e ∈ l ∧ ∃ id, e.1 = .stock id) ∨
      ∃ w a a', e.1 = .wire w ∧ Three.follow C.listing R.out.opened = a ++ a' ∧ (C.settings.path P.inputs a).length ≤ r ∧ Defined P.inputs a w
  certifyUnique : ∀ c r r', IsCertify R.path c r → IsCertify R.path c r' → r = r'
  gamma : ∀ r c s, R.op r = .gamma c s → ∃ b l u, b < r ∧ R.op b = .draw l u ∧ ∀ k, k < s → (Item.gamma c k, Subfield.big) ∈ l
  toss : ∀ r q p s b, (R.op r).core = .toss q p s b → ∀ k, k < p.tossed s → Taken R r (.toss q s k)
  reshare : ∀ r q p ps s, R.op r = .reshare q p ps s → s ≤ p.folds.length ∧ (∃ a, InCheck R C P a r q p ps) ∧
    (∀ slot ∈ p.slots s, Taken R r (.reshared q s slot)) ∧ (s = p.folds.length → ∀ l, l < 2 * p.length → Taken R r (.part q l))
  reshareUnique : ∀ q s r r', IsReshare R.path q s r → IsReshare R.path q s r' → r = r'
  verify : ∀ r q p ps b, (R.op r).core = .verify q p ps b → (∃ a, InCheck R C P a r q p ps) ∧ (∀ l, l < 2 * p.length → Taken R r (.part q l)) ∧
    ∃ m, R.op m = .compare ∧ (R.op (m + 1)).core = .verify q p ps b ∧ (r = m + 1 ∨ r = m + 2 ∧ ∃ o, R.op (m + 1) = .spread o) ∧
      (∀ t p' s b', R.op t = .toss q p' s b' → t < m) ∧ ∃ t b', R.op t = .toss q p 0 b'
  verifyUnique : ∀ q m m', IsVerify R.path q m → IsVerify R.path q m' → m = m'
  take : ∀ t l, R.op t = .take l → (l.map (·.1)).Nodup ∧ ∀ e ∈ l, Item.IsRole e.1
  takeUnique : ∀ t t' l l' it id id', R.op t = .take l → R.op t' = .take l' → (it, id) ∈ l → (it, id') ∈ l' → t = t'

def ShapeStep : Prop := ∀ n (G : Committee n) (R : Full G) C P D, R.Good C P D → Shape R C P

def SolveStep : Prop := ∀ n (G : Committee n) (R : Full G) C P D x c, R.Good C P D →
  (∃ hw, Solves R hw x c) ∧ ∀ hw hw', Solves R hw x c → Solves R hw' x c → hw = hw'

def FitStep : Prop := ∀ n (G : Committee n) (R : Full G) C P D hw x c, R.Good C P D → Solves R hw x c →
  (∀ a b, x a b = true → b < P.inputs a ∧ R.Honest (G.roles.owner a b)) → (theta R hw x).Fits R P

def HidStep : Prop := ∀ n (G : Committee n) (R : Full G) C P D hw x c, R.Good C P D → Solves R hw x c → HidFacts R hw (theta R hw x) C P

def QuietStep : Prop := ∀ n (G : Committee n) (F E : Full G) C P D hw x c, E.Good C P D → Solves E hw x c →
  HidFacts E hw (theta E hw x) C P → Shifted F E (theta E hw x) → ∀ r, Quiet F E (theta E hw x) r

def BalanceStep : Prop := ∀ n (G : Committee n) (F E : Full G) C P D hw x c, E.Good C P D → Solves E hw x c →
  HidFacts E hw (theta E hw x) C P → Shifted F E (theta E hw x) → (∀ r, Quiet F E (theta E hw x) r) → Balanced F E (theta E hw x)

/-- The same offsets are found from the other run. -/
def MirrorStep : Prop := ∀ n (G : Committee n) (F E : Full G) C P D hw x c, E.Good C P D → Solves E hw x c →
  HidFacts E hw (theta E hw x) C P → Shifted F E (theta E hw x) → (∀ r, Quiet F E (theta E hw x) r) →
  Solves F hw x c ∧ theta F hw x = theta E hw x

end Faest.Shamir.Cpl
