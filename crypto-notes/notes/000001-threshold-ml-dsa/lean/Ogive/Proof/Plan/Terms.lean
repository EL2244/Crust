import Common.Hops.Main
/-! # Terms: cells whose inputs hold hidden values

A *handle* names a cell of the oracles by a term. Its point is built from the values of the handles that it needs, and a handle that needs none names a fixed
cell, such as a keyed one. In the *plain* world the value of a handle is the oracle at its point. In the *late* world a handle that is marked own reads a cell of its own,
and the public oracle takes this value at its point when the caller unlocks it. A call *hits* if it meets the point of a shut handle, or if a test passes. The worlds are equal
until a hit. The box keeps a *charge*, which adds a price for each pair of points that a call could make equal, and for each test. A price is 1 / n if n moves of the hidden values
keep all that has shown and at most one of them meets the event. A call also hits if it reads a new cell whose *mark*, such as a digest, is that of an earlier cell
or a noted value, and the charge adds the largest mass of a mark for each earlier call. A call that reads a handle before it is made costs ⊤. After a hit the charge stands still. -/
noncomputable section
namespace Ogive
open Classical Function Common Common.Hop
open scoped ENNReal

/-- The oracles W on points Z, handles H with values V, looks L with answers Y, and tests T. -/
structure Terms where
  (Z : Type) (W : Z → Type) (ν : (z : Z) → PMF (W z)) (H : Type) (V : H → Type) (μ : (h : H) → PMF (V h))
  (own : H → Bool) (rank : H → ℕ) (needs : H → List H) (point : H → ((h : H) → V h) → Z)
  (L : Type) (Y : L → Type) (reads : L → List H) (view : (b : L) → ((h : H) → V h) → Y b)
  (T : Type) (uses : T → List H) (holds : T → ((h : H) → V h) → Prop)
  (D : Type) (mark : (z : Z) → W z → Option D) (stamp : (h : H) → V h → Option D)
  countable : ∀ z, Countable (W z)
  rank_lt : ∀ h, ∀ d ∈ needs h, rank d < rank h
  same : ∀ h a, W (point h a) = V h
  law : ∀ h a, HEq (ν (point h a)) (μ h)
  mark_point : ∀ h a y, mark (point h a) y = stamp h (cast (same h a) y)
  point_local : ∀ h a a', (∀ d ∈ needs h, a d = a' d) → point h a = point h a'
  view_local : ∀ b a a', (∀ d ∈ reads b, a d = a' d) → view b a = view b a'
  holds_local : ∀ t a a', (∀ d ∈ uses t, a d = a' d) → holds t a → holds t a'
namespace Terms
variable (𝒯 : Terms)
/-- A value for each handle. -/
abbrev Vals := (h : 𝒯.H) → 𝒯.V h

/-! ## Prices -/
/-- What has shown: the answer to a look, the point of a handle, or its value. -/
inductive Fact | seen (b : 𝒯.L) (y : 𝒯.Y b) | at (h : 𝒯.H) (z : 𝒯.Z) | has (h : 𝒯.H) (v : 𝒯.V h)
/-- A move permutes the values of each handle. -/
abbrev Move := (h : 𝒯.H) → Equiv.Perm (𝒯.V h)
variable {𝒯}
def Fact.Holds (a : 𝒯.Vals) : 𝒯.Fact → Prop | seen b y => 𝒯.view b a = y | .at h z => 𝒯.point h a = z | has h v => a h = v
def Move.act (e : 𝒯.Move) (a : 𝒯.Vals) : 𝒯.Vals := fun h => e h (a h)
/-- The move keeps the laws and the facts. -/
def Move.Keeps (e : 𝒯.Move) (facts : List 𝒯.Fact) : Prop :=
  (∀ h v, 𝒯.μ h (e h v) = 𝒯.μ h v) ∧ ∀ φ ∈ facts, ∀ a, φ.Holds (e.act a) ↔ φ.Holds a
/-- Among n moves that keep the facts, at most one meets E from values that fit the facts. -/
def Cheap (facts : List 𝒯.Fact) (E : 𝒯.Vals → Prop) (n : ℕ) : Prop := ∃ e : Fin n → 𝒯.Move, (∀ δ, (e δ).Keeps facts) ∧
  ∀ a, (∀ φ ∈ facts, φ.Holds a) → ∀ δ δ', E ((e δ).act a) → E ((e δ').act a) → δ = δ'
def price (facts : List 𝒯.Fact) (E : 𝒯.Vals → Prop) : ℝ≥0∞ := ⨅ (n : ℕ) (_ : Cheap facts E n), (n : ℝ≥0∞)⁻¹

/-! ## Calls and states -/
variable (𝒯) in
/-- ask calls the public oracle. make names a handle that stays shut, and bind one whose point is public and that is not own. unlock opens the shut handles in a
set. get and look show values. test compares with a value that has not shown. note names a value that no new cell should have as its mark. -/
inductive Call
  | ask (z : 𝒯.Z) | make (h : 𝒯.H) | bind (h : 𝒯.H) | unlock (P : 𝒯.H → Prop) | get (h : 𝒯.H) | look (b : 𝒯.L) | test (t : 𝒯.T) | note (d : 𝒯.D)
abbrev Call.Reply : 𝒯.Call → Type
  | ask z => 𝒯.W z | make _ | bind _ | unlock _ | note _ => Unit | get h => 𝒯.V h | look b => 𝒯.Y b | test _ => Bool
variable (𝒯) in
/-- The handles that are made and those that are shut, the values written at unlocked points, the public calls, the tests, the marks of public answers, the noted values, the facts,
the charge, and whether a call has hit. -/
structure State where
  (made shut : List 𝒯.H) (written : Tab 𝒯.W) (asked : List 𝒯.Z) (tried : List 𝒯.T) (heard noted : List 𝒯.D) (facts : List 𝒯.Fact)
  (charge : ℝ≥0∞) (hit : Prop)
def State.start : 𝒯.State := ⟨[], [], fun _ => none, [], [], [], [], [], 0, False⟩
/-- The largest mass of a mark. -/
def peak {β : Type} (p : PMF β) (m : β → Option 𝒯.D) : ℝ≥0∞ := ⨆ d, p.toOuterMeasure {y | m y = some d}
variable (s : 𝒯.State) (a : 𝒯.Vals)
def State.fee (l : List 𝒯.H) : ℝ≥0∞ := if ∀ d ∈ l, d ∈ s.made then 0 else ⊤
/-- The handles whose points a bound handle must not meet. -/
def State.guarded : List 𝒯.H := s.made.filter fun h => h ∈ s.shut ∨ 𝒯.own h
def State.count : ℕ := s.asked.length + s.made.length + s.noted.length
/-- The prices of points and tests. -/
def State.prices : 𝒯.Call → ℝ≥0∞
  | .ask z => (s.shut.map fun h => price s.facts (𝒯.point h · = z)).sum
  | .make h => if h ∈ s.made then 0 else s.fee (𝒯.needs h) + (s.asked.map fun z => price s.facts (𝒯.point h · = z)).sum +
      (s.made.map fun h' => price s.facts fun a => 𝒯.point h a = 𝒯.point h' a).sum
  | .bind h => if h ∈ s.made then 0 else if 𝒯.own h then ⊤ else
      s.fee (𝒯.needs h) + (s.guarded.map fun h' => price s.facts fun a => 𝒯.point h a = 𝒯.point h' a).sum
  | .unlock _ | .note _ => 0
  | .get h => s.fee [h]
  | .look b => s.fee (𝒯.reads b)
  | .test t => s.fee (𝒯.uses t) + price s.facts (𝒯.holds t)
/-- The price of marks. -/
def State.risk : 𝒯.Call → ℝ≥0∞
  | .ask z => peak (𝒯.ν z) (𝒯.mark z) * s.count
  | .make h | .bind h => if h ∈ s.made then 0 else peak (𝒯.μ h) (𝒯.stamp h) * s.count
  | _ => 0
/-- What a call adds to the charge. -/
def State.cost (x : 𝒯.Call) : ℝ≥0∞ := s.prices x + s.risk x
/-- The call meets a hidden point or value, where a holds the values. -/
def State.Meets : 𝒯.Call → Prop
  | .ask z => ∃ h ∈ s.shut, 𝒯.point h a = z
  | .make h => h ∉ s.made ∧ (𝒯.point h a ∈ s.asked ∨ ∃ h' ∈ s.made, 𝒯.point h a = 𝒯.point h' a)
  | .bind h => h ∉ s.made ∧ ∃ h' ∈ s.guarded, 𝒯.point h a = 𝒯.point h' a
  | .test t => 𝒯.holds t a
  | _ => False
/-- No call has read the cell at z. -/
def State.Fresh (z : 𝒯.Z) : Prop := z ∉ s.asked ∧ ∀ h ∈ s.made, 𝒯.point h a ≠ z
def State.marks : List 𝒯.D := s.heard ++ s.noted ++ s.made.filterMap fun h => 𝒯.stamp h (a h)
/-- The call reads a new cell with an old mark. -/
def State.Clash : (x : 𝒯.Call) → x.Reply → Prop
  | .ask z, y => s.Fresh a z ∧ ∃ d ∈ 𝒯.mark z y, d ∈ s.marks a
  | .make h, _ | .bind h, _ => h ∉ s.made ∧ s.Fresh a (𝒯.point h a) ∧ ∃ d ∈ 𝒯.stamp h (a h), d ∈ s.marks a
  | _, _ => False
/-- Writes the values of handles at their points. -/
def write (T : Tab 𝒯.W) (l : List 𝒯.H) : Tab 𝒯.W := l.foldr (fun h T => update T (𝒯.point h a) (some (cast (𝒯.same h a).symm (a h)))) T
/-- The next state, but for the charge and the flag. -/
def State.note : (x : 𝒯.Call) → x.Reply → 𝒯.State
  | .ask z, y => { s with asked := z :: s.asked, heard := (𝒯.mark z y).toList ++ s.heard }
  | .make h, _ => if h ∈ s.made then s else { s with made := h :: s.made, shut := h :: s.shut }
  | .bind h, _ => if h ∈ s.made then s else { s with made := h :: s.made, facts := .has h (a h) :: .at h (𝒯.point h a) :: s.facts }
  | .unlock P, _ => { s with
      shut := s.shut.filter (¬ P ·), written := write a s.written (s.shut.filter fun h => P h ∧ 𝒯.own h)
      facts := (s.shut.filter P).map (fun h => .has h (a h)) ++ (s.shut.filter P).map (fun h => .at h (𝒯.point h a)) ++ s.facts }
  | .get h, _ => { s with facts := .has h (a h) :: s.facts }
  | .look b, _ => { s with facts := .seen b (𝒯.view b a) :: s.facts }
  | .test t, _ => { s with tried := t :: s.tried }
  | .note d, _ => { s with noted := d :: s.noted }
/-- The state after the call x with the answer y. -/
def State.next (x : 𝒯.Call) (y : x.Reply) : 𝒯.State :=
  { s.note a x y with charge := if s.hit then s.charge else s.charge + s.cost x, hit := s.hit ∨ s.Meets a x ∨ s.Clash a x y }
/-- The answer, where T holds the values that were written. -/
def reply (T : Tab 𝒯.W) : (x : 𝒯.Call) → Prog 𝒯.Z 𝒯.W x.Reply
  | .ask z => (T z).elim (call z) pure
  | .make _ | .bind _ | .unlock _ | .note _ => pure ()
  | .get h => pure (a h) | .look b => pure (𝒯.view b a) | .test t => pure (decide (𝒯.holds t a))
/-- The handles that a call names. -/
def Call.names : 𝒯.Call → List 𝒯.H
  | .ask _ | .unlock _ | .note _ => [] | .make h | .bind h => h :: 𝒯.needs h | .get h => [h] | .look b => 𝒯.reads b | .test t => 𝒯.uses t

/-! ## The worlds -/
variable (𝒯) in
def blank : 𝒯.Vals := fun h => (𝒯.μ h).support_nonempty.choose
section
variable {Q : Type} {R : Q → Type}
/-- Reads the values of the listed handles by r. -/
def values (r : (h : 𝒯.H) → Prog Q R (𝒯.V h)) : List 𝒯.H → Prog Q R 𝒯.Vals
  | [] => pure 𝒯.blank
  | h :: l => do let v ← r h; (update · h v) <$> values r l
/-- The value of a handle, to the depth n. pub calls the public oracle, and mine reads a cell of its own where a handle has one. -/
def worth (pub : (z : 𝒯.Z) → Prog Q R (𝒯.W z)) (mine : (h : 𝒯.H) → Option (Prog Q R (𝒯.V h))) : ℕ → (h : 𝒯.H) → Prog Q R (𝒯.V h)
  | 0, h => pure (𝒯.blank h)
  | n + 1, h => (mine h).getD do let a ← values (worth pub mine n) (𝒯.needs h); cast (𝒯.same h a) <$> pub (𝒯.point h a)
end
variable (𝒯) in
/-- **The plain world,** on the public oracles alone. -/
def plain : Game Unit (Call.Reply (𝒯 := 𝒯)) Bool := box 𝒯.ν () (fun x u => do
  (·, u) <$> reply (← values (fun h => worth call (fun _ => none) (𝒯.rank h + 1) h) x.names) (fun _ => none) x) fun _ => True
variable (𝒯) in
/-- Code on the public oracles and the cells of handles. -/
abbrev Code := Prog (𝒯.Z ⊕ 𝒯.H) (Two 𝒯.W 𝒯.V)
def pub (z : 𝒯.Z) : 𝒯.Code (𝒯.W z) := call (R := Two 𝒯.W 𝒯.V) (.inl z)
def cell (h : 𝒯.H) : 𝒯.Code (𝒯.V h) := call (R := Two 𝒯.W 𝒯.V) (.inr h)
/-- The host with its books. If late is false, no handle reads a cell of its own. -/
def host (late : Bool) (x : 𝒯.Call) (s : 𝒯.State) : 𝒯.Code (x.Reply × 𝒯.State) := do
  let a ← values (fun h => worth pub (fun h => if late ∧ 𝒯.own h then some (cell h) else none) (𝒯.rank h + 1) h)
    (x.names ++ (s.made ++ s.shut).flatMap fun h => h :: 𝒯.needs h)
  (fun y => (y, s.next a x y)) <$> (reply a (if late then s.written else fun _ => none) x).via pub
variable (𝒯) in
/-- The verdict fin reads the caller's result and the last state. -/
def game (late : Bool) (fin : Bool → 𝒯.State → Prop) : Game Unit (Call.Reply (𝒯 := 𝒯)) Bool :=
  .on (laws 𝒯.ν 𝒯.μ) (pure ((), .start)) (host late) fun b s => pure (decide (fin b s))
end Terms

/-- **Hidden inputs.** From the plain world to the late one, back at a price, and back at no price if no call has hit. -/
def HidesTerms : Prop := ∀ (𝒯 : Terms) (B : Caller (Terms.Call.Reply (𝒯 := 𝒯))) (Φ : ℝ), 0 ≤ Φ →
  𝒯.plain.chance B ≤ (𝒯.game true fun b s => b ∧ ¬ s.hit ∨ .ofReal Φ < s.charge).chance B + Φ ∧
  (𝒯.game true fun b s => b ∧ s.charge ≤ .ofReal Φ).chance B ≤ 𝒯.plain.chance B + Φ ∧
  (𝒯.game true fun b s => b ∧ ¬ s.hit ∧ s.charge ≠ ⊤).chance B ≤ 𝒯.plain.chance B

/-! ## Cells read through a map -/
namespace Shifts
variable {C : Type} {V : C → Type} (ν : (c : C) → PMF (V c))
/-- A read of the cell c, with a map that keeps its law. -/
structure Call where (c : C) (φ : V c → V c) (keeps : (ν c).map φ = ν c)
/-- If shift holds, each read of a cell gives its value under the map that came with the first read. -/
def game (shift : Bool) : Game Unit (fun x : Call ν => V x.c) Bool := box ν (fun _ => none : (c : C) → Option (V c → V c))
  (fun x s => let φ := (s x.c).getD x.φ; (fun v => (if shift then φ v else v, update s x.c (some φ))) <$> call x.c) fun _ => True
end Shifts
def ShiftsCells : Prop := ∀ (C : Type) (V : C → Type) (ν : (c : C) → PMF (V c)) (B : Caller fun x : Shifts.Call ν => V x.c),
  (Shifts.game ν false).chance B = (Shifts.game ν true).chance B
end Ogive
