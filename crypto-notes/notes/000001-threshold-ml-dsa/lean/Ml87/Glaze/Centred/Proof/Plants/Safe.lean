import Ml87.Glaze.Centred.Proof.Keys.Algebra
import Ml87.Glaze.Centred.Statement.Keys
import Ml87.Glaze.Centred.Proof.Plants.Ends
-- A copy of `Glaze.Centred.Proof.Plants.Safe` at the constants of ML-DSA-87.
/-! # The safe: keys, seeds and roots of the first rounds

The safe holds the table of the oracles of key generation, and for each honest run, named by its party and its first digest, the capsules and seeds. Its calls are the parts of rounds 1 to 3 that
read them, and reads at the root of a group. Levels: 0 is the parties' code on one table. At 1 the points under a key between honest parties lie apart and hold no key. At 2 a test under such a key passes
only on what the other end sent, and at 3 it compares the inputs of two roots. At 4 the seeds of sets around `C` are gone, and roots that hash one lie apart under a name. At 5 these roots are gone too. -/
noncomputable section
namespace Glaze.Game.Generated.Plants
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {ρ : Row} {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α : Type}

/-! ## Points -/
abbrev Sum32 := Common.Vec 7 (ZMod (2 ^ 32)) × Common.Vec 8 (ZMod (2 ^ 32))
/-- What is read at the root of a group. -/
inductive Use (ρ : Row)
  | piece (salt : Dig) (U : PieceSet ρ) | noise (salt : Dig) (G : Finset (Party ρ)) | mask (salt : Dig) (G : Finset (Party ρ))
  | agree (salt : Dig) (i j : Party ρ) (sum : Sum32) | pair (kid : Dig) (G : Finset (Party ρ))
abbrev Use.Ans : Use ρ → Type | piece .. | noise .. => Pair | mask .. => Residue | agree .. | pair .. => B32
def Use.group : Use ρ → Finset (Party ρ) | piece _ U => U.1ᶜ | noise _ G | mask _ G | pair _ G => G | agree _ i j _ => {i, j}
/-- The read at the root `x`. -/
def Use.read {β : Type → Type _} (rd : (z : Ora₅ π ρ) → β z.Ans) (x : Dig) : (u : Use ρ) → β u.Ans
  | piece s U => rd (.piece s U x) | noise s G => rd (.noise s G x) | mask s G => rd (.mask s G x)
  | agree s i j y => rd (.agree s i j x y) | pair k G => rd (.pair k G x)
/-- The input of a root, where each seed of a set around `C` that came from its dealer gives way to the first digest of the dealer's run. -/
abbrev Name (ρ : Row) := Dig × Finset (Party ρ) × SeedList ρ × (PieceSet ρ → Option Dig)
def Name.Hidden (x : Name ρ) : Prop := ∃ U, x.2.2.2 U ≠ none
/-- The points under the key of a link. -/
inductive Locked (Γ : Setting) (R₀ : ℕ)
  | pad (i j : Party Γ.ρ) (cm : Dig) (x : Link Γ R₀) | tag (i j : Party Γ.ρ) (cm : Dig) (x : Link Γ R₀) (box : Box Γ.ρ)
  | same (sid : Dig) (i j : Party Γ.ρ) (x : Link Γ R₀) (root : Dig)
abbrev Locked.Ans : Locked Γ R₀ → Type | pad .. => Box Γ.ρ | tag .. | same .. => B32
/-- Public points, points under keys, roots under names, and cells at such roots. -/
inductive Low (π : Primitives) (Γ : Setting) (R₀ : ℕ) | pub (z : Ora₅ π Γ.ρ) | lock (c : Locked Γ R₀) | root (x : Name Γ.ρ) | cell (sid : Dig) (u : Use Γ.ρ)
abbrev Low.Ans : Low π Γ R₀ → Type | pub z => z.Ans | lock c => c.Ans | root _ => Dig | cell _ u => u.Ans
def Low.law : (y : Low π Γ R₀) → PMF y.Ans
  | pub z => z.law | lock (.pad ..) | lock (.tag ..) | lock (.same ..) | root _ => Common.unif _ | cell _ u => u.read (π := π) Ora₅.law 0
abbrev OnLow (π : Primitives) (Γ : Setting) (R₀ : ℕ) := Prog (Low π Γ R₀) Low.Ans
def low (y : Low π Γ R₀) : OnLow π Γ R₀ y.Ans := call y

/-! ## Calls and state -/
inductive Chan (π : Primitives) (Γ : Setting)
  | pub (z : Ora₅ π Γ.ρ) | peek | put (n : ℕ) (w : Tab (Ora₅.Ans (π := π) (ρ := Γ.ρ)))
  | deal (i : Party Γ.ρ) (cm : Dig) (count : ℕ) (keys : Listed Γ π) | take (i : Party Γ.ρ) (cm : Dig) (cms : Party Γ.ρ → Dig) (parcels : Party Γ.ρ → Parcel π Γ.ρ)
  | greet (i : Party Γ.ρ) (cm sid : Dig) | meet (i : Party Γ.ρ) (cm : Dig) (same : Party Γ.ρ → B32)
  | root (i : Party Γ.ρ) (cm : Dig) (G : Finset (Party Γ.ρ)) | use (i : Party Γ.ρ) (cm : Dig) (u : Use Γ.ρ)
abbrev Chan.Ans : Chan π Γ → Type
  | pub z => z.Ans | peek => Tab (Ora₅.Ans (π := π) (ρ := Γ.ρ)) | put .. => Unit | deal .. => Party Γ.ρ → Option (Parcel π Γ.ρ) | take .. | meet .. => Prop
  | greet .. => Party Γ.ρ → B32 | root .. => Dig | use _ _ u => u.Ans
/-- The points that a call can add to the table. -/
def Chan.cost : Chan π Γ → ℕ | pub _ | root .. => 1 | peek => 0 | put n _ => n | use .. => 2 | _ => 2 * Γ.ρ.N
/-- A run in the safe. Stages: 1 dealt, 2 took its parcels, 3 sent its values under same, 4 passed the test of them, 5 failed a test. A capsule between honest parties is kept with the key 0. -/
structure Sec (π : Primitives) (ρ : Row) where
  (stage : ℕ := 0) (sent got : Party ρ → Option (Capsule π) := fun _ => none) (seeds : SeedList ρ := fun _ => none)
  (origin : PieceSet ρ → Option Dig := fun _ => none) (sid : Option Dig := none)
def Sec.name (s : Sec π ρ) (sid : Dig) (G : Finset (Party ρ)) : Name ρ :=
  (sid, G, fun U => if Disjoint U.1 G ∧ s.origin U = none then s.seeds U else none, fun U => if Disjoint U.1 G then s.origin U else none)
/-- The runs, the run of a party on a name, the parcels between honest parties, and the values that went out under same and a key between honest parties. -/
structure Notes (π : Primitives) (ρ : Row) where
  (sec : Party ρ × Dig → Sec π ρ := fun _ => {}) (owner : Dig × Party ρ → Option Dig := fun _ => none)
  (mail : Party ρ × Dig × Party ρ → Option (π.kem.CT × Box ρ × B32) := fun _ => none) (said : Dig × Party ρ × Party ρ → Option B32 := fun _ => none)
abbrev Safe (π : Primitives) (Γ : Setting) (R₀ : ℕ) := Notes π Γ.ρ × Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))
variable (C : Finset (Party Γ.ρ))
/-- The call comes in order. -/
def Notes.Open (b : Notes π Γ.ρ) (R₀ : ℕ) : Chan π Γ → Prop
  | .pub _ | .peek => True
  | .put n w => w.size ≤ n ∧ ∀ z, w z ≠ none → (z matches .coin .. | .toss .. | .matrix _ | .piece .. | .noise .. | .commit .. | .pair ..)
  | .deal i cm count _ => i ∉ C ∧ (b.sec (i, cm)).stage = 0 ∧ count < R₀
  | .take i cm cms _ => i ∉ C ∧ (b.sec (i, cm)).stage = 1 ∧ cms i = cm
  | .greet i cm sid => i ∉ C ∧ (b.sec (i, cm)).stage = 2 ∧ b.owner (sid, i) = none
  | .meet i cm _ => i ∉ C ∧ (b.sec (i, cm)).stage = 3
  | .root i cm G => i ∉ C ∧ (b.sec (i, cm)).sid ≠ none ∧ ¬ Disjoint G C
  | .use i cm u => i ∉ C ∧ (b.sec (i, cm)).stage = 4 ∧ i ∈ u.group ∧ Disjoint u.group C ∧ #u.group ≤ Γ.ρ.m

/-! ## The code -/
variable (k : ℕ) (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32)
/-- The first link between honest parties that carries the ciphertext `c` to `l`. -/
def linkOf (l : Party Γ.ρ) (c : π.kem.CT) : Option (Link Γ R₀) :=
  if l ∈ C then none else univ.toList.find? fun x : Link Γ R₀ => x.2.1 ∉ C ∧ x.2.1 ≠ l ∧ x.2.2 = l ∧ (z.link x).1 = c
def padAt (i j : Party Γ.ρ) (cm : Dig) (e : Capsule π) : OnLow π Γ R₀ (Box Γ.ρ) := (linkOf C z j e.1).elim (low (.pub (.pad i j cm e))) fun x =>
  if k = 0 then low (.pub (.pad i j cm (e.1, u x))) else low (.lock (.pad i j cm x))
def tagAt (i j : Party Γ.ρ) (cm : Dig) (e : Capsule π) (box : Box Γ.ρ) : OnLow π Γ R₀ B32 := (linkOf C z j e.1).elim (low (.pub (.tag i j cm e box))) fun x =>
  if k = 0 then low (.pub (.tag i j cm (e.1, u x) box)) else low (.lock (.tag i j cm x box))
def sameAt (sid : Dig) (i j : Party Γ.ρ) (e : Capsule π) (root : Dig) : OnLow π Γ R₀ B32 := (linkOf C z i e.1).elim (low (.pub (.same sid i j e root))) fun x =>
  if k = 0 then low (.pub (.same sid i j (e.1, u x) root)) else low (.lock (.same sid i j x root))
def rootAt (s : Sec π Γ.ρ) (sid : Dig) (G : Finset (Party Γ.ρ)) : OnLow π Γ R₀ Dig :=
  if 4 ≤ k ∧ (s.name sid G).Hidden then (if k = 4 then low (.root (s.name sid G)) else pure 0) else low (.pub (.root sid G (among s.seeds G)))
/-- One value for each other party. -/
def beside (i : Party Γ.ρ) {β : Type} (d : β) (f : Party Γ.ρ → OnLow π Γ R₀ β) : OnLow π Γ R₀ (Party Γ.ρ → β) := forMembers (univ.erase i) d f
def dealing (i : Party Γ.ρ) (cm : Dig) (count : ℕ) (keys : Listed Γ π) (b : Notes π Γ.ρ) : OnLow π Γ R₀ ((Party Γ.ρ → Option (Parcel π Γ.ρ)) × Notes π Γ.ρ) := do
  let s₀ ← sample (Common.unif (Box Γ.ρ)); let s : Box Γ.ρ := fun U => if 4 ≤ k ∧ C ⊆ U.1 then 0 else s₀ U
  let e ← beside i none fun j => do
    let e : Capsule π ← if h : j ∉ C ∧ count < R₀ then pure ((z.link (⟨count, h.2⟩, i, j)).1, 0) else closed (π.kem.encaps (keys j).2)
    let box := Box.only i j (s + (← if 2 ≤ k ∧ j ∉ C then sample (Common.unif _) else padAt C k z u i j cm e))
    pure (some (e, (⟨e.1, box, ← if 2 ≤ k ∧ j ∉ C then sample (Common.unif _) else tagAt C k z u i j cm e box⟩ : Parcel π Γ.ρ)))
  pure (fun j => (e j).map (·.2), { b with
    sec := update b.sec (i, cm) {
      stage := 1, sent j := (e j).map (·.1), seeds U := if Deals i U then some (s U) else none, origin U := if C ⊆ U.1 ∧ Deals i U then some cm else none }
    mail y := if y.1 = i ∧ y.2.1 = cm ∧ y.2.2 ∉ C then (e y.2.2).map fun p => (p.2.ct, p.2.box, p.2.tag) else b.mail y })
def taking (i : Party Γ.ρ) (cm : Dig) (cms : Party Γ.ρ → Dig) (parcels : Party Γ.ρ → Parcel π Γ.ρ) (b : Notes π Γ.ρ) : OnLow π Γ R₀ (Prop × Notes π Γ.ρ) := do
  let got ← beside i none fun j => do
    let p := parcels j; let box := Box.only j i p.box; let x := linkOf C z i p.ct
    let e : Capsule π := (p.ct, if x = none then π.opens (z.kem i).2 p.ct else 0)
    if 2 ≤ k ∧ x ≠ none then
      pure (if b.mail (j, cms j, i) = some (p.ct, box, p.tag) then some (e, fun U => ((b.sec (j, cms j)).seeds U).getD 0) else none)
    else if p.tag = (← tagAt C k z u j i (cms j) e box) then (fun pad => some (e, box - pad)) <$> padAt C k z u j i (cms j) e else pure none
  let s := b.sec (i, cm); let dealer (U : PieceSet Γ.ρ) := anyOf (Deals · U)
  pure (∀ j ≠ i, got j ≠ none, { b with sec := update b.sec (i, cm) (if ∀ j ≠ i, got j ≠ none then { s with
    stage := 2, got j := (got j).map (·.1), seeds U := if i ∈ U.1 then none else s.seeds U <|> (dealer U).bind fun j => (got j).map (·.2 U)
    origin U := if i ∈ U.1 then none else s.origin U <|> (dealer U).bind fun j =>
      if C ⊆ U.1 ∧ j ≠ i ∧ linkOf C z i (parcels j).ct ≠ none then some (cms j) else none } else { s with stage := 5 }) })
def greeting (i : Party Γ.ρ) (cm sid : Dig) (b : Notes π Γ.ρ) : OnLow π Γ R₀ ((Party Γ.ρ → B32) × Notes π Γ.ρ) := do
  let s := b.sec (i, cm)
  let roots ← each _ fun j => rootAt k s sid {i, j}
  let same ← beside i 0 fun j => (s.got j).elim (pure 0) fun e =>
    if 2 ≤ k ∧ linkOf C z i e.1 ≠ none ∨ 5 ≤ k ∧ (s.name sid {i, j}).Hidden then sample (Common.unif _) else sameAt C k z u sid i j e (roots j)
  pure (same, { b with
    sec := update b.sec (i, cm) { s with stage := 3, sid := some sid }, owner := update b.owner (sid, i) (some cm)
    said y := if y.1 = sid ∧ y.2.1 = i ∧ y.2.2 ≠ i ∧ ∃ e ∈ s.got y.2.2, linkOf C z i e.1 ≠ none then some (same y.2.2) else b.said y })
def meeting (i : Party Γ.ρ) (cm : Dig) (same : Party Γ.ρ → B32) (b : Notes π Γ.ρ) : OnLow π Γ R₀ (Prop × Notes π Γ.ρ) := do
  let s := b.sec (i, cm); let sid := s.sid.getD 0
  let ok ← beside i True fun l => if 2 ≤ k ∧ l ∉ C then (b.owner (sid, l)).elim (pure False) fun cm' => do
      let t := b.sec (l, cm')
      let both ← if k = 2 then do pure ((← rootAt k s sid {i, l}) = (← rootAt k t sid {i, l}))
        else pure (if k = 3 then among s.seeds {i, l} = among t.seeds {i, l} else s.name sid {i, l} = t.name sid {i, l})
      pure (both ∧ b.said (sid, l, i) = some (same l) ∧ (t.got i).map (·.1) = (s.sent l).map (·.1))
    else (s.sent l).elim (pure False) fun e => do pure ((← sameAt C k z u sid l i e (← rootAt k s sid {i, l})) = same l)
  pure (∀ l, ok l, { b with sec := update b.sec (i, cm) { s with stage := if ∀ l, ok l then 4 else 5 } })
/-- The calls that only read the table. -/
def code : (y : Chan π Γ) → Notes π Γ.ρ → OnLow π Γ R₀ (y.Ans × Notes π Γ.ρ)
  | .pub y, b => (·, b) <$> low (.pub y)
  | .peek, b => pure (fun _ => none, b)
  | .put .., b => pure ((), b)
  | .deal i cm count keys, b => dealing C k z u i cm count keys b
  | .take i cm cms parcels, b => taking C k z u i cm cms parcels b
  | .greet i cm sid, b => greeting C k z u i cm sid b
  | .meet i cm same, b => meeting C k z u i cm same b
  | .root i cm G, b => let s := b.sec (i, cm); (·, b) <$> low (.pub (.root (s.sid.getD 0) G (among s.seeds G)))
  | .use i cm y, b => let s := b.sec (i, cm); let sid := s.sid.getD 0
    (·, b) <$> if 5 ≤ k then low (.cell sid y) else do y.read (fun p => low (.pub p)) (← rootAt k s sid y.group)
/-- The public points under coin and commit. -/
def shown (T : Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))) : Tab (Ora₅.Ans (π := π) (ρ := Γ.ρ)) := fun y =>
  if y matches .coin .. | .commit .. then T (.pub y) else none
/-- The table with the values `w` written over it. -/
def written (w : Tab (Ora₅.Ans (π := π) (ρ := Γ.ρ))) (T : Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))) : Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))
  | .pub y => (w y).or (T (.pub y)) | y => T y
def step : (y : Chan π Γ) → Safe π Γ R₀ → PMF (y.Ans × Safe π Γ R₀)
  | .peek, b => .pure (shown b.2, b)
  | .put _ w, b => .pure ((), b.1, written w b.2)
  | y, b => (lawWith (ro Low.law) (code C k z u y b.1) b.2).map fun r => (r.1.1, r.1.2, r.2)

/-! ## The safe beside other calls -/
/-- A call of the safe, another call, or the end of the run with a verdict. -/
inductive Sub (π : Primitives) (Γ : Setting) (E : Type) | safe (y : Chan π Γ) | ext (x : E) | stop (v : Bool)
abbrev Sub.Ans {E : Type} (RE : E → Type) : Sub π Γ E → Type | safe y => y.Ans | ext x => RE x | stop _ => Empty
def Sub.cost {E : Type} : Sub π Γ E → ℕ | safe y => y.cost | _ => 0
/-- A call out of order ends the run with the verdict false. -/
def world {E σ : Type} {RE : E → Type} (H : (x : E) → σ → PMF (RE x × σ)) : Host (Sub.Ans (π := π) (Γ := Γ) RE) (Safe π Γ R₀ × σ)
  | .safe y, s => if s.1.1.Open C R₀ y then (step C k z u y s.1).map fun r => .inr (r.1, r.2, s.2) else .pure (.inl false)
  | .ext x, s => (H x s.2).map fun r => .inr (r.1, s.1, r.2)
  | .stop v, _ => .pure (.inl v)
/-- The outcome of a program at level `k`, over uniform keys. -/
def outcomeAt {E σ : Type} {RE : E → Type} (H : (x : E) → σ → PMF (RE x × σ)) (s : σ) (p : Prog (Sub π Γ E) (Sub.Ans RE) α) : PMF (Bool ⊕ α) :=
  (Common.unif _).bind fun u => (ends (world C k z u H) p (({}, fun _ => none), s)).map (Sum.map id Prod.fst)
/-- From level `k + 1` to level `k`, for all programs that cost at most `Q`. -/
def Stage (k a b : ℕ) : Prop := ∀ (Γ : Setting) π R₀ (C : Finset (Party Γ.ρ)) (z : Stock Γ π R₀) (E σ α : Type) (RE : E → Type) (H : (x : E) → σ → PMF (RE x × σ)) s
  (p : Prog _ _ α) (Q : ℕ), Keys.Sizes Γ.ρ → Γ.ρ.T < Γ.ρ.N → #C < Γ.ρ.T → Paid Sub.cost p Q →
  Near (a * Q / 2 ^ 256 + b * Q ^ 2 / 2 ^ 512) (outcomeAt C (k + 1) z H s p) (outcomeAt C k z H s p)

end Glaze.Game.Generated.Plants
