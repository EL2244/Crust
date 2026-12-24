import Graupel.Keygen.Links.Statement.Joined
import Graupel.Keygen.Links.Proof.Effects
import MoulinUnaided.Proof.Active.EngineGuard
/-! # The network of rounds 0 to 22 with the tests of tags as calls of their own -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Probed
open Common Common.Channels Moulin.Engine Classical Finset Function
open Suite (lookup)
open Graupel.Keygen.Links (Broad)
open Graupel.Keygen.Links.Cut (session)
open Graupel.Keygen.Links.Effects (Sight sight)
export Moulin.Engine (Party Task Run Digest)
export Graupel (Key)
export Graupel.Keygen.Links (Joint)
export Graupel.Keygen.Links.Effects (filled)

/-! ## Reads and tests of a table -/
section
variable {O X Y Tag : Type} {RO : O → Type} (φ : Y → Tag)
abbrev Probe (X Tag : Type) := X ⊕ X × Tag
abbrev Probe.Ans (Y : Type) : Probe X Tag → Type := Two (fun _ => Y) fun _ => Prop
/-- The real test reads the value. -/
def forget : (y : O ⊕ Probe X Tag) → Prog (O ⊕ X) (Two RO fun _ => Y) (Two RO (Probe.Ans Y) y)
  | .inl y => .ask (.inl y) .ret | .inr (.inl x) => .ask (.inr x) .ret | .inr (.inr x) => .ask (.inr x.1) fun r => .ret (φ r = x.2)
/-- The ideal test looks among the values that were read. -/
def ideal [Fintype Y] [Nonempty Y] : (y : O ⊕ Probe X Tag) → (X → Option Y) → Prog O RO (Two RO (Probe.Ans Y) y × (X → Option Y))
  | .inl y, T => .ask y fun r => .ret (r, T) | .inr (.inl x), T => lookup T x | .inr (.inr x), T => pure ((T x.1).map φ = some x.2, T)
end
def Guesses : Prop := ∀ (O X Y Tag : Type) (RO : O → Type) [Fintype Y] [Nonempty Y] [Fintype Tag] [Nonempty Tag] (φ : Y → Tag) (E : Env O RO)
  (p : Prog (O ⊕ Probe X Tag) (Two RO (Probe.Ans Y)) Prop) (n : ℕ), (unif Y).map φ = unif Tag → p.Calls (Sum.elim (fun _ => false) Sum.isRight) n →
  |E.Pr (aside (fun _ => unif Y) (p.via (forget φ))) - E.Pr (Prod.fst <$> p.serve (ideal φ) fun _ => none)| ≤ n / Fintype.card Tag

/-! ## The network with tests as calls -/
section
variable {G : Setup} {α X : Type} {RX : X → Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)
abbrev Probes (Γ : Suite G) := Prog (Probe (Read G) Γ.Tag) (Probe.Ans (Wide.Ans Γ))
/-- Party i tests the tag t of its peer j on the input x. -/
def test (k : Named Γ) (i j : Party G) (x : In G) (t : Γ.Tag) : Probes Γ Prop :=
  if j ∈ G.C then pure ((k.read i j x).1 = t) else .ask (.inr ((some i, .inl x), t)) .ret
abbrev LinesP (F : Face G) (Γ : Suite G) := Prog (Top F ⊕ Probe (Read G) Γ.Tag) (Two (Top.Reply F) (Probe.Ans (Wide.Ans Γ)))
def groundP : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → Held Γ → LinesP F Γ (Asked F Γ x × Held Γ)
  | .inl (.inr (.test e j i d x t)), z => (·, z) <$> (test z.2.1.1 i j (.inl (e, j, i, between j i d, x)) t).via fun y => .ask (.inr y) .ret
  | x, z => (Named.ground ρ s x z).via fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (.inl y)) .ret
def carriedP : (x : (Move F Γ ⊕ Small Γ) ⊕ Read G) → Desk G × Held Γ →
    LinesP F Γ (Two (Asking F Γ) (fun _ => Wide.Ans Γ) x × Desk G × Held Γ)
  | .inl x, z => (fun r => (r.1.1, r.1.2, r.2)) <$> (wiring L s.W x z.1).serve (groundP ρ s) z.2
  | .inr y, z => .ask (.inr (.inl y)) fun r => .ret (r, z)
def linesP (x : Move F Γ ⊕ Small Γ) (w : Whole Γ) : LinesP F Γ (Asking F Γ x × Whole Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Named.padding Φ x w.1).serve (carriedP ρ L s) w.2
abbrev OpenP (Γ : Suite G) (RX : X → Type) := Prog (K.Z ⊕ X ⊕ Probe (Read G) Γ.Tag) (Two K.V (Two RX (Probe.Ans (Wide.Ans Γ))))
def atopP : (x : Top F ⊕ Probe (Read G) Γ.Tag) → K.σ → OpenP K Γ RX (Two (Top.Reply F) (Probe.Ans (Wide.Ans Γ)) x × K.σ)
  | .inl x, k => (K.around x k).via fun y => .ask (.inl y) .ret
  | .inr y, k => .ask (.inr (.inr y)) fun r => .ret (r, k)
def hostP : (x : (Move F Γ ⊕ Small Γ) ⊕ X) → Whole Γ × K.σ → OpenP K Γ RX (Two (Asking F Γ) RX x × Whole Γ × K.σ)
  | .inl x, t => (fun r => (r.1.1, r.1.2, r.2)) <$> (linesP Φ ρ L s x t.1).serve (atopP K) t.2
  | .inr y, t => .ask (.inr (.inl y)) fun r => .ret (r, t)
def openedP (A : Named.Beside F Γ RX α) : OpenP K Γ RX Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, t) ← (A (i, s)).serve (hostP Φ ρ L s K) (Graupel.Keygen.Program.Fixed.start L s, k)
  (· = true) <$> (K.last a t.2).via fun y => .ask (.inl y) .ret
def forgetO : (y : K.Z ⊕ X ⊕ Probe (Read G) Γ.Tag) → Named.Open K Γ RX (Two K.V (Two RX (Probe.Ans (Wide.Ans Γ))) y)
  | .inl y => .ask (.inl y) .ret | .inr (.inl y) => .ask (.inr (.inl y)) .ret | .inr (.inr (.inl y)) => .ask (.inr (.inr y)) .ret
  | .inr (.inr (.inr y)) => .ask (.inr (.inr y.1)) fun r => .ret (r.1.1 = y.2)
def isTestO : K.Z ⊕ X ⊕ Probe (Read G) Γ.Tag → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) Sum.isRight)
/-- The same network with another list of the runs that passed. -/
def repass (l : List ℕ) (w : Whole Γ) : Whole Γ := (w.1, w.2.1, { w.2.2.1 with passed := l }, w.2.2.2)
/-- The moves that touch neither the later rounds nor the list of passes. -/
def Still : Move F Γ ⊕ Small Γ → Prop | .inl (.base _) | .inl (.pass ..) => False | _ => True

/-! ## Runs -/
/-- The task of all parties that deals nothing. -/
def Bare (t : Task G) : Prop := t.to = none ∧ t.old = univ
/-- A property S of runs that holds from the start on, with what it tells of a run. -/
structure Sounds (S : Run G → Prop) : Prop where
  honest {a} : S a → a.party ∉ G.C
  one {a e f} : S a → a.wait = some (e, f) → a.dg.2.length = 1 → e = some .one
  idle {a} : S a → a.kept.isSome → a.wait = none
  bare {a} : S a → Bare a.dg.1 → a.dg.2.map bare = a.dg.2
  kept {a} : S a → Bare a.dg.1 → ∀ k ∈ a.kept, 2 ≤ a.dg.2.length ∧ k.out.isSome ∧ ∀ b, S b → b.dg = a.dg → ∀ k' ∈ b.kept, k'.out = k.out
  start (F : Face G) (s j t W) (h : Parties G) : Leaves (fun r => r.1 = none ∧ r.2.runs = h.runs ∨ r.1.isSome ∧ ∃ a, r.2.runs = h.runs ++ [a] ∧
    a.party = j ∧ a.dg = (t, []) ∧ a.kept = none ∧ S a) (ofCoins (parties (F := F) ρ s (.start j t W) h))
  step (F : Face G) (s c r held v y) (h : Parties G) {a} : h.runs[c]? = some a → a.wait.isSome → S a → (Bare a.dg.1 → EngineWire.bare r = r) →
    Leaves (fun u => ∃ b, u.2.runs = h.runs.set c b ∧ b.party = a.party ∧ b.dg = (a.dg.1, r :: a.dg.2) ∧ S b ∧
      (u.1 = none → b.wait = none ∧ b.kept = none) ∧ ∀ m ∈ u.1, (m.echo = some .final ↔ b.kept.isSome) ∧ (Bare a.dg.1 → m.echo ≠ some .four))
      (ofCoins (parties (F := F) ρ s (.step c r held v y) h))
end
def Sounding : Prop := ∀ (G : Setup) (ρ : Rules G), ρ.Ok → ∃ S, Sounds ρ S

/-! ## The table with its sides -/
section
variable {G : Setup} {J : Joint G} {Z : Type} {V : Z → Type}
variable (J) in
abbrev Cell := Option Bool × J.Plain
variable (J) in
abbrev Store := Crossed.Sides J.plan × (Cell J → Option Broad)
def cell (M : Crossed.Sides J.plan) (y : Bool × J.Plain) : Cell J := (if ∃ k ∈ J.plan.root y.2, M.cut (k.1, y.1) then some y.1 else none, y.2)
def mark (M : Crossed.Sides J.plan) (y : Bool × J.Plain) : Crossed.Sides J.plan :=
  { M with read := fun t => M.read t ∨ ∃ k ∈ J.plan.root y.2, t = (k.1, y.1) }
def more (M : Crossed.Sides J.plan) (s : Crossed.Side J.plan) : Crossed.Sides J.plan := ⟨fun t => M.cut t ∨ t = s, M.read, M.late ∨ M.read s⟩
def side (y : Read G) : Bool × J.Plain := (y.1 = some (session y.2).2.2, .inl y.2)
def look (y : Bool × J.Plain) (v : Store J) : Prog Z V (Broad × Store J) := (fun r => (r.1, mark v.1 y, r.2)) <$> lookup v.2 (cell v.1 y)
def probe : (y : Probe (Read G) Key) → Store J → Prog Z V (Probe.Ans (Wide.Ans J.engine) y × Store J)
  | .inl y, v => (fun r => (r.1.1, r.2)) <$> look (side y) v
  | .inr y, v => pure ((v.2 (cell v.1 (side y.1))).map (·.1.1.1) = some y.2, mark v.1 (side y.1), v.2)
/-- The second store has the same table and cuts, and fewer reads. -/
def Fewer (v v' : Store J) : Prop := v'.2 = v.2 ∧ v'.1.cut = v.1.cut ∧ (∀ t, v'.1.read t → v.1.read t) ∧ (v'.1.late → v.1.late)
abbrev TagIn (G : Setup) := Echo × Party G × Party G × Digest G × List ℕ
abbrev byParty (i : Party G) (z : TagIn G) : Bool × J.Plain := side (some i, .inl (.inl z))
/-- The tag that party i finds at z, and the side that it reads. -/
def tagAt (v : Store J) (i : Party G) (z : TagIn G) : Option Key := (v.2 (cell v.1 (byParty i z))).map (·.1.1.1)
def sideOf (i : Party G) (z : TagIn G) : Crossed.Side J.plan := (session (.inl (.inl z)), (byParty (J := J) i z).1)
structure Grow (v v' : Store J) : Prop where
  (cut : v'.1.cut = v.1.cut) (late : v'.1.late ↔ v.1.late) (read : ∀ t, v.1.read t → v'.1.read t) (table : ∀ c y, v.2 c = some y → v'.2 c = some y)
/-- Each new tag meets P, and its sender made it. -/
def Adds (P : TagIn G → Prop) (v v' : Store J) : Prop := Grow v v' ∧ ∀ o z, v'.2 (o, .inl (.inl (.inl z))) ≠ none →
  v.2 (o, .inl (.inl (.inl z))) ≠ none ∨ P z ∧ z.2.1 ≠ z.2.2.1 ∧ o = (cell v.1 (byParty z.2.1 z)).1 ∧ v'.1.read (sideOf z.2.1 z)
/-- What a move does to the runs and to the store. -/
def Effect {F : Face G} (S : Run G → Prop) : (x : Move F J.engine) → Sight J.engine → Store J → x.Reply → Sight J.engine → Store J → Prop
  | .start j t, w, v, r, w', v' => v' = v ∧ (r = false ∧ w' = w ∨
      r = true ∧ ∃ a, w' = (w.1, w.2.1, w.2.2 ++ [a]) ∧ a.party = j ∧ a.dg = (t, []) ∧ a.kept = none ∧ S a)
  | .begin c ns, w, v, r, w', v' => v' = v ∧ (r = none ∧ w' = w ∨
      r.isSome ∧ w.2.1 c = none ∧ (∃ a ∈ w.2.2[c]?, ns a.party = .inl c) ∧ w' = (w.1, update w.2.1 c (some ns), w.2.2))
  | .key n i j k, w, v, _, w', v' => v' = v ∧ w' = (w.1.set n i j k, w.2)
  | .reply c r .., w, v, m, w', v' => m = none ∧ w' = w ∧ Adds (fun _ => False) v v' ∨ ∃ a ∈ w.2.2[c]?, ∃ ns ∈ w.2.1 c, a.wait.isSome ∧
      ∃ b, let i := a.party; w' = (w.1, w.2.1, w.2.2.set c b) ∧ b.party = i ∧ b.dg = (a.dg.1, filled J.engine i a.dg ns r :: a.dg.2) ∧ S b ∧
      (m = none → b.wait = none ∧ b.kept = none) ∧
      Adds (fun z => z.1 = .final → b.kept.isSome ∧ z = (.final, i, z.2.2.1, between i z.2.2.1 b.dg, [])) v v' ∧
      (a.dg.2.length = 1 → ∀ j ∈ (a.dg.1.old ∪ a.dg.1.new).erase i, j ∉ G.C → ∃ x, let z := (Echo.one, j, i, between j i a.dg, x)
        tagAt v' i z ≠ none ∧ v'.1.read (sideOf i z)) ∧
      ∀ u ∈ m, Bare a.dg.1 → (u.listed = [] ∧ u.tags ≠ [] ↔ b.kept.isSome) ∧ (b.kept.isSome → ∀ j ≠ i, j ∉ G.C → ∃ t,
        tagAt v' i (.final, i, j, between i j b.dg, []) = some t ∧ u.tags[((univ.erase i).sort (· ≤ ·)).idxOf j]? = some t)
  | _, w, v, _, w', v' => v' = v ∧ w' = w
end

end MoulinUnaided.EngineWire.Probed
