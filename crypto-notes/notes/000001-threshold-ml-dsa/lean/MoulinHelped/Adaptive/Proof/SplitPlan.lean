import MoulinHelped.Adaptive.Proof.SplitDefs
/-! # A false share passes the tag test: the plan

A miss at the parties outside a set D is decided when the first of them sends step 2, 4 or 5 of a test. The game is cut before this
move. Then the parties of D in the committee of the test fall, and the other new parties pass their commit point, so that the state holds
their points. For the set C of fallen parties the static game bounds the chance of a first miss by a price times the chance to reach the
move. Each run makes such a move once for each step, so the union is over the sets in one committee alone. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart (Went plays)
open MoulinHelped.Adaptive.Tags (land)
open MoulinHelped.Adaptive.Chk (pick)
open scoped ENNReal
variable {G : Setup}

/-- The states that the game with falls can reach. -/
def Reach (g : Oracles) (z : Stand G) : Prop := Relation.ReflTransGen (Went g) .init z
abbrev real [Bad] : Hooks G Moulin.Proof.Box.X := plainHooks (fun _ => drawWideMask) State.padded

/-! ## Facts on states -/
/-- Each move lets the state grow, and a miss that shows stays. -/
def Grown : Prop := ∀ (G : Setup) g, (∀ z z' : Stand G, Went g z z' → Grows z.s z'.s) ∧ ∀ [Bad] (s : State G),
  (∀ x, ∀ r ∈ (fixed g (State.answer real x s)).support, Grows s r.2) ∧ (∀ e, ∀ r ∈ (fixed g (State.enter real e s)).support, Grows s r.2) ∧
  ∀ s', Grows s s' → (Broken s → Broken s') ∧ ∀ D of v, BornAt D s of v → BornAt D s' of v
def Shows : Prop := ∀ (G : Setup) (z : Stand G) D, NiceAt D z.s → BrokenAt D z.s → ∃ k ∈ [2, 4, 5], Latent z D k
def Mirrors : Prop := ∀ (G : Setup) g (C : Finset (Party G)) (s s' : State G), Mirror C s s' →
  (NiceAt C s' → NiceAt C s) ∧ (BrokenAt C s' → BrokenAt C s) ∧ (SpoiltAt C s → @Spoilt G (Bad.of C) s') ∧ ∀ k I (m : Shot G), ∀ a ∈ s.runs[m.1]?, a.party ∉ C →
    let m' : Shot G := (handle C (s.runs.map (·.party)) m.1, m.2)
    (StrikesAt g C s k I m → StrikesAt g C s' k I m') ∧ (Tries g s' k I m' → Tries g s k I m)

/-! ## The game with falls -/
/-- A miss that is decided after a move was decided before it, or the move decides it. -/
def Backs : Prop := ∀ (G : Setup) g x (z : Stand G), G.Fit → Reach g z → ∀ r ∈ (plays g z x).support, ∀ D, ∀ k ∈ [2, 4, 5],
  r.2.fallen ⊆ D → G.Bears D → NiceAt D z.s → Latent r.2 D k → Latent z D k ∨ ∃ I, ∃ m ∈ shotOf x, Fires g z D k I m
/-- Caps that hold after a move held before it. -/
def Caps : Prop := ∀ (G : Setup) g x (z : Stand G), ∀ r ∈ (plays g z x).support, ∀ D, CapsAt r.2 D → CapsAt z D
/-- Only the part of D in the committee of the test counts. -/
def Narrows : Prop := ∀ (G : Setup) g (z : Stand G) D k I m, G.Fit → Reach g z → Open z D → Fires g z D k I m →
  ∃ i < G.sets, Open z (z.fallen ∪ pick G i (land I.1)) ∧ Fires g z (z.fallen ∪ pick G i (land I.1)) k I m
/-- The parties of a set P fall. -/
def Fells : Prop := ∀ (G : Setup) g (z : Stand G) b (P : Finset (Party G)), ∀ y ∈ (lawWith (flags g) (fell P.toList) ((z, ()), b)).support,
  let z' := y.2.1.1
  y.2.2 = b ∧ (Reach g z → Reach g z') ∧ z'.s.runs.length = z.s.runs.length ∧ (∀ k I m, Tries g z'.s k I m → Tries g z.s k I m) ∧
  (G.Fit → Reach g z → Open z (z.fallen ∪ P) → let C := z.fallen ∪ P
    z'.fallen = C ∧ z'.Capped ∧ (NiceAt C z'.s → NiceAt C z.s) ∧ (BrokenAt C z'.s → BrokenAt C z.s) ∧ (SpoiltAt C z.s → SpoiltAt C z'.s) ∧
      ∀ k I m, Fires g z C k I m → Fires g z' C k I m)
/-- The new parties that wait at the commit point pass it. -/
def Fills : Prop := ∀ (G : Setup) g (z : Stand G) b I (P : Finset (Party G)), ∀ y ∈ (lawWith (flags g) (pass I P.toList) ((z, ()), b)).support,
  let z' := y.2.1.1
  z'.fallen = z.fallen ∧ (∀ k (m : Shot G), m.1 < z.s.runs.length → Tries g z'.s k I m → Tries g z.s k I m) ∧
  ∀ k ∈ [2, 4, 5], ∀ m, G.Fit → Reach g z → P = I.1.receivers \ z.fallen → z.Capped → ¬ BrokenAt z.fallen z.s → Fires g z z.fallen k I m →
    y.2.2 = b ∧ z'.Capped ∧ ¬ BrokenAt z.fallen z'.s ∧ StrikesAt g z.fallen z'.s k I m
/-- Each run tries each step once. -/
def Tolls : Prop := ∀ (G : Setup) g k, G.Fit → ∃ Ψ : Stand G → ℝ≥0∞, Ψ .init ≤ G.maxRuns ∧ ∀ x z, Reach g z → ∀ r ∈ (plays g z x).support,
  Ψ r.2 + (if ∃ I, ∃ m ∈ shotOf x, Tries g z.s k I m then 1 else 0) ≤ Ψ z

/-! ## The static game -/
section
variable [Bad]
/-- A state that is not nice has chance 0. -/
def Nices : Prop := ∀ (G : Setup) (β : Type) g (B : Prog (Move G) Move.Reply (Option β)), G.Ok →
  worth Task.plan (heldMode g G.maxRuns) (heldOf g fun _ s => if Nice s then 0 else 1) B Held.init = 0
/-- Shares disagree, or a blinding value is guessed, only after a miss. -/
def Wholes : Prop := ∀ (G : Setup) (β : Type) g (B : Prog (Move G) Move.Reply (Option β)), G.Ok →
  worth Task.plan (heldMode g G.maxRuns) (heldOf g fun _ s => if ¬ Broken s ∧ Spoilt s then 1 else 0) B Held.init = 0
/-- A first miss costs its price. -/
def Rates : Prop := ∀ (G : Setup) (β : Type) g (B : Prog (Move G) Move.Reply (Option β)) (aim : β → Option (Shot G)) I, ∀ k ∈ [2, 4, 5],
  G.Ok → G.maxRuns ≤ 2 ^ 340 →
  worth Task.plan (heldMode g G.maxRuns) (heldOf g fun o s => if ¬ Broken s ∧ ∃ m ∈ aim o, Strikes g s k I m then 1 else 0) B Held.init ≤
    worth Task.plan (heldMode g G.maxRuns) (heldOf g fun o s => if ∃ m ∈ aim o, Tries g s k I m then 400 / 2 ^ 346 else 0) B Held.init
end
end MoulinHelped.Adaptive.Rift
