import ExactSeeds.Robust.Proof.MidDefs
/-! The invariant that ties the second and the third middle game. `Order` holds who has sent what. `Tied` holds the values. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open Shares (Rg Seat Place Wire)

namespace Setup
variable (X : Setup)
/-- The part of the state that fixes the order: public memory, the table, the state of the ideal engine, who has sent under which
digest, and the tallies. -/
structure Pub where (m : X.Mem) (T : X.Tb) (st : X.St) (said : X.G.Dg → X.G.H → Prop) (tally : X.G.tallies.State)
/-- A party, the number of its task, and the view on which it is about to send. -/
abbrev Pend := Option (X.G.H × ℕ × X.G.Sight)
variable {X}
/-- The online set is large enough. -/
def Fit (u : X.G.Sight) : Prop := 2 * X.Γ.f + 1 ≤ #u.O
/-- The number of honest messages that completes a place. -/
def need (u : X.G.Sight) (a : ℕ) : X.G.Spot → ℕ
  | .plain c x =>
    if h : Packs c x ∧ a < X.G.most then RobustTools.room u.O (u.zone X.t (.packed (u.pos X.t c (⟨a, h.2⟩, x)).1 : X.G.Elem c)) X.C + 1
    else if c = .long then 1 else #(u.O \ X.C)
  | _ => #(u.O \ X.C)
/-- The ideal engine knows that party `j` has entered the view. -/
def Entered (st : X.St) (j : X.G.H) (u : X.G.Sight) : Prop :=
  u.key.elim (fun r => HasSent st j r u.view) (· ∈ (st.party j).audits)
namespace Pub
variable (p : X.Pub)
def Leads (u : X.G.Sight) : Prop := X.Leads p.m p.T u
/-- All honest online parties have sent on the view. -/
def Whole (u : X.G.Sight) : Prop := p.Leads u ∧ Fit u ∧ ∀ j ∈ u.O \ X.C, p.said u.g j
/-- The honest online parties that have sent on the view. -/
def heard (u : X.G.Sight) : Finset X.G.H := {j ∈ u.O \ X.C | p.said u.g j}
/-- The place has completed on the view. -/
def Done (u : X.G.Sight) (a : ℕ) (y : X.G.Spot) : Prop := p.Leads u ∧ u.Holds X.t a y ∧ (∃ j, p.said u.g j) ∧ need u a y ≤ #(p.heard u)
/-- Party `j` has sent on each view directly before `u`. If that was a reveal, all honest online parties have revealed, and the last commit
fixed the honest sum. -/
def Came (j : X.G.H) (u : X.G.Sight) : Prop :=
  ∀ u', p.Leads u' → X.Before p.m p.T u' u → p.said u'.g j ∧ (u'.Reveals X.t → p.Whole u' ∧ p.tally.tight u'.prev)
/-- All views on which `j` has sent for this task lie before `u`. -/
def Newest (j : X.G.H) (u : X.G.Sight) : Prop :=
  ∀ u', p.Leads u' → p.said u'.g j → u'.key = u.key → Relation.ReflTransGen (X.Steps p.T) u' u
end Pub

/-- The true value of Top. -/
abbrev topOf (X : Setup) : Name → Held X.ρ → Tops := fun x h => tops (X.A.app (modq (h.nonce x)))
/-- Who has sent what. -/
structure Order (p : X.Pub) (next : X.Pend) : Prop where
  reach : Reach X.C X.cap (hintOf X.H X.pk) X.topOf p.st
  reqs : p.m.reqs = p.st.batches.map (·.req)
  going : ∀ b, p.m.digest b ≠ none ↔ Going p.st b
  passed : ∀ b, p.m.passed b ↔ Passed p.st b
  known : p.m.known = none → (∀ g, p.m.offers g = none) ∧ ∀ b, ¬ Going p.st b
  shown : ∀ g, (p.m.offers g ≠ none ∨ ∃ b, p.m.digest b = some g) → p.m.shown g
  tidy : X.Tidy p.m p.T
  length : ∀ i, (p.m.tasks false i).length = (p.st.party i).runs.length
  named : ∀ j x, x ∈ (p.st.party j).runs → X.Named p.m x.req ∧ ∃ l, p.T (.name (p.m.naming x.req l)) ≠ none
  shut : ∀ i (n : ℕ), (p.m.tasks false i)[n]? = some none → (∀ v, next ≠ some (i, n, v) ∨ v.au = true) →
    ∃ z, (p.st.party i).runs[n]? = some z ∧ z.live = false
  tasks : ∀ au i (n : ℕ) u, (p.m.tasks au i)[n]? = some (some u) → (∀ v, next = some (i, n, v) → v.au ≠ au) →
    i ∉ X.C ∧ u.au = au ∧ p.Leads u ∧ u.Goes X.t ∧ p.said u.g i ∧ p.Newest i u ∧
      ∀ r, u.key = .inl r → (p.st.party i).runs[n]? = some ⟨r, u.view, true⟩
  pend : ∀ i n v, next = some (i, n, v) → i ∈ v.O \ X.C ∧ Fit v ∧ n < (p.m.tasks v.au i).length ∧ p.Leads v ∧ v.step X.t ≠ .stop ∧
    ¬ p.said v.g i ∧ p.Came i v ∧ p.Newest i v ∧ Entered p.st i v ∧
    ∀ r, v.key = .inl r → ∃ live : Bool, (p.st.party i).runs[n]? = some ⟨r, v.view, live⟩ ∧ (live ↔ v.Goes X.t)
  said : ∀ g j, p.said g j → ∃ u, p.Leads u ∧ u.g = g ∧ j ∈ u.O \ X.C ∧ Fit u ∧ Entered p.st j u ∧ u.step X.t ≠ .stop ∧ p.Came j u
  line : ∀ j u u', p.Leads u → p.Leads u' → p.said u.g j → p.said u'.g j → u.key = u'.key →
    Relation.ReflTransGen (X.Steps p.T) u u' ∨ Relation.ReflTransGen (X.Steps p.T) u' u
  ended : ∀ j, ∀ z ∈ p.m.ended j, ∃ u, X.InRun p.m p.T u ∧ X.Closes p.T u z ∧ p.said u.g j
  freed : ∀ b, ¬ p.tally.freed b
  seats : ∀ g j s, p.tally.seat g j = some s → ∃ u x, p.Leads u ∧ u.g = g ∧ u.check X.t = some x ∧ s.frame = u.frame x ∧ p.said g j ∧
    (s.root ≠ none → ∃ v, X.Steps p.T u v ∧ v.Reveals X.t ∧ p.said v.g j)
  seated : ∀ u j, p.Leads u → u.check X.t ≠ none → p.said u.g j → p.tally.seat u.g j ≠ none
  tight : ∀ g, p.tally.tight g → ∃ u, p.Whole u ∧ u.g = g ∧ u.check X.t ≠ none
  apart : ∀ i (n n' : ℕ) u w, (p.m.tasks true i)[n']? = some (some u) → ((p.m.tasks true i)[n]? = some (some w) ∨ next = some (i, n, w)) →
    w.key = u.key → n = n'
  here : ∀ g j s, p.tally.seat g j = some s → ¬ s.gone

/-- What the values of batches that went on meet: the parts of an attempt are those of the request, and each vector `B` has one 1. -/
structure Filled (st : X.St) : Prop where
  parts : ∀ x r, Going st x.1 → reqOf st x.1 = some r → st.values.parts x = r.attempts.getD x.2 default
  hot : ∀ x P j, Going st x.1 → ∃ l < 32, (st.values.slot x P j).B = unit (some l)
/-- The values that a reply of slots holds. -/
def bySlot {α : Type} [Zero α] (side : Bool) (g : Seat X.Γ.σ → α) : PerSlot α :=
  fun P j => if h : OnSide side P ∧ j < X.Γ.σ.count P then g ⟨P, j, h.2⟩ else 0
/-- The value of Low in the ideal engine. -/
def lowOf (h : Held X.ρ) (r : Request X.Γ) (v : List Reply) (a g : ℕ) : Vec 6 Fq := fun k =>
  ((both (X.A.app (modq (h.nonce (r.name a))) k) : Fq) - (Protocol.topsIn v a k).val) * (16 : Fq)⁻¹ +
    (scale (chalOf X.H X.pk r v.head? a).2 X.s.2 k : ℤ) + (h.gate (r.gates.getD g default) k : ℤ)
/-- The answer of the ideal engine to the newest reply shows what the view `v` opens after a check. -/
def Last (V : X.Vals) (v : X.G.Sight) (last : Robust.Answer X.ρ) : Prop :=
  (∀ a g, v.step X.t = .low a g → last = .value (.residues fun k => V.truth v a (.plain .long (.low k)))) ∧
  (∀ a g D, v.step X.t = .band a g D → last = .value (.residues fun k => V.truth v a (.plain .long (.band k)))) ∧
  ∀ a, v.step X.t = .release a → last = .response fun i => V.truth v a (.plain .long (.release i))

variable (μ : X.G.Streams)
/-- The public part of two states. -/
def pub (s : X.LeftSt) (s' : X.RightSt) : X.Pub := ⟨s.1.1, s.2.2, s'.2.1.1, fun g j => s'.1.2.sent g j ≠ none, s'.1.2.tally⟩
/-- The values. Here `y` and `L` belong to the second game, and `x` and `W` to the third. -/
structure Tied (p : X.Pub) (y : X.Party) (L : X.BoxLog) (x : X.G.Log) (W : VaultLog X.G) : Prop where
  same : y.1.1 = { p.st with errors := y.1.1.errors, seen := y.1.1.seen }
  tally : y.1.2 = x.tally
  answers : y.2 = x.said
  filled : Filled p.st
  safe : X.Safe p.m p.T (X.vals μ p.m p.st)
  fair : ¬ L.foul ∧ ¬ W.foul
  sent : ∀ u j, p.Leads u → p.said u.g j → ∃ w z, L.1.sent (X.label u) j = some w ∧ x.sent u.g j = some z ∧ w.1 = X.frame u ∧
    (w.2.1 = fun q : X.words.Pos => X.own μ p.m p.st u j q.1 q.2) ∧ ∀ c e, ¬ IsBare e → w.2.2 ⟨c, e⟩ = z c e
  stray : ∀ b j, L.1.sent b j ≠ none → ∃ u, p.Leads u ∧ b = X.label u ∧ p.said u.g j
  made : ∀ g j, (L.2.made g j).map (fun w => (w.1, w.2.2)) = (x.tally.seat g j).map fun s => (s.frame, s.m)
  data : ∀ u z j w, p.Leads u → u.check X.t = some z → L.2.made u.g j = some w → w.2.1 = X.ownEntry μ p.m p.st u z j
  closed : ∀ b, L.2.shown b = none
  sound : ∀ u z c, p.Leads u → u.check X.t = some z → p.tally.tight u.g → z.Uses c → (X.vals μ p.m p.st).True z c
  record : ∀ u a z, p.Done u a z → x.record (u.seen a).name z = (X.vals μ p.m p.st).truth u a z
  blank : ∀ n z, (∀ u a, p.Done u a z → (u.seen a).name ≠ n) → x.record n z = 0
  vault : ∀ tag z, W.done tag z → ∃ u a, p.Done u a z ∧ (u.seen a).tag = tag
  errors : ∀ n side, p.st.errors n side ≠ none →
    ∃ u a, p.Whole u ∧ u.step X.t = .shift side ∧ u.Ends X.t ∧ u.Active a ∧ (u.seen a).name = n
  shift : ∀ u r a side, p.Whole u → u.key = .inl r → u.step X.t = .shift side → u.Ends X.t → u.Active a →
    p.st.errors (u.seen a).name side = some (x.errors u (u.seen a) side) ∧
    (r, u.view, a, .shifts (bySlot side fun s => x.record (u.seen a).name (.plain .short (.shift s)))) ∈ p.st.seen
  mark : ∀ u r a side, p.Whole u → u.key = .inl r → u.step X.t = .mark side → u.Active a →
    (r, u.view, a, .marks (bySlot side fun s => x.record (u.seen a).name (.plain .two (.mark s)))) ∈ p.st.seen
  low : ∀ r v a g j, stepAt (hintOf X.H X.pk) r v = .low a g → j ∉ X.C → HasSent p.st j r v →
    (r, v, a, .residues (lowOf p.st.values r v a g)) ∈ p.st.seen
  band : ∀ r v a g D j, stepAt (hintOf X.H X.pk) r v = .band a g D → j ∉ X.C → HasSent p.st j r v →
    (r, v, a, .residues fun k => if k ∈ D then ((p.st.values.gate (r.gates.getD g default) k : ℤ) : Fq) else 0) ∈ p.st.seen
/-- The invariant, with a party that is about to send. -/
structure Inv (pend : X.Pend) (s : X.LeftSt) (s' : X.RightSt) : Prop where
  mem : s'.1.1 = s.1.1
  table : s'.2.2 = s.2.2
  order : Order (pub s s') pend
  tied : Tied μ (pub s s') s.1.2 s.2.1 s'.1.2 s'.2.1.2
end Setup
end ExactSeeds.Robust.Proof
