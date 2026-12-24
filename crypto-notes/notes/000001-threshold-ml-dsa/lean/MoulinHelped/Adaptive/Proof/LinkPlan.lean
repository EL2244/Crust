import MoulinHelped.Adaptive.Proof.Plan
import MoulinHelped.Adaptive.Static.Proof.Simulation.All
/-! # The gap between the game and the simulator, with real tags on both sides

The static relation is written again. A stored share differs by the vanishing polynomial times the key with its tags. In a resharing the
multiplier of the tag test and its mask differ by two values that are named in advance, until round 4 of the test fixes them. -/
open Common Moulin Moulin.Proof.Box MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Tags (Elt)
/-- The tag key of each key, and for each session the gap of the multiplier and of its mask while round 4 has not fixed them. -/
class Link.Side where (tk : ℕ → Elt) (pin : ℕ → Option (Elt × Elt))
/-- The key K with its tags under tk, and 0 for the blinding value and the tag key. -/
def Link.tagsOn (K : Vals) (tk : Elt) : Vals := K + cat (2960, 1312) 0 (byCoef (369, 81) fun b => shareBlock K b * tk)
variable [Bad] [Link.Side] {G : Setup}
def Link.fullKey (l : List KeyState) (of : ℕ) : Vals := Link.tagsOn (boxKey l of) (Link.Side.tk of)
def State.down (s : State G) (γ : Gap G) (l : List KeyState) : State G := { s with
  runs := s.runs.map (·.less γ)
  stored := s.stored.map fun x => (x.1, x.2.1, x.2.2 - vanishing x.2.1.committee x.1 • Link.fullKey l x.2.1.keyNo)
  fast := { s.fast with extra := γ.extra, notes := γ.notes } }
def Task.fullKey (t : Task G) (l : List KeyState) : Vals := match t with
  | .batch _ key _ | .reshare _ key _ => Link.fullKey l key.keyNo | _ => 0
namespace Link
variable (g : Oracles) (w : World G) (s : State G) (C : Crowd G) (γ : Party G → OutputShares)
/-- A key mod P, with its first part read mod q. -/
def raised (x : Vals) : Vals := cut (2944, 1280) fun k => ((x k).1, ((x k).1.valMinAbs : Fq))
/-- The secrets of the random values of the tag test. -/
def Crowd.test (k : ℕ) : Elt := element (C.totT .tagTest) k
/-- The honest points of the two products of the tag test fit their degree. -/
def Fit : Prop := ∃ c, ∀ j ∈ C.t.testers \ G.corrupt, cut (48, 96) (C.E j .tagTest) = curve (C.t.degree true) c (G.point j)
/-- An honest new party cannot pass the commit point. -/
def Stuck : Prop := ∃ j ∈ C.t.receivers \ G.corrupt, Tags.Barred C.base w j
structure HidesMake (l : List KeyState) : Prop where
  sums : ∀ j ∈ C.t.parties \ G.corrupt, keySum C.t j (C.E j - γ j) = keySum C.t j (C.E j)
  om : ∀ j, γ j .seedCoin = 0
  tz : ∀ j, cut (1536, 0) (publicVectorShares (C.A g) (γ j)) = 0
  more : ∀ j, keyMore (C.W g) (γ j) = 0
  store : ∀ j, cut (5912, 2608) (keyWithMasks (γ j)) = vanishing C.t.committee j • fullKey l C.of
  lt : C.of < l.length
  tot : cut (2944, 0) (C.tot .key) = cut (2944, 0) (boxKey l C.of)
  has : ∀ key, C.Made g key → Has (G := G) g l key
  lift : boxKey l C.of = raised (C.tot .key) ∧ Side.tk C.of = element (C.tot .macKeys) 1
  test : ∃ σ, (∀ j, γ j .tagTest = vanishing C.t.committee j • σ) ∧ (∀ e ∈ [0, 3, 4, 5, 6], element σ e = 0) ∧
    element σ 1 = combineBy C.r (shareBlock (boxKey l C.of)) ∧ element σ 2 = Crowd.test C 0 * element σ 1
/-- Round 4 has not begun, and δ names the two gaps. -/
structure Open (σ : Vals) (δ : Elt × Elt) : Prop where
  early : ∀ j d, s.Tagged j d → C.Under d → C.at d < C.lag 4
  pinned : element σ 3 = δ.1 ∧ element σ 4 = δ.2
  prod : Fit C → element σ 2 = Crowd.test C 0 * element σ 1 ∧
    element σ 5 = Crowd.test C 3 * Crowd.test C 4 - (Crowd.test C 3 - element σ 3) * (Crowd.test C 4 - element σ 4)
/-- The messages of rounds 4 and 5 are equal on the transcript that has come to round 4. -/
def Closed (σ : Vals) (tk : Elt) : Prop := ∃ j d, s.Reached C j d ∧ C.at d = C.lag 4 ∧
  element (C.l d) 0 * element σ 1 + element σ 2 - tk * element σ 1 - element σ 4 = 0 ∧ C.y d * element σ 3 + element σ 5 = 0
structure HidesHand (key : KeyInfo) (ρ : ℕ) (l : List KeyState) : Prop where
  olds : ∀ j ∈ C.t.parties \ G.corrupt, Tags.Barred C.base w j ∨ cut (5912, 2608) (weightIn C.t.parties j • γ j .key + γ j .pad) = 0
  news : ∀ j ∈ C.t.receivers \ G.corrupt, Tags.Barred C.base w j ∨ handSum C.t j ρ (C.E j - γ j) = handSum C.t j ρ (C.E j)
  test : ∃ σ, (∀ j ∈ C.t.receivers \ G.corrupt, γ j .tagTest = vanishing ρ j • σ) ∧ element σ 7 = 0 ∧ (Stuck w C ∨
    (∀ j ∈ C.t.receivers \ G.corrupt, cut (5912, 2608) (γ j .keyMask) = vanishing ρ j • fullKey l key.keyNo) ∧ element σ 0 = 0 ∧
    element σ 1 = combineBy C.r (shareBlock (boxKey l key.keyNo)) ∧ fitSum (5960, 2704) C.r (cat (5912, 2608) (fullKey l key.keyNo) σ) = 0 ∧
    (Side.pin C.no).elim (Closed s C σ (Side.tk key.keyNo)) (Open s C σ))
def Hides (x : OutputShares) (l : List KeyState) : Prop := match C.t with
  | .keygen _ => HidesMake g C γ l
  | .batch _ key _ => ∃ σ π, (γ = fun j => vanishing key.committee j • σ + Pi.single .pad (π j)) ∧ HidesBatch g s C key σ π x l
  | .reshare _ key ρ => HidesHand w s C γ key ρ l
structure Joined (ds : List (Due G)) (p : Passed' G) (γ : Gap G) (l : List KeyState) : Prop where
  rids : p.map (·.1) = w.committed.map (·.1)
  due : ∀ (no : ℕ) (D : Due G) C y, ds[no]? = some D → (w.crowds ds)[no]? = some C → p[no]? = some y →
    ∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt, (∀ b ∈ s.runs, b.party = j → b.own.1 ≠ no) →
    fill C.t j (D.key j - vanishing C.t.committee j • C.t.fullKey l) (D.raw j + y.2 j) = C.E j - γ no j
  hides : ∀ C ∈ w.crowds ds, Hides g w s C (γ C.no) (γ.extra C.no) l
  keys : l.length = w.of w.committed.length
  counted : ∀ (of : ℕ) (k : KeyState), l[of]? = some k → Counted w s (w.crowds ds) of k
structure Sided (cs : List (Crowd G)) (γ : Gap G) (l : List KeyState) : Prop where
  extra : s.fast.extra = 0 ∧ ∀ no, cs.length ≤ no → γ.extra no = 0
  noted : ∀ C ∈ cs, ∀ S key K, C.t = .batch S key K → ∀ d, C.Under d → MoulinHelped.Adaptive.Noted g s C key γ l d
  known : ∀ d ∈ (s.fast.notes ++ γ.notes).map (·.1) ++ s.fast.marks.map (·.1.2), ∃ C ∈ cs, C.Under d
/-- The game adds v at a first commit, and the simulator's side holds v'. -/
def Drew (a : PrepRun G) (κ : PrepResult G) (l l' : List KeyState) (v v' : Party G → OutputShares) : Prop :=
  let D := w.due a κ s; let no := w.committed.length; let C := D.crowd no (w.of no) v
  (∃ aim π, ∃ u : Party G → Vals, v = w.added a κ aim π + fun j => Pi.single .wideMask (u j)) ∧ Widens a.transcript.task no l l' ∧ ∃ γ, Hides g w s C γ 0 l' ∧
    ∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt, fill C.t j (D.key j - vanishing C.t.committee j • C.t.fullKey l') (D.raw j + v' j) = C.E j - γ j
/-- From round 4 of the tag test of a resharing on, the two gaps are fixed. -/
def Timed (d : Transcript G) : Prop := C.t matches .reshare .. → C.lag 4 ≤ C.at d → Side.pin C.no = none
end Link
end MoulinHelped.Adaptive
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
def Come (P : ∀ [Side] (G : Setup), Oracles → World G → State G → List (Due G) → Passed' G → Gap G → List KeyState → Crowd G →
    Party G → Transcript G → Prop) : Prop := ∀ [Side] (G : Setup) g (w : World G) s ds p γ l C i d, G.Ok → Well w g s ds →
  Joined g w s ds p γ l → (w.crowds ds)[C.no]? = some C → s.Reached C i d → (C.t.receivers ≠ ∅ → w.Entered C.base i) → P G g w s ds p γ l C i d
def SaysOn (kind : ∀ {G : Setup}, Task G → Prop) : Prop := Come fun _ g _ _ _ _ γ l C i d => kind C.t → Taken g C l d → Timed C d →
  ∀ f k o, (C.at d = 0 → ∃ u, o = C.E i + Pi.single .wideMask u) → (C.flow g i d).head g = .send f k → f.body (o - γ C.no i) = f.body o
def Says : Prop := SaysOn fun _ => True
def SaysTags : Prop := SaysOn fun t => ¬ t matches .batch ..
def Stores : Prop := Come fun _ g _ _ _ _ γ l C i d => ∀ key share o, .store key share ∈ (C.flow g i d).asks g →
  share (o - γ C.no i) = share o - vanishing key.committee i • fullKey l key.keyNo
end MoulinHelped.Adaptive.Link
