-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.LinkPlan`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandPin
import MoulinMajority.Adaptive.Static.Proof.Simulation.Settle
open Common Moulin.Proof.Box
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X Stage Finds)
open Shared.Gauss (Chal)
open scoped ENNReal
variable {G : Setup} (g : Oracles)

abbrev Gap (G : Setup) := ℕ → Party G → OutputShares
abbrev Passed' (G : Setup) := List (SessionId G × (Party G → OutputShares))
def boxKey (l : List KeyState) (of : ℕ) : Vals := l[of]?.elim 0 fun k => keyAndGram k.cls.row k.s
def State.less (s : State G) (γ : Gap G) (l : List KeyState) : State G := { s with
  runs := s.runs.map fun a => { a with own := (a.own.1, a.own.2 - γ a.own.1 a.party) }
  stored := s.stored.map fun x => (x.1, x.2.1, x.2.2 - vanishing x.2.1.committee x.1 • boxKey l x.2.1.keyNo) }
def Task.boxKey (t : Task G) (l : List KeyState) : Vals := match t with
  | .batch _ key _ | .reshare _ key _ => MoulinMajority.Adaptive.boxKey l key.keyNo | _ => 0
def Has (l : List KeyState) (key : KeyInfo) : Prop := ∃ k ∈ l[key.keyNo]?, k.cls = G.params key.committee ∧
  k.live = some (key.pk (g (.a key.rho)), key.t) ∧ Finds (g (.a key.rho)) key.t k.s

variable (w : World G) (s : State G) (C : Crowd G) (γ : Party G → OutputShares)
structure HidesMake (l : List KeyState) : Prop where
  sums : ∀ j ∈ C.t.parties \ G.corrupt,
    cut (1301, 1301) (((1, -1) : Twin) • (weightIn C.t.dealers.toFinset j • movedValues (γ j) - γ j .wideMask) + γ j .pad) = 0
  om : ∀ j, γ j .seedCoin = 0
  tz : ∀ j, cut (1536, 0) (publicVectorShares (C.A g) (γ j)) = 0
  more : ∀ j, keyMore (C.W g) (γ j) = 0
  store : ∀ j, cut (2944, 1280) (fun n => ((γ j .key n).1, (γ j .tieMask n).2)) = vanishing C.t.committee j • boxKey l C.of
  lt : C.of < l.length
  tot : cut (2944, 0) (C.tot .key) = cut (2944, 0) (boxKey l C.of)
  has : ∀ key, C.Made g key → Has (G := G) g l key

def level : Stage → ℕ | .made => 0 | .opened .. => 1 | .gated .. => 2 | .done => 3
variable (key : KeyInfo) (σ : OutputShares) (τ : ℕ)
def State.Came (n : ℕ) (p : Transcript G → Prop) : Prop := ∃ j d, s.Reached C j d ∧ C.at d = n ∧ τ ∈ C.ts d ∧ p d
structure HidesTry (k : Pair) (T : Attempt) : Prop where
  gvTrue : ∀ c, testShare C.t (C.pool g key).maskedKey c τ C.tot = (logRatio C.t.row T.x k c : ℤ) + T.gn + T.gr
  hotTrue : ∀ j, (C.tot (.noise τ) (1 + j)).1 = hotOf T.gr j
  low : level T.stage < 3 → (∀ n : Fin 1280, (σ (.nonce τ) n).2 = T.y.1 n) ∧ ∀ j, (σ (.noise τ) (1 + j)).1 = hotOf T.gr j
  image : level T.stage < 3 → imageOf (g (.a key.rho)) (fun n => (σ (.nonce τ) n).2) =
    if level T.stage = 0 then Common.image (g (.a key.rho)) T.y else 0
  gv : level T.stage < 2 → ∀ c, testShare C.t (C.pool g key).maskedKey c τ σ = (logRatio C.t.row T.x k c : ℤ) + T.gn + T.gr
  opened : ∀ mu v p, T.stage = .opened mu v p → s.Came C τ 4 fun d => p = C.pick g d key τ
  gated : ∀ mu v p c y, T.stage = .gated mu v p c y → y = (logRatio C.t.row T.x k c : ℤ) + T.gn + T.gr ∧
    testShare C.t (C.pool g key).maskedKey c τ σ = 0 ∧ s.Came C τ 6 fun d => p = C.pick g d key τ ∧ C.c g d key τ = some c
  done : T.stage = .done → s.Came C τ 7 fun d => ∃ c, C.c g d key τ = some c ∧ testShare C.t (C.pool g key).maskedKey c τ σ = 0 ∧
    let y : Moulin.Fp := (logRatio C.t.row T.x k c : ℤ) + T.gn + T.gr
    ∑ j ∈ range 120 with Admitted C.t.row y j, (σ (.noise τ) (1 + j)).1 = 0 ∧ (Accepts C.t.row y T.gr → signZ (fun _ => some c) σ τ = 0)
  sent : ∀ j d, s.Tagged j d → C.Under d → (C.at d = 4 → τ ∈ C.ts d → 1 ≤ level T.stage) ∧
    (C.at d = 6 → τ ∈ C.live g d key → 2 ≤ level T.stage) ∧ (C.at d = 7 → τ ∈ C.live g d key → 3 ≤ level T.stage)
structure HidesBatch (l : List KeyState) : Prop where
  load : cut (2816, 0) (σ .key - σ .keyMask) = 0
  whole : σ .key = boxKey l key.keyNo
  tries : ∀ τ, C.told τ ≠ none → ∃ k ∈ l[key.keyNo]?, ∃ T ∈ k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ), HidesTry g s C key σ τ k.s T

structure HidesHand (ρ : ℕ) (l : List KeyState) : Prop where
  coin : ∀ j, γ j .checkCoin = 0
  rest : let sums (j : Party G) := cut (2960, 1312) (weightIn C.t.parties j • handHeld C.t j (γ j) + γ j .pad) = 0
    (∃ i ∈ C.t.parties \ G.corrupt, w.Barred C.base i ∧ ∀ j ∈ C.t.parties \ G.corrupt, j ≠ i → sums j) ∨
    (∀ j ∈ C.t.parties \ G.corrupt, sums j) ∧ (∀ j, ResharingField.fitSum (2944, 1280) C.r (handHeld C.t j (γ j)) = 0) ∧
      ∀ j ∈ C.t.receivers, cut (2944, 1280) (γ j .keyMask) = vanishing ρ j • boxKey l key.keyNo
def Hides (l : List KeyState) : Prop := match C.t with
  | .keygen _ => HidesMake g C γ l
  | .batch _ key _ => ∃ σ, (γ = fun j => vanishing key.committee j • σ) ∧ HidesBatch g s C key σ l
  | .reshare _ key ρ => HidesHand w C γ key ρ l

structure Counted (cs : List (Crowd G)) (of : ℕ) (k : KeyState) : Prop where
  blocks : (∀ b ∈ k.tries.blocks, b.1 < 8 * w.committed.length) ∧ k.tries.blocks.length ≤ 8 * w.committed.countP (·.1.1.cap.1 = 1)
  signed : ∀ mu ∈ k.tries.mus, ∃ y ∈ s.sessions, y.1 = of ∧ s.Signed y.2.1 ∧ y.2.2.2 = mu
  opens : ∃ O : Finset (ℕ × ℕ), k.tries.mus.length ≤ #O ∧ ∀ x ∈ O, (∃ T ∈ k.tries.get (8 * x.1 + x.2 / 4) (.ofNat 4 x.2),
    1 ≤ level T.stage) ∧ ∃ C ∈ cs[x.1]?, C.t matches .batch .. ∧ s.Came C x.2 4 fun _ => True
structure Joined (ds : List (Due G)) (p : Passed' G) (γ : Gap G) (l : List KeyState) : Prop where
  rids : p.map (·.1) = w.committed.map (·.1)
  due : ∀ (no : ℕ) (D : Due G) C y, ds[no]? = some D → (w.crowds ds)[no]? = some C → p[no]? = some y →
    ∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt, (∀ b ∈ s.runs, b.party = j → b.own.1 ≠ no) →
    fill C.t j (D.key j - vanishing C.t.committee j • C.t.boxKey l) (D.raw j + y.2 j) = C.E j - γ no j
  hides : ∀ C ∈ w.crowds ds, Hides g w s C (γ C.no) l
  keys : l.length = w.of w.committed.length
  counted : ∀ (of : ℕ) (k : KeyState), l[of]? = some k → Counted w s (w.crowds ds) of k
def UpLinked (z : World G × State G × Bool) (z' : World G × State G × List KeyState) : Prop := ∃ ds p γ,
  z.2.2 = false ∧ Well z.1 g z.2.1 ds ∧ Joined g z.1 z.2.1 ds p γ z'.2.2 ∧ z'.1 = { z.1 with committed := p } ∧
    z'.2.1 = z.2.1.less γ z'.2.2

def Widens (t : Task G) (no : ℕ) (l l' : List KeyState) : Prop := match t with
  | .keygen _ => ∃ k : KeyState, k.tries = ⟨[], []⟩ ∧ l' = l ++ [k]
  | .batch _ key _ => ∃ k ∈ l[key.keyNo]?, ∃ bl : List (ℕ × (Fin 4 → Attempt)), bl.length ≤ 8 ∧ (∀ b ∈ bl, 8 * no ≤ b.1 ∧ b.1 < 8 * (no + 1)) ∧
      l' = l.set key.keyNo { k with tries := { k.tries with blocks := k.tries.blocks ++ bl } }
  | .reshare .. => l' = l
def Due.crowd (D : Due G) (no of : ℕ) (v : Party G → OutputShares) : Crowd G :=
  ⟨no, of, D.base.afterCommit, D.told, fun j => fill D.base.afterCommit.task j (D.key j) (D.raw j + v j)⟩
def Drew (a : PrepRun G) (κ : PrepResult G) (l l' : List KeyState) (v v' : Party G → OutputShares) : Prop :=
  let D := w.due a κ s; let no := w.committed.length; let C := D.crowd no (w.of no) v
  (∃ aim π, ∃ u : Party G → Vals, v = w.added a κ aim π + fun j => Pi.single .wideMask (u j)) ∧ Widens a.transcript.task no l l' ∧ ∃ γ, Hides g w s C γ l' ∧
    ∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt, fill C.t j (D.key j - vanishing C.t.committee j • C.t.boxKey l') (D.raw j + v' j) = C.E j - γ j
def FirstOn (kind : Task G → Prop) : Prop := ∀ (w₀ w : World G) s ds p γ l a κ I, Well w₀ g s ds → Joined g w₀ s ds p γ l →
  ¬ s.Split → w₀.Passing s.takes w a κ I → w₀.committed.lookup I = none → w.Sound Task.plan a.transcript → kind a.transcript.task →
  (∀ aim π (u : Party G → Vals), Ready (w.with I (w.added a κ aim π + fun j => Pi.single .wideMask (u j))) g s (ds ++ [w.due a κ s]) a κ I) →
  ∀ (F : (Party G → OutputShares) → ℝ≥0∞) (F' : (Party G → OutputShares) × List KeyState → ℝ≥0∞),
    (∀ v v' l', Drew g w s a κ l l' v v' → F v ≤ F' (v', l')) →
    avg ((midMode g).firstCommit w a κ (s, false)) (fun r => F r.1) ≤ avg (onBox G g (Sim.firstCommit { w with committed := p } a κ) l) F'
def FirstMake : Prop := Firsts → ∀ (G : Setup) g, G.Ok → FirstOn (G := G) g (· matches .keygen _)
def FirstBatch : Prop := Firsts → ∀ (G : Setup) g, G.Ok → FirstOn (G := G) g (· matches .batch ..)
def FirstHand : Prop := Firsts → ∀ (G : Setup) g, G.Ok → FirstOn (G := G) g (· matches .reshare ..)
def Taken (l : List KeyState) (d : Transcript G) : Prop := ∀ S key K, C.t = .batch S key K → ∀ τ, ∀ k ∈ l[key.keyNo]?,
  ∀ T ∈ k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ), (C.at d = 4 → τ ∈ C.ts d → 1 ≤ level T.stage ∧ level T.stage < 3) ∧
    (C.at d = 6 → τ ∈ C.live g d key → 2 ≤ level T.stage) ∧ (C.at d = 7 → τ ∈ C.live g d key → 3 ≤ level T.stage)
def Come (P : ∀ G : Setup, Oracles → World G → State G → List (Due G) → Passed' G → Gap G → List KeyState → Crowd G →
    Party G → Transcript G → Prop) : Prop := ∀ (G : Setup) g (w : World G) s ds p γ l C i d, G.Ok → Well w g s ds →
  Joined g w s ds p γ l → (w.crowds ds)[C.no]? = some C → s.Reached C i d → (C.t.receivers ≠ ∅ → w.Entered C.base i) → P G g w s ds p γ l C i d
def Says : Prop := Come fun _ g _ _ _ _ γ l C i d => Taken g C l d → ∀ f k o, (C.flow g i d).head g = .send f k →
  f.body (o - γ C.no i) = f.body o
def Stores : Prop := Come fun _ g _ _ _ _ γ l C i d => ∀ key share o, .store key share ∈ (C.flow g i d).asks g →
  share (o - γ C.no i) = share o - vanishing key.committee i • boxKey l key.keyNo
def Befores : Prop := Come fun G g w s ds p γ l C i d => ∀ (s₁ : State G) (a : OnlineRun G) f k,
  (C.flow g i d).head g = .send f k → a.transcript = d → a.own.1 = C.no →
  s₁.runs.map (fun b => (b.party, b.own)) = s.runs.map (fun b => (b.party, b.own)) ∨ C.at d < 4 →
  (4 ≤ C.at d → ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = C.no ∧ ∃ r, d = ⟨b.transcript.task, r :: b.transcript.past⟩) →
  ∃ γ' l', onBox G g (Sim.before a f.step (s₁.less γ l)) l = PMF.pure (s₁.less γ' l', l') ∧
    Joined g w s ds p γ' l' ∧ Taken g C l' d
def Wins : Prop := ∀ (G : Setup) g z z' o, G.Ok → UpLinked (G := G) g z z' → lined g o z.2 ≤ simPay g o z'.2
end MoulinMajority.Adaptive
