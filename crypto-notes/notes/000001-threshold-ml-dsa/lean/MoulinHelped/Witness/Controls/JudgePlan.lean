import MoulinHelped.Witness.Controls.JudgeSpec
open MoulinMajority
noncomputable section
namespace MoulinHelped.Ablation.Judge
open Classical Finset
variable {G : Setup}

abbrev rostF (n t f : ℕ) : Setup := ⟨n, 0, 0, 0, 0, 0, ∅, fun _ => 0, fun j => j.val + 1, fun _ => t, fun _ => .c32, fun _ => f⟩
abbrev rost (n t : ℕ) : Setup := rostF n t ((t - 1) / 2)
def pts (G : Setup) (w : List ℕ) : Party G → Vals := fun i => Pi.single 0 ((w.getD i.val 0 : ℕ) : Twin)
def FairFit (G : Setup) (ρ : ℕ) (L : Finset (Party G)) (S : List (Party G)) (x : Party G → Vals) : Prop :=
  (fit G.point (S.toFinset \ L) (G.f ρ) x).isSome ∧ fit G.point S.toFinset (G.f ρ) x = none
def Bare (q : Selector G) : Prop :=
  q.blamed = [] ∧ q.queue = [] ∧ q.suspects = [] ∧ q.disputes = [] ∧ q.matched = [] ∧ q.wide = false ∧ q.stuck = false

def CoverNil : Prop := ∀ (G : Setup) (z : Search G) (n : ℤ), z.cover [] n = if 0 ≤ n then some ∅ else none
def Prefer : Prop := ∀ (G : Setup) (W : Finset (Party G)), ∃ z : Search G,
  ∀ l n, IsLeastCover l.toFinset W → (#W : ℤ) ≤ n → z.cover l n = some W

def PickPlain : Prop := ∀ (G : Setup) ρ (p : Selector G) (z : Search G), p.disputes = [] → p.queue = [] → p.suspects = [] →
  p.stuck = false → (#p.blamed.toFinset : ℤ) ≤ #(G.members ρ) - G.minBatch ρ →
  p.pick ρ z = ({ p with
      wide := p.wide ∧ 2 * p.blamed.length < G.f ρ, matched := [], allowed := (G.members ρ \ p.blamed.toFinset).sort (· ≤ ·) },
    some (if p.wide ∧ 2 * p.blamed.length < G.f ρ then (G.members ρ \ p.blamed.toFinset).sort (· ≤ ·)
      else ((G.members ρ \ p.blamed.toFinset).sort (· ≤ ·)).take (G.minBatch ρ)))
def PickNone : Prop := ∀ (G : Setup) ρ (p : Selector G) (z : Search G), p.disputes = [] → p.queue = [] → p.suspects = [] →
  #(G.members ρ) - G.minBatch ρ < (#p.blamed.toFinset : ℤ) → (p.pick ρ z).2 = none
def PickPair : Prop := ∀ (q : Selector (rost 4 3)) (z : Search (rost 4 3)), q.disputes = [{0, 1}] → q.queue = [] →
  q.suspects = [] → q.blamed = [] → q.stuck = false → q.wide = true →
  (∀ l n, IsLeastCover l.toFinset {1} → 1 ≤ n → z.cover l n = some {1}) → (q.pick 0 z).2 = some [0, 2, 3]

def Rosters : Prop := ∀ n t, 3 ≤ t → t ≤ n → t ≤ 5 → n ≤ 128 → (rost n t).Ok ∧ (rost n t).members 0 = univ

def DataWide : Prop := FairFit (rost 4 3) 0 {0} [0, 1, 2] (pts _ [1]) ∧ ∀ q : Selector (rost 4 3), Bare q →
  (blameByDecoding 0 q [0, 1, 2] (pts _ [1]) 4 []).1 = [] ∧
  let r := Selector.note 0 q [0, 1, 2] (misfitOnly (pts _ [1]))
  r.blamed = [] ∧ r.disputes = [] ∧ r.queue = [] ∧ r.suspects = [] ∧ r.wide = true ∧ r.stuck = false
def DataNamed : Prop := FairFit (rost 5 4) 0 {0} [0, 1, 2, 3] (pts _ [1]) ∧ ∀ q : Selector (rost 5 4), Bare q →
  blameByDecoding 0 q [0, 1, 2, 3] (pts _ [1]) 5 [] = ([0], none) ∧
  (Selector.note 0 q [0, 1, 2, 3] (misfitOnly (pts _ [1]))).blamed = [0]
def DataSuspects : Prop := FairFit (rost 6 5) 0 {0} [0, 1, 2, 3, 4] (pts _ [1]) ∧ ∀ q : Selector (rost 6 5), Bare q →
  (blameByDecoding 0 q [0, 1, 2, 3, 4] (pts _ [1]) 6 []).1 = [] ∧
  (Selector.note 0 q [0, 1, 2, 3, 4] (misfitOnly (pts _ [1]))).suspects = [0] ∧
  (Selector.note 0 q [0, 1, 2, 3, 4] (misfitOnly (pts _ [1]))).wide = false
def DataHigh : Prop := FairFit (rostF 7 3 2) 0 {0} [0, 1, 2, 3, 4] (pts _ [1]) ∧ ∀ q : Selector (rostF 7 3 2), Bare q →
  (blameByDecoding 0 q [0, 1, 2, 3, 4] (pts _ [1]) 6 []).1 = [] ∧
  (Selector.note 0 q [0, 1, 2, 3, 4] (misfitOnly (pts _ [1]))).suspects = [0] ∧
  (Selector.note 0 q [0, 1, 2, 3, 4] (misfitOnly (pts _ [1]))).wide = false
def DataCollude : Prop := FairFit (rost 5 5) 0 {0, 1} [0, 1, 2, 3, 4] (pts _ [6, 2]) ∧ ∀ q : Selector (rost 5 5), Bare q →
  (noteC false true true 0 q [0, 1, 2, 3, 4] { blamed := [0], misfit := some (pts _ [6, 2]) }).blamed = [0, 4] ∧
  (noteC true false true 0 q [0, 1, 2, 3, 4] (misfitOnly (pts _ [6, 2]))).blamed = [4]
end MoulinHelped.Ablation.Judge
