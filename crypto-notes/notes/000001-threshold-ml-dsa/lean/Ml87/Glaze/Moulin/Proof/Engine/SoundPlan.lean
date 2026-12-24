import Ml87.Glaze.Moulin.Engine.Rules
import Ml87.Glaze.Moulin.Proof.Engine.RulesSpec
import Ml87.Glaze.Moulin.Proof.Engine.FactsDeg
import Ml87.Glaze.Moulin.Proof.Engine.Old
-- A copy of `Moulin.Proof.Engine.SoundPlan`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup}

structure Fit (D : Scene G) (j : Party G) : Prop where
  (setup : G.Ok) (task : D.t.Ok) (lay : D.L.Fits D.t) (head : (honest D.t.old).head? = some j) (rings : D.s.Rings)
  (binding : D.s.Binding)
structure Small (j : Party G) (x : FirstDraws G) : Prop where
  w : ∀ p, In p.stride (x.w p) ∧ size (x.w p) ≤ 48
  e : ∀ l, In l.stride (x.e l) ∧ size (x.e l) ≤ 48
  other : ∀ i ≠ j, ∀ e, x.w (.rk i e) = 0
def Narrow (D : Scene G) (x : FirstDraws G) : Prop := (len2 (D.phase x) : ℝ) ≤ (2 ^ (59.05 : ℝ)) ^ 2 ∧
  len2 ![x.w .sk, x.w .uk] + len2 x.e0 + len2 x.e1 ≤ 1120 ^ 2

def Answers (D : Scene G) (γ : O) (z : Part G → O) : Prop :=
  (∀ j i, In 16 (z (.rk j i))) ∧ D.Binds D.t.old D.T γ D.V z ∧ (∀ c, D.err γ D.V z (.cl c) = 0) ∧
  ∀ r, size (z (.lk r)) ≤ 27 * 2 ^ 45 * D.T ∧ size (D.err γ D.V z (.ko r)) ≤ 27 * 2 ^ 45 * D.T
def Gap (γ : O) : Prop := ∃ c c', challenge c ≠ challenge c' ∧ γ = challenge c - challenge c'
variable (D : Scene G) (V : Field G → O) (w : Part G → O)
def miss (γ : O) (z : Part G → O) (l : Relation G) : O := cen Q0 (γ * V (.line l) - D.plain z l)
structure Opening (γ : O) (z : Part G → O) : Prop where
  gap : Gap γ
  ua : ∀ j ∈ D.t.old, ∀ i, In 16 (z (.rk j i)) ∧ size (z (.rk j i)) ≤ 2 * 4600 ∧ size (miss D V γ z (.ua j i)) ≤ 2 * 4600
  keys : size (z .sk) ≤ 256 * 4600 ∧ size (z .uk) ≤ 256 * 4600 ∧ size (z .ck) ≤ 256 * 4600
  ub : ∀ g, size (miss D V γ z (.ub g)) ≤ 256 * 4600
  ca : size (miss D V γ z .ca) ≤ 256 * 4600
  cb : ∀ g, size (z (.cn g)) ≤ 256 * 4600 ∧ size (miss D V γ z (.cb g)) ≤ 256 * 4600
def Fixed : Part G → Prop | .rk j _ => j ∈ D.t.old | .lk _ => False | _ => True
def Opens : Prop := ∀ γ z, Opening D V γ z → ∀ p, Fixed D p → Cong Q (γ * w p) (z p)

def modOf : Fin 3 → ℕ := ![Q, QK, Q0]
def theta : Fin 3 → ℤ := ![17 * 2 ^ 127, 5 * 2 ^ 39, 3 * 2 ^ 42]
def full (s : Slot G) : O := shownSide V s + D.secret w s
def fullLen (i : Fin 3) : ℤ := len2 fun s : {s // D.Has i s} => cen (modOf i) (full D V w s)
def mask (g : Fin 42) : O := V (.cm g) - D.hide w g
def image (i : Fin 3) (r : Fin 256) : ℤ :=
  ∑ j ∈ range 128, co (nth (mask D V w) (2 * i + r / 128)) (128 * (r % 128) + j) + D.proj (full D V w) i r
def Bad1 : Prop := ∃ i, 128 ^ 2 * theta i ≤ 25 * fullLen D V w i ∧
  ∑ r, (image D V w i r : ZMod (modOf i)).valMinAbs ^ 2 ≤ 128 ^ 2 * theta i
def phases (k : Fin 176) : O := cen Q (full D V w (.ph k))
def truth : Var → Fq := D.values 0 fun s => cen Q (full D V w s)
variable (pr : Fin 3 → Fin 256 → ℤ) (cells : Fin 192 → Cell → Fq) (seen : List (Form × Fq))
def lapse : Fin 192 × Cell ⊕ Fin 2097152 → Fq
  | .inl x => if D.L.Shown D.t x.1 x.2 then cells x.1 x.2 - truth D V w (.inr x) else 0
  | .inr i => let y := seen.getD i 0; y.2 - (y.1.on (truth D V w) + y.1.2)
def laneMask (l : Fin 3) : Fq := (∑ d ∈ range 8, 45 ^ d * co (cen Q (nth (mask D V w) (18 + 8 * l + d))) 0 : ℤ)
def BadBridge : Prop := ∃ i, (∃ r, ¬ image D V w i r ≡ pr i r [ZMOD modOf i]) ∧ ∀ c : Fin 36, c.val / 4 = i.val →
  ∑ r : Fin 256, D.η c r * (image D V w i r - pr i r) + co (mask D V w (c.natAdd 6)) 0 ≡ 0 [ZMOD modOf i]
def BadLane : Prop := lapse D V w cells seen ≠ 0 ∧
  ∀ l, ∑ y, D.c2.2 l y * lapse D V w cells seen y = laneMask D V w l
def lanes (l : Fin 3) : Form × Fq :=
  ∑ x : Fin 192 × Cell with D.L.Shown D.t x.1 x.2, D.c2.2 l (.inl x) • (one (.inr x), cells x.1 x.2) +
    ∑ i : Fin 2097152, D.c2.2 l (.inr i) • seen.getD i 0
def Inside (f : Form) : Prop := ∀ v, f.1 v ≠ 0 → v.elim (·.1.val < D.L.cts) (·.1.val < D.L.pairs.length)
def First : Prop := ∀ f : Field G, f.step = 1 → D.V f = V f ∧ In f.stride (V f)
def Two : Prop := ∃ c c' z z', challenge c ≠ challenge c' ∧ Answers D (challenge c) z ∧ Answers D (challenge c') z'
structure Claims (γ : O) (z : Part G → O) (lk : Fin 1 → O) : Prop where
  opening : Opening D V γ z
  lk_eq : ∀ r, Cong Q (γ * lk r) (z (.lk r))
  ko : ∀ r, size (z (.lk r)) ≤ 256 * (27 * 2 ^ 45) ∧
    ∃ e, size e ≤ 256 * (27 * 2 ^ 45) ∧ Cong QK e (γ * D.V (.line (.ko r)) - D.plain z (.ko r))
  bridge : ∀ c : Fin 36, c.val < 12 → Cong (Relation.cl (G := G) c).mod (D.V (.line (.cl c)))
    (D.Ξ c (fun g => mask D V w (g.castAdd 36)) (full D V w) 0 0 + mask D V w (c.natAdd 6))
  lane : ∀ c : Fin 36, 12 ≤ c.val → Cong Q (D.V (.line (.cl c))) (D.Ξ c 0 0 (w .sk) lk + mask D V w (c.natAdd 6))
def Short : Prop := ∀ i, 25 * fullLen D V w i ≤ 128 ^ 2 * theta i

def Fraction : Prop := ∀ (G : Setup) (D : Scene G) j V, Fit D j → (∀ f : Field G, f.step = 1 → In f.stride (V f)) →
  ∃ w, Opens D V w
def HonestKeys : Prop := ∀ (G : Setup) (D : Scene G) j V w γ z i x, Fit D j → Opens D V w → Opening D V γ z →
  i ∈ D.t.old → Small i x → (∀ e, V (.line (.ua i e)) = D.first x 0 (.line (.ua i e))) →
  ∀ e, Cong Q (w (.rk i e)) (x.w (.rk i e))
def Subtracts : Prop := ∀ (G : Setup) (D : Scene G) j V w, Fit D j → First D V → Opens D V w → Two D →
  ∃ γ z lk, Claims D V w γ z lk
def Projects : Prop := ∀ (G : Setup) (D : Scene G) j V w γ z lk pr, Fit D j → Claims D V w γ z lk → E2 D.T pr →
  D.E6 pr → ¬ Bad1 D V w → ¬ BadBridge D V w pr → Short D V w
def Reading : Prop := ∀ (G : Setup) (D : Scene G) j V w γ z x k, Fit D j → Opens D V w → Opening D V γ z → Short D V w →
  Small j x → (∀ e, V (.line (.ua j e)) = D.first x 0 (.line (.ua j e))) → D.Reads j V (D.first x) k →
  k = (cen QK (w .sk) - x.w .sk, cen QK (w .uk) - x.w .uk)
def Goodness : Prop := ∀ (G : Setup) (D : Scene G) V w x, Cong Q (cen QK (w .sk)) (w .sk) → Short D V w → Narrow D x →
  let v := D.rest V (D.first x) (cen QK (w .sk) - x.w .sk, cen QK (w .uk) - x.w .uk)
  D.Good v ∧ ∀ k ∈ D.cts, v (.ph k) = phases D V w k - D.phase x k
def Squares : Prop := ∀ (G : Setup) (D : Scene G) j V w γ z lk, Fit D j → First D V → Opens D V w →
  Claims D V w γ z lk → Short D V w → D.E1 → ∀ r, Cong Q (lk r) (D.Ω r - w .sk * w .sk)
def Lanes : Prop := ∀ (G : Setup) (D : Scene G) j V w γ z lk cells seen, Fit D j → First D V → Claims D V w γ z lk →
  Short D V w → (∀ r, Cong Q (lk r) (D.Ω r - w .sk * w .sk)) → D.lane = lanes D cells seen →
  (∀ y ∈ seen, Inside D y.1) → D.E7 → ∀ l, ∑ y, D.c2.2 l y * lapse D V w cells seen y = laneMask D V w l
structure Passed (j : Party G) (x : FirstDraws G) (kept : Kept G) : Prop where
  first : First D V
  own : ∀ e, V (.line (.ua j e)) = D.first x 0 (.line (.ua j e))
  opens : Opens D V w
  coin1 : ¬ Bad1 D V w
  coin2 : ¬ BadBridge D V w pr ∧ ¬ BadLane D V w kept.cells kept.seen
  two : Two D
  lane : D.lane = lanes D kept.cells kept.seen
  seen : kept.seen.length ≤ 2097152 ∧ ∀ y ∈ kept.seen, Inside D y.1
  shares : ∀ y, kept.σ (.inl y) = cell (D.phase x y.1) y.2
  tests : D.E1 ∧ E2 D.T pr ∧ D.E6 pr ∧ D.E7
def Core : Prop := ∀ (G : Setup) (D : Scene G) j V w pr x kept k, Fit D j → Small j x → Narrow D x →
  Passed D V w pr j x kept → D.Reads j V (D.first x) k → D.Sound V (D.first x) (some k) kept

def odds (p : Coins G → Prop) : ℝ≥0∞ := mean (PMF.uniformOfFintype (Coins G)) fun c => if p c then 1 else 0
def Projection : Prop := ∀ (ι : Type) [Fintype ι] (M : ℕ) (b : ℝ) (v : ι → ℤ) (y : Fin 256 → ℤ), 0 < b → 4 * b ≤ M →
  b ^ 2 ≤ (∑ i, (v i : ZMod M).valMinAbs ^ 2 : ℤ) →
  mean (PMF.uniformOfFintype (Fin 256 → ι → Fin 4)) (fun u =>
    if (∑ r, ((∑ i, ![0, 0, 1, -1] (u r i) * v i + y r : ℤ) : ZMod M).valMinAbs ^ 2 : ℤ) ≤ 25 * b ^ 2 then 1 else 0) ≤
  pow2 (-136.66)
def FirstCoin : Prop := ∀ (G : Setup) (D : Scene G) V w, D.T ≤ 128 →
  odds (fun c => Bad1 { D with c1 := c.1 } V w) ≤ 3 * pow2 (-136.66)
def SecondCoin : Prop := ∀ (G : Setup) (D : Scene G) V w pr cells seen,
  odds (fun c : Coins G => BadBridge { D with c2 := c.2.1 } V w pr ∨ BadLane { D with c2 := c.2.1 } V w cells seen) ≤
    3 / π2 ^ 4 + 1 / q ^ 3
def ThirdCoin : Prop := ∀ (G : Setup) (p : O → Prop),
  odds (fun c : Coins G => p (challenge c.2.2) ∧ ∀ c', p (challenge c') → challenge c' = challenge c.2.2) ≤
    1 / (Nat.choose 128 32 * 2 ^ 32 : ℕ)
def Total : Prop := 3 * pow2 (-136.66) + (3 / π2 ^ 4 + 1 / q ^ 3) + 1 / (Nat.choose 128 32 * 2 ^ 32 : ℕ) ≤ pow2 (-130.74)
def Drawn : Prop := ∀ (G : Setup) (j : Party G), (∀ x ∈ (lawD false (drawn j)).support, Small j x) ∧
  ∀ D : Scene G, mean (lawD false (drawn j)) (fun x => if Narrow D x then 0 else 1) ≤ long false D.s
def Flow : Prop := Fraction → Core → FirstCoin → SecondCoin → ThirdCoin → Total → Drawn → Soundness
end Moulin.Engine.Sound
