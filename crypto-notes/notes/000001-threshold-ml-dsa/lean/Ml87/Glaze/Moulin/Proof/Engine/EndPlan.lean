import Ml87.Glaze.Moulin.Engine.Rules
-- A copy of `Moulin.Proof.Engine.EndPlan`, cut to what is used here, with no constant changed.
open Common Common.Coin
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open Moulin.Sampler (w weights)
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β σ Q' : Type} {R : Q' → Type}

def ev (h : (x : Q') → σ → PMF (R x × σ)) : Coin.Prog Q' R α → σ → PMF (α × σ)
  | .ret a, s => .pure (a, s)
  | .coin n k, s => (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => ev h (k i) s
  | .ask x k, s => (h x s).bind fun r => ev h (k r.1) r.2
def Has (h : (x : Q') → σ → PMF (R x × σ)) (p : Coin.Prog Q' R α) (μ : PMF α) : Prop := ∀ s, ev h p s = μ.map (·, s)
def top (H : Bytes → Out) (U : Upper F) (δ : Bool → Dist → PMF ℤ) (ent : Bool) :
    (x : Top F) → U.σ → PMF (x.Reply F × U.σ)
  | .base x, u => distM H (U.answer x u)
  | .draw e l, u => (δ e l).map (·, u)
  | .enter v e, u => if ent then distM H (U.enter v e u) else .pure (none, u)

def cost (κ : Dist → ℝ≥0∞) : PartyProg G α → ℝ≥0∞
  | .ret _ => 0
  | .coin _ k => ⨆ i, cost κ (k i)
  | .ask (.draw l) k => κ l + ⨆ z, cost κ (k z)
  | .ask (.send _) k => ⨆ r, cost κ (k r)
def total (κ : Dist → ℝ≥0∞) : ℝ≥0∞ := 154112 * κ .small + 2883584 * κ (.wide 16 9062201101803) +
  256 * κ (.wide 21 182778553957199204) + 256 * κ (.wide 5 5778) + 256 * κ (.wide 6 0) + 24 * κ (.wide 51 0) +
  1301 * κ (.wide 13 0) + 32768 * κ (.wide 13 28143753123) + 3145728 * κ (.wide 45 0) + 121344 * κ (.wide 3 0) +
  32768 * κ (.wide 15 881438214802)
def Counts : Prop := ∀ κ (G : Setup) (D : Scene G) j,
  cost κ (drawn j) + ⨆ x, cost κ (D.party j x).run ≤ total κ
def price : Dist → ℝ≥0∞
  | .small => .ofReal (2 ^ (-100.48 : ℝ))
  | .wide i last => let n : ℝ := (weights i last).length
    if 1 ≤ i ∧ last ≤ w (i + 1) then .ofReal (n * 2 ^ (-104.04 : ℝ) + (n - 1) * 2 ^ (-104.61 : ℝ)) else ⊤
  | .around .. => ⊤
def Built : Prop := (∀ l, price l ≠ ⊤ → ∀ z, l.pmf false z ≤ .ofReal (Real.exp (price l).toReal) * l.pmf true z) ∧
  total price ≤ .ofReal (2 ^ (-75.791 : ℝ))

def Free (m : Bool) : Top F → Prop | .base _ => True | .draw e _ => ¬ (m ∧ e) | .enter .. => ¬ m
inductive Rel (κ : Dist → ℝ≥0∞) (m : Bool) (post : α → ℝ≥0∞ → Prop) : ℝ≥0∞ → Mid F α → Mid F α → Prop
  | ret {b a} : post a b → Rel κ m post b (.ret a) (.ret a)
  | coin {b n k k'} : (∀ i, Rel κ m post b (k i) (k' i)) → Rel κ m post b (.coin n k) (.coin n k')
  | same {b x k k'} : Free m x → (∀ r, Rel κ m post b (k r) (k' r)) → Rel κ m post b (.ask x k) (.ask x k')
  | paid {b b' l k k'} : κ l + b' ≤ b → (∀ z, Rel κ m post b' (k z) (k' z)) →
      Rel κ m post b (.ask (.draw m l) k) (.ask (.draw true l) k')
def Quiet (κ : Dist → ℝ≥0∞) (m : Bool) (p : Mid F α) : Prop := ∀ b, Rel κ m (fun _ b' => b' = b) b p p
def Through : Prop := ∀ κ m (G : Setup) (F : Face G) (α : Type) (ρ : Rules G) s (μ : Mode F) (exact : ℕ → Bool)
  (paid : Finset ℕ) (B : ℝ≥0∞) (𝒜 : Adv F α) i,
  (∀ c < ρ.nb, if c ∈ paid then μ.exact c = m ∧ exact c else exact c = μ.exact c ∧ ¬ (m ∧ μ.exact c)) →
  (∀ u c a v, c < ρ.nb → Quiet κ m (μ.pass u c a v)) →
  (∀ c t j, cost κ (drawn j) + ⨆ x, cost κ (μ.code c (scene ρ s t) j x).run ≤ B) →
  Rel κ m (fun _ _ => True) (#paid * B) (runs ρ s μ 𝒜 i) (runs ρ s { μ with exact := exact } 𝒜 i)
end Moulin.Engine.End
