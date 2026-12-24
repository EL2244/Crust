import Ml87.Glaze.Moulin.Proof.Engine.BaseLaw
import Ml87.Glaze.Moulin.Proof.First.Mean
import Ml87.Glaze.Moulin.Proof.Games.Eng.All
-- A copy of `Moulin.Proof.Engine.BaseSampler`, cut to what is used here, with no constant changed.
open Common Common.Coin Shared.Circuit.Stock Shared.Games Moulin.Base Moulin.Sampler
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
open Moulin.Sampler (weights)
open Shared.Games.Engine (Near)
variable {Q' : Type} {R : Q' → Type} (a : (x : Q') → PMF (R x))

theorem lawOf_table (s : ℝ) (K n : ℕ) : lawOf a (table s K n : Coin.Prog Q' R ℤ) = Sampler.draw s K n := by
  rw [table, lawOf_map, lawOf_unif]; rfl
theorem lawOf_small : lawOf a (Dist.small.built : Coin.Prog Q' R ℤ) = Sampler.draw 4.2 48 16 := lawOf_table a _ _ _
theorem Base.lawOf_foldl (ws : List ℕ) (acc : Coin.Prog Q' R ℤ) :
    lawOf a (ws.foldl (fun acc (k : ℕ) => do pure ((← acc) + k * (← table 13.2 155 16))) acc) =
      ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← Sampler.draw 13.2 155 16; pure (v + k * x))
        (lawOf a acc) := by
  induction ws generalizing acc with
  | nil => rfl
  | cons k ws ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    congr 1
    simp only [lawOf_bind, lawOf_table]
    rfl
theorem lawOf_wide (i last : ℕ) :
    lawOf a ((Dist.wide i last).built : Coin.Prog Q' R ℤ) =
      value (Sampler.draw 13.2 155 16) (weights i last) := by
  rw [Dist.built, Base.lawOf_foldl]; rfl
theorem Dist.pmf_true (l : Dist) : l.pmf true = gauss l.aim.1 l.aim.2 := rfl
theorem Dist.pmf_small : small.pmf false = Sampler.draw 4.2 48 16 := by
  show lawH 0 _ = _; rw [lawH_eq]; exact lawOf_small _
theorem Dist.pmf_wide (i last : ℕ) :
    (wide i last).pmf false = value (Sampler.draw 13.2 155 16) (weights i last) := by
  show lawH 0 _ = _; rw [lawH_eq]; exact lawOf_wide _ i last
theorem lawOf_built (l : Dist) : lawOf a (l.built : Coin.Prog Q' R ℤ) = l.pmf false := by
  cases l with
  | small => rw [lawOf_small, Dist.pmf_small]
  | wide i last => rw [lawOf_wide, Dist.pmf_wide]
  | around s c => rfl

theorem draw_size {s : ℝ} {K n : ℕ} {z : ℤ} (hz : z ∈ (Sampler.draw s K n).support) : z.natAbs ≤ K := by
  rw [PMF.mem_support_iff, Engine.draw_apply] at hz
  obtain ⟨x, rfl⟩ : ∃ x, Engine.signed s K n x = z := by
    by_contra h
    exact hz (by simp [not_exists.1 h])
  have := Engine.size_le (s := s) (K := K) (n := n) (x / 2)
  unfold Engine.signed
  split_ifs <;> simpa using this
theorem Dist.small_size {z : ℤ} (hz : z ∈ (small.pmf false).support) : z.natAbs ≤ 48 := by
  rw [pmf_small] at hz; exact draw_size hz
theorem Base.foldl_size (p : PMF ℤ) (B : ℕ) (hp : ∀ z ∈ p.support, z.natAbs ≤ B) (ws : List ℕ) (acc : PMF ℤ) (b : ℕ)
    (hacc : ∀ z ∈ acc.support, z.natAbs ≤ b) :
    ∀ z ∈ (ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; pure (v + k * x)) acc).support,
      z.natAbs ≤ b + B * ws.sum := by
  induction ws generalizing acc b with
  | nil => simpa using hacc
  | cons k ws ih =>
    intro z hz
    rw [List.foldl_cons] at hz
    have h := ih _ (b + B * k) ?_ z hz
    · rw [List.sum_cons, Nat.mul_add]; omega
    · intro y hy
      simp only [mem_support_bind', mem_support_pure'] at hy
      obtain ⟨v, hv, x, hx, rfl⟩ := hy
      have h1 := hacc v hv
      have h2 := hp x hx
      calc (v + k * x).natAbs ≤ v.natAbs + (k * x).natAbs := Int.natAbs_add_le _ _
        _ = v.natAbs + k * x.natAbs := by rw [Int.natAbs_mul]; simp
        _ ≤ b + B * k := by nlinarith
theorem Dist.wide_size {i last : ℕ} {z : ℤ} (hz : z ∈ ((wide i last).pmf false).support) :
    z.natAbs ≤ 155 * (weights i last).sum := by
  rw [pmf_wide] at hz
  simpa using Base.foldl_size _ 155 (fun z hz => draw_size hz) (weights i last) (pure 0) 0 (fun y hy => by rw [mem_support_pure'.1 hy]; rfl) z hz

theorem Dist.near_small : Near (small.pmf false) small.aim.1 (1 + 2 ^ (-100.48 : ℝ)) := by
  rw [pmf_small]; exact Engine.laws.1
theorem Dist.near_wide {i last : ℕ} (hi : 1 ≤ i) (hl : last ≤ w (i + 1)) :
    Near ((wide i last).pmf false) (wide i last).aim.1
      ((1 + 2 ^ (-104.04 : ℝ)) ^ (weights i last).length * (1 + 2 ^ (-104.61 : ℝ)) ^ ((weights i last).length - 1)) := by
  rw [pmf_wide]; exact Engine.laws.2 i last hi hl
def Dist.Ratio (l : Dist) (F : ℝ) : Prop := ∀ z, l.pmf false z ≤ .ofReal F * l.pmf true z
theorem Dist.ratio_of_near {l : Dist} {F : ℝ} (hc : l.aim.2 = 0) (h : Near (l.pmf false) l.aim.1 F) : l.Ratio F := by
  intro z; rw [pmf_true, hc]; exact h z
theorem Dist.Ratio.mono {l : Dist} {F F' : ℝ} (h : l.Ratio F) (hF : F ≤ F') : l.Ratio F' := fun z =>
  (h z).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hF) zero_le)
end Moulin.Engine
