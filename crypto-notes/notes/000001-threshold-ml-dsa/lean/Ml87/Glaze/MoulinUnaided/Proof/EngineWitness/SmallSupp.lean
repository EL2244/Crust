import Ml87.Glaze.Moulin.Proof.Engine.BaseEach
import Ml87.Glaze.Moulin.Proof.Engine.BaseSampler
-- A copy of `MoulinUnaided.Proof.EngineWitness.SmallSupp`, cut to what is used here, with no constant changed.
open Common.Coin Shared.Games.Engine Moulin.Engine Moulin.Sampler
noncomputable section
namespace MoulinUnaided.Engine.Witness.Small.Table
open Classical Finset
open Moulin.Sampler (c m r)
open Shared.Games.Engine (sizeOf signed one_le_Z r_pos draw_zero draw_apply c_succ c_anti size_low size_high)
variable {s : ℝ} {K n : ℕ}
theorem two_c_lt : 2 * c s K n 1 < 256 ^ n := by
  have hZ : 1 ≤ Moulin.Sampler.Z s K := one_le_Z
  have hsum : (∑ k ∈ Icc 1 K, r s k) = (Moulin.Sampler.Z s K - 1) / 2 := by unfold Moulin.Sampler.Z; ring
  have hp : (0 : ℝ) < 256 ^ n := by positivity
  have h1 : (c s K n 1 : ℝ) ≤ 256 ^ n * ((Moulin.Sampler.Z s K - 1) / 2) / Moulin.Sampler.Z s K := by
    unfold c; push_cast
    calc ∑ j ∈ Icc 1 K, (m s K n j : ℝ) ≤ ∑ j ∈ Icc 1 K, 256 ^ n * r s j / Moulin.Sampler.Z s K :=
          sum_le_sum fun j _ => Nat.floor_le (div_nonneg (mul_nonneg hp.le (r_pos j).le) (by linarith))
      _ = _ := by rw [← sum_div, ← mul_sum, hsum]
  have h2 : 256 ^ n * ((Moulin.Sampler.Z s K - 1) / 2) / Moulin.Sampler.Z s K < 256 ^ n / 2 := by
    rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith
  have h3 : (2 * (c s K n 1 : ℝ)) < 256 ^ n := by linarith
  exact_mod_cast h3
theorem zero_mem_draw : (0 : ℤ) ∈ (Moulin.Sampler.draw s K n).support := by
  rw [PMF.mem_support_iff, draw_zero, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  have h : (0 : ℝ) < ((256 ^ n - 2 * c s K n 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt two_c_lt
  positivity
theorem one_mem_draw (hK : 1 ≤ K) (hm : Moulin.Sampler.Z s K ≤ 256 ^ n * r s 1) : (1 : ℤ) ∈ (Moulin.Sampler.draw s K n).support := by
  have hm1 : 1 ≤ m s K n 1 := by
    unfold m; rw [Nat.one_le_floor_iff, le_div_iff₀ (by linarith [one_le_Z (s := s) (K := K)])]; linarith
  have hc : c s K n 1 = m s K n 1 + c s K n 2 := c_succ hK
  have hlt : 2 * c s K n 2 < 256 ^ n := by have := two_c_lt (s := s) (K := K) (n := n); omega
  have hsz : Shared.Games.Engine.sizeOf s K n (c s K n 2) = 1 := by
    by_cases h0 : Shared.Games.Engine.sizeOf s K n (c s K n 2) = 0
    · have := size_low (s := s) (K := K) (n := n) (c s K n 2); rw [h0, zero_add] at this; omega
    · have a := size_high (s := s) (K := K) (n := n) (c s K n 2) h0
      by_contra h1
      have := c_anti (s := s) (K := K) (n := n) (show 2 ≤ Shared.Games.Engine.sizeOf s K n (c s K n 2) by omega); omega
  rw [PMF.mem_support_iff, draw_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  have : 0 < #{x ∈ range (256 ^ n) | signed s K n x = 1} := by
    refine card_pos.2 ⟨2 * c s K n 2, mem_filter.2 ⟨mem_range.2 hlt, ?_⟩⟩
    unfold signed; rw [if_neg (by omega), Nat.mul_div_cancel_left _ two_pos, hsz]; rfl
  have h : (0 : ℝ) < (#{x ∈ range (256 ^ n) | signed s K n x = 1} : ℝ) := by exact_mod_cast this
  positivity
theorem one_mem_small : (1 : ℤ) ∈ (Moulin.Sampler.draw 4.2 48 16).support := by
  refine one_mem_draw (by norm_num) ?_
  have hr (k : ℕ) : r 4.2 k ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
  have hZ : Moulin.Sampler.Z 4.2 48 ≤ 97 := by
    have := sum_le_sum (s := Icc 1 48) fun k _ => hr k
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul] at this
    unfold Moulin.Sampler.Z; norm_num at this ⊢; linarith
  have h1 : (1 : ℝ) / 2 ≤ r 4.2 1 := le_trans (by norm_num) (Real.add_one_le_exp _)
  nlinarith [show (256 : ℝ) ^ 16 ≥ 194 by norm_num]
theorem zero_mem_value {p : PMF ℤ} (hp : (0 : ℤ) ∈ p.support) (ws : List ℕ) :
    (0 : ℤ) ∈ (value p ws).support := by
  suffices h : ∀ acc : PMF ℤ, (0 : ℤ) ∈ acc.support →
      (0 : ℤ) ∈ (ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; pure (v + k * x)) acc).support from
    h _ (by simp [show (pure 0 : PMF ℤ) = PMF.pure 0 from rfl])
  induction ws with
  | nil => exact fun _ h => h
  | cons k ws ih =>
    refine fun acc h => ih _ ((PMF.mem_support_bind_iff _ _ _).2 ⟨0, h, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, hp, ?_⟩⟩)
    exact (PMF.mem_support_pure_iff _ _).2 (by simp)
end MoulinUnaided.Engine.Witness.Small.Table
namespace MoulinUnaided.Engine.Witness.Small
open Classical Finset
variable {G : Setup} {Q' α β ι : Type} {R : Q' → Type} {a : (x : Q') → PMF (R x)}
attribute [local irreducible] poly co In elt

def Can (a : (x : Q') → PMF (R x)) (p : Prog Q' R α) (v : α) : Prop := v ∈ (lawOf a p).support
theorem Can.pure (v : α) : Can a (Pure.pure v) v := by rw [Can, lawOf_pure]; exact (PMF.mem_support_pure_iff _ _).2 rfl
theorem Can.of_eq {v v' : α} (h : v' = v) : Can a (Pure.pure v) v' := h ▸ Can.pure v'
theorem Can.bind {p : Prog Q' R α} {f : α → Prog Q' R β} (v : α) {w : β} (h : Can a p v) (h' : Can a (f v) w) :
    Can a (p >>= f) w := by
  rw [Can, lawOf_bind]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨v, h, h'⟩
theorem Can.family [Fintype ι] {p : ι → Prog Q' R α} {v : ι → α} (h : ∀ i, Can a (p i) (v i)) : Can a (Moulin.Engine.family p) v :=
  (mem_support_family a).2 h
theorem Can.unif [Fintype α] [Nonempty α] (v : α) : Can a (Common.Coin.unif α) v := by
  rw [Can, lawOf_unif]; exact PMF.mem_support_uniformOfFintype v
theorem Can.below {N : ℕ} {z : ℤ} (h : 0 ≤ z ∧ z < N) : Can a (Moulin.Engine.below N) z := by
  rw [Can, PMF.mem_support_iff, lawOf_below a (by omega), if_pos h]; simp
theorem Can.elt {d : ℕ} (hd : 0 < d) {p : Prog Q' R ℤ} {x : O} (hx : In d x) (h : ∀ i < 16384, Can a p (co x i)) :
    Can a (Moulin.Engine.elt d p) x := by
  rw [Can, PMF.mem_support_iff, lawOf_elt a hd, if_pos hx, prod_ne_zero_iff]
  exact fun i _ => h _ (((Nat.mul_lt_mul_left hd).2 i.isLt).trans_le (Nat.mul_div_le _ _))
theorem Can.elt_zero {d : ℕ} (hd : d ∣ 16384) {p : Prog Q' R ℤ} (h : Can a p 0) : Can a (Moulin.Engine.elt d p) 0 :=
  Can.elt (pos_of_dvd16384 hd) (In_zero hd) fun i _ => by rwa [co_zero]
theorem can_draw_zero (l : Moulin.Engine.Dist) : Can (portLaw false) (Moulin.Engine.draw (G := G) l) 0 := by
  rw [Can, ← lawD_eq, lawD_draw]
  cases l with
  | small => rw [Dist.pmf_small]; exact Table.zero_mem_draw
  | wide i last => rw [Dist.pmf_wide]; exact Table.zero_mem_value Table.zero_mem_draw _
  | around s c => rw [← lawOf_built (portLaw (G := G) false)]; exact Can.pure 0
theorem can_draw_one : Can (portLaw false) (Moulin.Engine.draw (G := G) .small) 1 := by
  rw [Can, ← lawD_eq, lawD_draw, Dist.pmf_small]; exact Table.one_mem_small
theorem can_cube_zero {Λ : ℕ} (h : 0 < Λ) : Can (portLaw false) (interval (G := G) Λ) 0 := by
  rw [Can, PMF.mem_support_iff, lawOf_cube _ h, if_pos (by omega)]
  exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
end MoulinUnaided.Engine.Witness.Small
