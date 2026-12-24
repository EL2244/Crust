import Moulin.Proof.Chain.TopBuilt
import Moulin.Proof.Chain.TopJoin
import Moulin.Proof.Signer.U.Plan
noncomputable section
namespace Moulin.Proof.Firm
open Classical Finset Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Common (Gains Sends)
open Common.Hop (Tools)
open Shared.Gauss (selfTarget)
open Common.Hop (chance_nonneg)

theorem looped_pos : 0 < looped := by
  have : (16 / 17 : ℝ) ^ 1024 < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by norm_num)
  exact one_div_pos.2 (sub_pos.2 this)
theorem kept_le (swaps : Swaps) (keys : Keys) (parts : Parts) (loops : Loops) (fresh : Fresh) (solves : Solves) {C : Caps}
    (cap : C.opens ≤ 2 ^ 200) (B : Inner) : (kept C).chance B ≤ swapped ^ C.opens *
      (500 / 131 * (mlwe ((toKey C).run B) + looped ^ C.opens * (selfTarget ((toSis C).run B) + 1 / 2 ^ 256)) +
        Shared.GamesMoulin.Strong.msis ((toShort C).run B) + eKey) := by
  refine (swaps C B).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg swapped_nonneg _))
  have a := (loops C B).trans (mul_le_mul_of_nonneg_left ((fresh C B cap).trans (solves C B)) (pow_nonneg looped_pos.le _))
  linarith [keys C B, parts C B]
theorem core_le (judges : Judges) (guards : Guards) (dithers : Dithers) (tilts : Tilts) (sets : Sets) (backs : Backs)
    {C L} (hG : TheoremG L) (hM : Mixes) (B : Inner) (v : Gains) (hv : v.Bounds Ask.isOra (judge.run B)) {Y : ℝ}
    (hY : (kept C).chance B ≤ Y) : let n := 34 * C.opens + 6; let N := min C.blocks C.opens
    (core C).chance B ≤ eMatrix + dithered ^ (4 * C.blocks) * ((L.s0 ^ N * L.σ ^ C.opens) ^ (1 / 512 : ℝ) *
      ((√(Y + v.freshE 1 n C.opens eCell) + v.freshX 1 n C.opens eCell) ^ 2) ^ (511 / 512 : ℝ) + N * L.eps) := by
  have s0 : 0 ≤ L.s0 := zero_le_one.trans hG.1
  have s1 : 0 ≤ L.σ := zero_le_one.trans hG.2.1
  have a := near_le (chance_nonneg _ _) (sets C _ v hv) ((backs C B).trans hY)
  have b := (tilts C L _ hG hM).trans (add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (chance_nonneg _ _) a (by norm_num)) (by positivity)) le_rfl)
  have c := (dithers C _).trans (mul_le_mul_of_nonneg_left b (pow_nonneg dithered_nonneg _))
  exact (judges C B).trans ((guards C _).trans (by rw [add_comm]; exact add_le_add le_rfl c))

theorem reads_one' (C κ) : (toOne C κ).Reads Call.isOra Call.isOra (fun _ => ()) ansOne id :=
  ⟨(reads_one C κ).host, (reads_one C κ).weigh⟩
theorem reads_core' (C) : (toCore C).Reads Call.isOra Ask.isOra (fun s => (s.1, s.2.1)) ansCore (max · 1) :=
  ⟨(reads_core C).host, (reads_core C).weigh⟩
theorem steps_one {C κ c w} (h : (Chain.toOne C κ).Steps Call.isOra c (fun _ => True) w) :
    (toOne C κ).Steps Call.isOra c (fun _ => True) w := ⟨h.first, h.host, fun _ _ _ => trivial⟩
theorem steps_core {C c w} (h : (Chain.toCore C).Steps Call.isOra c (fun _ => True) w) :
    (toCore C).Steps Call.isOra c (fun _ => True) w := ⟨h.first, h.host, fun _ _ _ => trivial⟩

theorem bound_of (T : Tools) (splits : Splits) (tests : Tests) (moves : Moves) (plants : Plants) (judges : Judges)
    (guards : Guards) (dithers : Dithers) (tilts : Tilts) (sets : Sets) (backs : Backs) (counts : Counts) (swaps : Swaps)
    (keys : Keys) (parts : Parts) (loops : Loops) (fresh : Fresh) (solves : Solves) : Bound := by
  intro C L a hG hM h1 h2 cap B v M hv hs
  refine (splits C B).trans (sum_le_sum fun κ _ => ?_)
  obtain ⟨one', -, core0, core1, -⟩ := profiles C
  obtain ⟨-, w1, m1⟩ := one' κ
  obtain ⟨⟨ans, r3⟩, w3⟩ := counts
  have p1 := T.passes _ _ _ _ _ _ _ _ (toOne C κ) _ _ id (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (reads_one' C κ)).1
  have p2 := T.passes _ _ _ _ _ _ _ _ (toCore C) _ _ (max · 1) (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (reads_core' C)).1
  have p3 := T.passes _ _ _ _ _ _ _ _ judge _ _ id (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r3).1
  have o1 := (T.owns _ _ _ _ _ _ _ _ (toOne C κ) _ _ B M hs).1 _ _ (steps_below (steps_one w1))
  have s1 := p1.2.1 B _ ((T.owns _ _ _ _ _ _ _ _ (toOne C κ) _ _ B M hs).1 _ _ (steps_one m1))
  have v1 := p1.1 ⟨[]⟩ B v _ o1 hv
  have o2 := (T.owns _ _ _ _ _ _ _ _ (toCore C) _ _ _ _ s1).1 _ _ (steps_below (steps_core core0))
  have s2 := p2.2.1 _ _ ((T.owns _ _ _ _ _ _ _ _ (toCore C) _ _ _ _ s1).1 _ _ (steps_core core1))
  have v2 := p2.1 ⟨(0, 0, none)⟩ _ _ _ o2 v1
  have v3 := p3.1 ⟨⟨0, none, [], []⟩⟩ _ _ _ ((T.owns _ _ _ _ _ _ _ _ judge _ _ _ _ s2).1 _ _ w3) v2
  have c := (plants C _).trans (core_le judges guards dithers tilts sets backs hG hM _ _ v3
    (kept_le swaps keys parts loops fresh solves cap _))
  have e : 34 * C.opens + 6 + 34 * (M + 2 + 2 + 2) + 34 * (M + 2) = 34 * C.opens + 68 * M + 278 := by ring
  simp only [Gains.under, id, max_self, zero_mul, mul_zero, add_zero, one_mul, e] at c
  have θ : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  exact (tests C _).trans ((moves C _ a h1 h2).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (chance_nonneg _ _) c θ) (Real.rpow_nonneg (psibar_nonneg a) _))))

theorem miss_small : (16 / 17 : ℝ) ^ 1024 ≤ 1 / 2 ^ 89 := by
  have a : (16 / 17 : ℝ) ^ 23 ≤ 1 / 4 := by norm_num
  have b : (16 / 17 : ℝ) ^ 12 ≤ 1 / 2 := by norm_num
  calc (16 / 17 : ℝ) ^ 1024 = ((16 / 17) ^ 23) ^ 44 * (16 / 17) ^ 12 := by rw [← pow_mul, ← pow_add]
    _ ≤ (1 / 4) ^ 44 * (1 / 2) := by gcongr
    _ = 1 / 2 ^ 89 := by norm_num
theorem looped_small : Looped := fun n hn => by
  have m := miss_small
  have p : (0 : ℝ) ≤ (16 / 17) ^ 1024 := by positivity
  generalize hx : (16 / 17 : ℝ) ^ 1024 = x at m p
  have x1 : x ≤ 1 := m.trans (by norm_num)
  have hn' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have low : 1 - 1 / 2 ^ 25 ≤ (1 - x) ^ n := by
    refine le_trans ?_ (one_add_mul_le_pow (a := -x) (by linarith) n)
    have : n * x ≤ 2 ^ 64 * (1 / 2 ^ 89) := mul_le_mul hn' m p (by positivity)
    norm_num at this ⊢; linarith
  rw [looped, hx, div_pow, one_pow, div_le_iff₀ (lt_of_lt_of_le (by norm_num) low)]
  refine le_trans (by norm_num) (mul_le_mul_of_nonneg_left low (by positivity))
end Moulin.Proof.Firm
