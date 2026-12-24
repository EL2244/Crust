import MoulinMajority.Counted.Proof.Programs.BackDithCode
import MoulinMajority.Adaptive.OnBytes.Model.Reduction
/-! # Four streams that give stated wide masks

A wide mask is a sum of 13 base draws, each times its weight. It lies in a range shorter than P, so its value mod P fixes the sum. Each row of 13 words is
drawn among the rows with that sum, word by word, from the counts of rows. -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code.Wide
open Classical Finset Common MoulinMajority MoulinMajority.Counted.Programs.Back
open MoulinMajority.Counted.Programs (long)
open Moulin.Engine (nth)

/-- 155 times the sum of the weights. -/
abbrev mid : ℕ := 1702482805115
/-- The sum of levels that a value mod P asks for. -/
def need (x : Twin) : ℕ := (x.1.val + mid) % Moulin.P
def rowSum (s : Stream) (i : ℕ) : ℕ := ∑ l ∈ range 13, rung l * lev (cls (word 16 s (i * 13 + l)))
/-- Some streams give v. -/
def Solved (v : Vals) : Prop := (∀ n < 1301, 0 < ways rung 13 (need (v n)) 312 ∧ need (v n) % q = ((v n).2.val + mid) % q) ∧
  ∀ n < long, (v (n + 1301)).1.val + (v (n + 1301)).2.val = 0
/-- A row with sum Y where b holds, and else any row. -/
def rowLaw (b : Prop) (Y : ℕ) : PMF (Fin 13 → ℕ) :=
  if b then Counted.Programs.Back.walk (nextWord rung) (nextSum rung) 13 (13, Y) else each 13 fun _ => Counted.Programs.Back.below (2 ^ 128)
def strLaw (b : Prop) (v : Vals) (j : ℕ) : PMF Stream := (each 328 fun i => rowLaw (b ∧ 4 * i + j < 1301) (need (v (4 * i + j)))).bind fun a =>
  (unif Stream).map (lay 16 (328 * 13) (rowsOf a))

theorem flat_row {b : Prop} {Y : ℕ} (h : b → 0 < ways rung 13 Y 312) : ∃ c, Flat (rowLaw b Y)
    (fun X => (∀ i, X i < 2 ^ 128) ∧ (b → ∑ i : Fin 13, rung (13 - 1 - i) * lev (cls (X i)) = Y)) c := by
  rw [rowLaw]; split_ifs with e
  · exact ⟨_, (flat_walk (h e).ne').congr fun X => by simp only [Reach, e, true_imp_iff]⟩
  · exact ⟨_, (flat_each 13 _ (fun _ x => x < 2 ^ 128) _ fun _ x => (below_apply (by norm_num) x).trans (by congr)).congr fun X => by simp only [e, false_imp_iff, and_true]⟩
theorem rowSum_eq (s : Stream) (i : ℕ) : ∑ l : Fin 13, rung (13 - 1 - l) * lev (cls (word 16 s (i * 13 + (13 - 1 - l)))) = rowSum s i := by
  rw [rowSum, ← sum_range_reflect, sum_range]
theorem flat_str {b : Prop} {v : Vals} (j : ℕ) (h : b → ∀ n < 1301, 0 < ways rung 13 (need (v n)) 312) :
    ∃ c, Flat (strLaw b v j) (fun s => ∀ i, b ∧ 4 * i + j < 1301 → rowSum s i = need (v (4 * i + j))) c := by
  choose k hk using fun i : Fin 328 => flat_row fun e : b ∧ 4 * i + j < 1301 => h e.1 _ e.2
  obtain ⟨c, e⟩ := flat_lay (w := 16) (W := 328 * 13) (flat_each 328 _ _ k hk) (by norm_num) rowsOf (fun f i j => f (i * 13 + (13 - 1 - j)))
    (fun f g e => funext₂ fun i j => e _ (by omega))
    (fun f n hn => by rw [rowsOf, dif_pos (row_at hn)]; exact congrArg f (by simp only; omega))
    (fun a => funext₂ fun i j => by
      rw [rowsOf, dif_pos (row_at (by omega))]; exact congrArg₂ a (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega)))
    fun a t n hn => by rw [rowsOf, dif_pos (row_at hn)]; exact ((t _).1 _).trans_le (by norm_num)
  exact ⟨c, e.congr fun s => ⟨fun g i hi => (rowSum_eq s i).symm.trans ((g ⟨i, by omega⟩).2 hi),
    fun g i => ⟨fun _ => (word_lt s _).trans_le (by norm_num), fun hi => (rowSum_eq s i).trans (g i hi)⟩⟩⟩

theorem rowSum_le (s : Stream) (i : ℕ) : rowSum s i ≤ 2 * mid :=
  (sum_le_sum fun l _ => Nat.mul_le_mul_left (rung l) (lev_le (cls_lt _))).trans (by decide +kernel)
theorem draw_eq (s : ℕ → Stream) (n : ℕ) : drawGa s (13, 0) n = rowSum (s (n % 4)) (n / 4) - (mid : ℤ) := by
  have a : ∀ l < 13, (Moulin.Sampler.weights 13 0).getD l 0 = rung l := by decide +kernel
  have b : mid = ∑ l ∈ range 13, rung l * 155 := by decide +kernel
  refine (wsum_range (Moulin.Sampler.weights 13 0) fun l => gaussAt (s (n % 4)) (n / 4 * 13 + l)).trans ?_
  rw [b, rowSum, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l hl => by rw [a l (mem_range.1 hl), gauss_lev]; push_cast; ring
theorem cast_iff {m : ℕ} [NeZero m] (y : ℕ) (x : ZMod m) : ((y - (mid : ℤ) : ℤ) : ZMod m) = x ↔ y % m = (x.val + mid) % m := by
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, ZMod.natCast_zmod_val, ← sub_eq_iff_eq_add]; push_cast; rfl
theorem twin_iff {y : ℕ} (h : y ≤ 2 * mid) (x : Twin) : ((y - (mid : ℤ) : ℤ) : Twin) = x ↔ y = need x ∧ need x % q = (x.2.val + mid) % q := by
  rw [Prod.ext_iff, Prod.fst_intCast, Prod.snd_intCast, cast_iff, cast_iff, Nat.mod_eq_of_lt (h.trans_lt (by norm_num)), ← need]
  exact and_congr_right fun e => by rw [e]
theorem wide_iff {v : Vals} (h : ∀ i, long ≤ i → v i = 0) (s : Fin 4 → Stream) : wideOf s = v ↔
    Solved v ∧ ∀ j : Fin 4, ∀ i : ℕ, 4 * i + j < 1301 → rowSum (s j) i = need (v (4 * i + j)) := by
  have key (n : ℕ) (e : n < 1301) : wideOf s n = v n ↔ rowSum (s (.ofNat 4 n)) (n / 4) = need (v n) ∧ need (v n) % q = ((v n).2.val + mid) % q := by
    rw [wideOf, if_pos e, draw_eq, twin_iff (rowSum_le ..), Byte.nth_of_lt s (Nat.mod_lt n (by decide))]; rfl
  constructor
  · intro g
    refine ⟨⟨fun n e => ⟨?_, ((key n e).1 (congrFun g n)).2⟩, fun n _ => by rw [← g, wideOf, if_neg (by omega)]; rfl⟩, fun j i e => ?_⟩
    · exact Nat.pos_of_ne_zero (ways_ne ⟨fun l => (word_lt _ _).trans_le (by norm_num), (rowSum_eq ..).trans ((key n e).1 (congrFun g n)).1⟩)
    · have := ((key _ e).1 (congrFun g _)).1
      rwa [show Fin.ofNat 4 (4 * i + j) = j from Fin.ext (by simp only [Fin.val_ofNat]; omega), show (4 * i + j) / 4 = i by omega] at this
  · rintro ⟨⟨a, b⟩, c⟩
    funext n
    by_cases e : n < 1301
    · have := c (.ofNat 4 n) (n / 4)
      rw [Fin.val_ofNat, Nat.div_add_mod] at this
      exact (key n e).2 ⟨this e, (a n e).2⟩
    · rw [wideOf, if_neg e]
      by_cases e' : n - 1301 < long; swap; · exact (h n (by omega)).symm
      have := b _ e'
      rw [Nat.sub_add_cancel (by omega), Nat.add_eq_zero_iff, ZMod.val_eq_zero, ZMod.val_eq_zero] at this
      exact (Prod.ext this.1 this.2).symm
theorem wide_law (n : ℕ) {v : Vals} (h : ∀ i, long ≤ i → v i = 0) : Cell.law (.wide n v) = each 4 fun j => strLaw (Solved v) v j := by
  choose k hk using fun j : Fin 4 => flat_str (b := Solved v) j fun e n l => (e.1 n l).1
  have F := flat_each 4 _ _ k hk
  rw [Cell.law]
  by_cases e : Solved v
  · exact (F.congr fun s => by simp only [wide_iff h, e, true_and]).given
  · rw [given_none fun s g => e ((wide_iff h s).1 g).1]
    exact Flat.eq (T := fun _ => True) (fun s => (PMF.uniformOfFintype_apply s).trans (if_pos trivial).symm) (F.congr fun s => by simp [e])
end MoulinMajority.Adaptive.OnBytes.Code.Wide
