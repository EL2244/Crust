import SeedEngine.Specified.Proof.StringsRead
import SeedEngine.Specified.Proof.StringsSpare
/-! The claims on values from strings of bytes. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Strings
open scoped ENNReal

theorem even : Even := fun _ _ _ _ _ _ _ _ fits => read_even fits

theorem nearly : Nearly := fun Tail V _ _ _ _ c e v fits => by
  rw [← mean_ind_toReal]
  exact near_of_fallback (c.read e) c.Short (read_even fits) v fun u t h => by simp only [Course.read, if_neg h]

theorem runsOut : RunsOut := fun Tail _ c n b s ρ h hρ => by
  have : Nonempty Tail := ⟨c.cut.symm fun _ _ => 0⟩
  have p : (0 : ℝ) < Fintype.card Tail := Nat.cast_pos.2 Fintype.card_pos
  have one (k : Fin c.parts) : mean (unif Tail) (fun t => ind (c.values t k = none)) ≤
      (n + s).choose (s + 1) * .ofReal ρ ^ (s + 1) := by
    obtain ⟨a, l, ok⟩ := h k
    rw [mean_part]
    cases e : c.rules k with
    | nil => simp [readOn_nil]
    | cons d ds =>
      have ⟨o, hb, _⟩ := ok d (e ▸ List.mem_cons_self)
      exact none_le _ _ _ n s (e ▸ a) ((Nat.le_mul_of_pos_left _ (o.1.trans_le hb)).trans l) l (e ▸ ok)
  have all := (mean_ind_exists_le univ (unif Tail) fun k t => c.values t k = none).trans (sum_le_card_nsmul _ _ _ fun k _ => one k)
  have := ENNReal.toReal_mono (by rw [nsmul_eq_mul]; finiteness) all
  simp only [mem_univ, true_and, mean_ind_toReal, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ] at this
  rw [← div_le_iff₀ p]
  convert this <;> rfl

theorem followed : Followed := fun G X ι _ J ε h f => by
  refine ⟨fun x y k => ⟨fun r => ?_, fun b => ?_⟩, univ.biUnion fun i => {t | (J i).Short t}, ?_, fun x y k t ht => ?_⟩
  · obtain ⟨i, e, fits, q⟩ := (f x y k).1 r
    rw [q]; exact read_even fits
  · obtain ⟨i, e, fits, q⟩ := (f x y k).2 b
    rw [q]; exact read_even fits
  · refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    rw [Nat.cast_sum, mul_assoc, ← card_univ, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ => h i
  · have n (i) : ¬ (J i).Short t := fun s => ht (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, s⟩⟩)
    refine ⟨fun r u => ?_, fun b u => ?_⟩
    · obtain ⟨i, e, -, q⟩ := (f x y k).1 r
      simp only [q, Course.read, if_neg (n i)]
    · obtain ⟨i, e, -, q⟩ := (f x y k).2 b
      simp only [q, Course.read, if_neg (n i)]

theorem spared' : Spared := fun k m b n _ _ h => by
  rw [← Nat.cast_mul, ← mean_refused _ h]
  exact near_of_fallback (spare k m) (Refused (k * m)) (spare_even k m h _) 0 fun u _ c => spare_same k m u 0 c

theorem sparedAll : SparedAll := fun ι Raw Rest V _ _ _ _ _ k m b n _ h cut e => by
  let X (i : ι) := Fin (n i + 1) → Fin (2 ^ b i)
  have : Finite Rest := .of_injective (fun r => cut.symm (fun _ _ => 0, r)) fun r r' c => by simpa using c
  have := Fintype.ofFinite Rest
  have : Nonempty Rest := ⟨(cut (Classical.arbitrary _)).2⟩
  have a : (unif Raw).map (fun t => (cut t).1) = (unif (∀ i, ZMod (m i) × X i)).map fun y i => (y i).2 := by
    rw [unif_pi_map (fun i => Prod.snd) fun i => unif_snd]
    refine ext_mean fun g => ?_
    rw [mean_map, mean_unif_congr cut fun y => g y.1]
    simp only [mean_unif_prod, mean_const]
    rfl
  have a' : unif V = (unif (∀ i, ZMod (m i) × X i)).map fun y => e fun i => spare (k i) (m i) (y i) := by
    rw [← unif_map_equiv e, ← unif_pi_map (fun i => spare (k i) (m i)) fun i => spare_even (k i) (m i) (h i).2 _, PMF.map_comp]
    rfl
  have a'' : ((unif Raw).map fun t => e fun i => spared (k i) (m i) ((cut t).1 i)) =
      (unif (∀ i, ZMod (m i) × X i)).map fun y => e fun i => spare (k i) (m i) (0, (y i).2) := by
    have := congrArg (PMF.map fun x : ∀ i, X i => e fun i => spared (k i) (m i) (x i)) a
    rwa [PMF.map_comp, PMF.map_comp] at this
  rw [a', a'']
  refine (statDist_map_map ..).trans ?_
  simp only [← Nat.cast_mul, ← mean_refused _ (h _).2]
  rw [← ENNReal.toReal_sum fun i _ => mean_ind_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => mean_ind_ne_top _ _) ?_
  rw [← mean_ind]
  refine (mean_ind_mono _ (E' := fun y => ∃ i ∈ univ, Refused (k i * m i) (y i).2) fun y _ ne => ?_).trans
    ((mean_ind_exists_le _ _ _).trans (sum_le_sum fun i _ => le_of_eq ?_))
  · exact by_contra fun c => ne (congrArg e (funext fun i => spare_same _ _ _ _ fun r => c ⟨i, mem_univ _, r⟩))
  · rw [mean_unif_at (A := fun i => ZMod (m i) × X i) i fun y => ind (Refused (k i * m i) y.2), mean_unif_prod]
    exact mean_const (unif (ZMod (m i))) (mean (unif (X i)) fun y => ind (Refused (k i * m i) y))

/-- Many values with the factor one. -/
theorem sparedAll_one (ι Raw Rest V : Type) [Fintype ι] [Fintype Raw] [Nonempty Raw] [Fintype V] [Nonempty V] (m b n : ι → ℕ)
    [∀ i, NeZero (m i)] (h : ∀ i, m i ≤ 2 ^ b i) (cut : Raw ≃ ((i : ι) → Fin (n i + 1) → Fin (2 ^ b i)) × Rest)
    (e : ((i : ι) → ZMod (m i)) ≃ V) : statDist ((unif Raw).map fun t => e fun i => spared 1 (m i) ((cut t).1 i)) (unif V) ≤
      ∑ i, (1 - (m i : ℝ) / 2 ^ b i) ^ (n i + 1) := by
  simpa only [Nat.cast_one, one_mul] using
    sparedAll ι Raw Rest V (fun _ => 1) m b n (fun i => ⟨le_rfl, (one_mul _).trans_le (h i)⟩) cut e

set_option exponentiation.threshold 600 in
theorem stringFigures : StringFigures := by
  refine ⟨?_, fun n => ?_, by norm_num, by norm_num [q], by norm_num⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, Rule.Ok, Rule.refusal, Rule.belowQ, Rule.belowP, Rule.element, Rule.exponent, q]
    norm_num
  · have a : ((n + (n + 64)).choose (n + 64 + 1) : ℝ) ≤ 2 ^ (n + (n + 64)) := by exact_mod_cast Nat.choose_le_two_pow _ _
    refine (mul_le_mul_of_nonneg_right a (by positivity)).trans_lt ?_
    rw [one_div_pow, ← pow_mul, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_lt_pow_right₀ one_lt_two (by omega)

end SeedEngine.Specified.Proof
