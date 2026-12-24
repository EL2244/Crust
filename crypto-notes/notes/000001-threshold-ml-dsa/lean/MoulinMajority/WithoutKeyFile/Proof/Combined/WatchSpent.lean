import MoulinMajority.WithoutKeyFile.Proof.Combined.WatchShort
open Common Moulin MoulinMajority.Byte
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority.WithoutKeyFile
open Moulin.Engine (nth)
open scoped ENNReal
set_option exponentiation.threshold 3100

def window (w start N : ℕ) (hw : start + w * N ≤ 2 ^ 25) (s : Stream) : Fin N → Fin w → Fin 256 :=
  fun i b => s ⟨start + (w * i + b), by have := i.2; have := b.2; nlinarith⟩
theorem window_law (w start N : ℕ) (hw : start + w * N ≤ 2 ^ 25) :
    (unif Stream).map (window w start N hw) = unif (Fin N → Fin w → Fin 256) := by
  let e : Fin N × Fin w → Fin (2 ^ 25) := fun x => ⟨start + (w * x.1 + x.2), by have := x.1.2; have := x.2.2; nlinarith⟩
  have he : e.Injective := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ h
    have h' : w * (i : ℕ) + b = w * i' + b' := Nat.add_left_cancel (congrArg Fin.val h)
    have hw0 : 0 < w := Nat.pos_of_ne_zero fun h0 => by subst h0; exact b.elim0
    have e1 : (b : ℕ) = b' := by
      have := congrArg (· % w) h'; simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt b.2, Nat.mod_eq_of_lt b'.2] at this; exact this
    have e2 : (i : ℕ) = i' := by
      rw [e1] at h'; exact Nat.eq_of_mul_eq_mul_left hw0 (by omega)
    rw [Fin.ext e2, Fin.ext e1]
  let C : (Fin N × Fin w → Fin 256) ≃ (Fin N → Fin w → Fin 256) := Equiv.curry _ _ _
  have key : window w start N hw = C ∘ fun s x => s (e x) := rfl
  rw [key, ← PMF.map_comp, marginal e he, Shared.Circuit.Base.uniform_map_equiv]
theorem read_window {w start N : ℕ} (hw : start + w * N ≤ 2 ^ 25) (s : Stream) (bits : ℕ) (i : Fin N) :
    integer (s.read (start + w * i) w) % 2 ^ bits = wordOf bits w (window w start N hw s i) := by
  refine congrArg (· % 2 ^ bits) ?_
  rw [Stream.read, integer_range, Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [nth_of_lt s (by have := i.2; have := j.2; nlinarith)]
  simp only [window, add_assoc]
theorem kept_ge (g : ℕ → ℕ) (m N n : ℕ) (h : N ≤ n) : #{i : Fin N | g i < m} ≤
    ((((List.range n).map fun i => (g i, i)).filter (·.1 < m)).filter (·.2 < N)).length := by
  rw [List.filter_filter, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    ← card_map Fin.valEmbedding]
  refine card_le_card fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
  have := i.2
  simpa using ⟨by omega, (mem_filter.1 hi).2⟩
theorem kept_le (s : Stream) (m start N : ℕ) (h : N ≤ 2 ^ 22 + 1024) :
    #{i : Fin N | integer (s.read (start + (m.log2 + 1 + 7) / 8 * i) ((m.log2 + 1 + 7) / 8)) % 2 ^ (m.log2 + 1) < m} ≤
      ((s.kept m start).filter (·.2 < N)).length := by
  unfold Stream.kept
  dsimp only
  generalize 2 ^ 22 + 1024 = n at h ⊢
  exact kept_ge (fun i => integer (s.read (start + (m.log2 + 1 + 7) / 8 * i) ((m.log2 + 1 + 7) / 8)) % 2 ^ (m.log2 + 1)) m N n h
theorem ends_rare {m start c N R w K : ℕ} {p : ℝ} (hb : w = (m.log2 + 1 + 7) / 8) (hw : start + w * N ≤ 2 ^ 25)
    (hN : N ≤ 2 ^ 22 + 1024) (hR : R + c = N + 1) (le : R ≤ N) (hK : 256 ^ w = K * 2 ^ (m.log2 + 1))
    (hp : ((K * (2 ^ (m.log2 + 1) - m) : ℕ) : ℝ) ≤ p * (256 ^ w : ℕ)) :
    (unif Stream).toOuterMeasure {u | ((u.kept m start).filter (·.2 < N)).length < c} ≤ .ofReal (N.choose R * p ^ R) := by
  have u := many_bad (N := N) (R := R) (p := p) (univ.filter fun B : Fin w → Fin 256 => m ≤ wordOf (m.log2 + 1) w B) le (by
    rw [card_bad w _ m K hK, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact hp)
  rw [← window_law w start N hw, PMF.toOuterMeasure_map_apply] at u
  refine le_trans ((unif Stream).toOuterMeasure.mono fun s h => ?_) u
  subst hb
  have a := kept_le s m start N hN
  rw [Set.mem_ofPred_eq] at h
  generalize ((s.kept m start).filter (·.2 < N)).length = len at h a
  simp only [read_window hw] at a
  have t := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) fun i =>
    wordOf (m.log2 + 1) _ (window _ start N hw s i) < m
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, not_lt, card_univ, Fintype.card_fin] at t ⊢
  omega

theorem draw_rare (c : ℕ) (hc : c ≤ 2 ^ 21) (h : Bool) : (unif Stream).toOuterMeasure
    {u | ((u.kept (modulus h) 0).filter (·.2 < 2 * c + 1024)).length < c} ≤ .ofReal (1 / 2 ^ 400) := by
  rcases Nat.eq_zero_or_pos c with rfl | c0
  · simp
  have num : ((2 * c + 1024).choose (c + 1025) : ℝ) * (1 / 8) ^ (c + 1025) ≤ 1 / 2 ^ 400 := by
    have a : ((2 * c + 1024).choose (c + 1025) : ℝ) ≤ 2 ^ (2 * c + 1024) := by exact_mod_cast Nat.choose_le_two_pow _ _
    have b : (2 : ℝ) ^ (2 * c + 1024) * 2 ^ 400 ≤ 8 ^ (c + 1025) := by
      rw [← pow_add, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega)
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_right a (by positivity)).trans b
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal num)
  cases h
  · exact ends_rare (m := Moulin.P) (w := 6) (K := 16) (by rw [log2_P]) (by omega) (by omega) (by omega) (by omega)
      (by rw [log2_P]; norm_num) (by rw [log2_P]; norm_num [Moulin.P])
  · exact ends_rare (m := q) (w := 3) (K := 2) (by rw [log2_q]) (by omega) (by omega) (by omega) (by omega)
      (by rw [log2_q]; norm_num) (by rw [log2_q]; norm_num [q])
theorem audit_rare (m : ℕ) (m1 : 1 ≤ m) (m2 : m ≤ 64) (start : ℕ) (hs : start < 2 ^ 16) : (unif Stream).toOuterMeasure
    {u | ((u.kept m start).filter (·.2 < 2 * 1 + 1024)).length < 1} ≤ .ofReal (1 / 2 ^ 400) := by
  have low : 2 ^ m.log2 ≤ m := Nat.log2_self_le (by omega)
  have top : m.log2 < 7 := (Nat.log2_lt (by omega)).2 (by omega)
  have hK : 256 ^ 1 = 2 ^ (7 - m.log2) * 2 ^ (m.log2 + 1) := by
    rw [← pow_add, show 7 - m.log2 + (m.log2 + 1) = 8 by omega]; norm_num
  have half : 2 * (2 ^ (7 - m.log2) * (2 ^ (m.log2 + 1) - m)) ≤ 256 ^ 1 := by
    rw [hK, mul_left_comm]; exact Nat.mul_le_mul_left _ (by rw [pow_succ]; omega)
  refine (ends_rare (w := 1) (R := 1026) (p := 1 / 2) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) hK ?_).trans
    (ENNReal.ofReal_le_ofReal (by norm_num))
  generalize 2 ^ (7 - m.log2) * (2 ^ (m.log2 + 1) - m) = y at half ⊢
  have : (2 : ℝ) * y ≤ 256 := by exact_mod_cast half
  norm_num; linarith

theorem union_rare {ι X : Type} (P : PMF X) (s : Finset ι) (E : ι → Set X) {ε : ℝ} (h : ∀ i ∈ s, P.toOuterMeasure (E i) ≤ .ofReal ε) :
    P.toOuterMeasure (⋃ i ∈ s, E i) ≤ .ofReal (#s * ε) :=
  (MeasureTheory.measure_biUnion_finset_le s E).trans ((sum_le_card_nsmul _ _ _ h).trans (by
    rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]))

theorem draws_rare {n : ℕ} (hn : n ≤ 2 ^ 21) : (unif Stream).toOuterMeasure
    {u | ∃ c ≤ n, ∃ h, ((u.kept (modulus h) 0).filter (·.2 < 2 * c + 1024)).length < c} ≤ .ofReal ((n + 1) * 2 * (1 / 2 ^ 400)) := by
  have a := union_rare (unif Stream) (range (n + 1) ×ˢ (univ : Finset Bool)) _ fun x hx =>
    draw_rare x.1 ((Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hx).1)).trans hn) x.2
  rw [card_product, card_range, card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_succ, Nat.cast_ofNat] at a
  refine le_trans ((unif Stream).toOuterMeasure.mono ?_) a
  rintro u ⟨c, hc, h, e⟩
  exact Set.mem_iUnion₂.2 ⟨(c, h), mem_product.2 ⟨mem_range.2 (Nat.lt_succ_iff.2 hc), mem_univ _⟩, e⟩
theorem audits_rare {t n : ℕ} (ht : t ≤ 64) (hn : n ≤ 2 ^ 16) : (unif Stream).toOuterMeasure
    {u | ∃ m ∈ Icc 1 t, ∃ start < n, ((u.kept m start).filter (·.2 < 2 * 1 + 1024)).length < 1} ≤ .ofReal (t * n * (1 / 2 ^ 400)) := by
  have b := union_rare (unif Stream) (Icc 1 t ×ˢ range n) _ fun x hx =>
    audit_rare x.1 (mem_Icc.1 (mem_product.1 hx).1).1
      ((mem_Icc.1 (mem_product.1 hx).1).2.trans ht) x.2 ((mem_range.1 (mem_product.1 hx).2).trans_le hn)
  rw [card_product, card_range, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul] at b
  refine le_trans ((unif Stream).toOuterMeasure.mono ?_) b
  rintro u ⟨m, hm, start, hs, e⟩
  exact Set.mem_iUnion₂.2 ⟨(m, start), mem_product.2 ⟨hm, mem_range.2 hs⟩, e⟩

theorem spent_rare : (unif Stream).toOuterMeasure {u | Spent u} ≤ .ofReal (1 / 2 ^ 310) := by
  simp only [Spent, Set.ofPred_or]
  refine (MeasureTheory.measure_union_le _ _).trans ((add_le_add (draws_rare le_rfl) (audits_rare le_rfl le_rfl)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end MoulinMajority.WithoutKeyFile.OnBytes
