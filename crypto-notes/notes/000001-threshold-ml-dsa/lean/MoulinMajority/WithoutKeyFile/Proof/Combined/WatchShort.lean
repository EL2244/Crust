import MoulinMajority.Proof.ByteSpent
import MoulinMajority.WithoutKeyFile.Model.Bytes.Combined
open Common
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority.WithoutKeyFile
open scoped ENNReal
set_option exponentiation.threshold 400

theorem many_bad {N R : ℕ} {X : Type} [Fintype X] [Nonempty X] [DecidableEq X] (bad : Finset X) (hR : R ≤ N) {p : ℝ}
    (hp : (#bad : ℝ) ≤ p * Fintype.card X) :
    (unif (Fin N → X)).toOuterMeasure {U | R ≤ #{i | U i ∈ bad}} ≤ .ofReal (N.choose R * p ^ R) := by
  have u := Byte.union_count bad R (univ.filter fun U : Fin N → X => R ≤ #{i | U i ∈ bad}) fun U hU => (mem_filter.1 hU).2
  have x0 : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin]
  simp only [Set.mem_ofPred_eq]
  generalize #{U : Fin N → X | R ≤ #{i | U i ∈ bad}} = a at u ⊢
  rw [← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 ?_)
  have u' : (a : ℝ) ≤ N.choose R * (#bad ^ R * Fintype.card X ^ (N - R)) := by exact_mod_cast u
  refine u'.trans ?_
  calc (N.choose R * (#bad ^ R * Fintype.card X ^ (N - R)) : ℝ)
      ≤ N.choose R * ((p * Fintype.card X) ^ R * Fintype.card X ^ (N - R)) := by gcongr
    _ = _ := by rw [Nat.cast_pow, mul_pow, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_cancel' hR]

def place (f : ℕ → ℤ) (s : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ :=
  if s.2 < 256 ∧ j.val ≤ s.2 then (update (update s.1 s.2 (s.1 j)) j (f s.2), s.2 + 1) else s
def Filled (s : (ℕ → ℤ) × ℕ) : Prop :=
  207 ≤ s.2 ∧ s.2 ≤ 256 ∧ (∀ n, s.2 ≤ n → s.1 n = 0) ∧ #{n ∈ range 256 | s.1 n ≠ 0} + 207 = s.2
theorem place_filled {f : ℕ → ℤ} (hf : ∀ i, f i ≠ 0) {s : (ℕ → ℤ) × ℕ} (h : Filled s) (j : Fin 256) : Filled (place f s j) := by
  obtain ⟨c, i⟩ := s
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold place
  split_ifs with t
  swap
  · exact ⟨h1, h2, h3, h4⟩
  dsimp only at *
  refine ⟨by omega, by omega, fun n hn => ?_, ?_⟩
  · dsimp only at hn ⊢
    rw [update_of_ne (by omega), update_of_ne (by omega)]; exact h3 n (by omega)
  · let x := if c j = 0 then j.val else i
    have hx : x ∉ ({n ∈ range 256 | c n ≠ 0} : Finset ℕ) := by
      simp only [x]; split_ifs with z <;> simp [z, h3 i le_rfl]
    have e : ({n ∈ range 256 | update (update c i (c j)) j (f i) n ≠ 0} : Finset ℕ) = insert x {n ∈ range 256 | c n ≠ 0} := by
      ext n
      simp only [mem_filter, mem_range, mem_insert, x]
      by_cases a : n = j
      · subst a
        by_cases z : c j = 0 <;> simp [z, hf i, j.2]
      · rw [update_of_ne a]
        by_cases b : n = i
        · subst b
          by_cases z : c j = 0 <;> simp [z, a, t.1, h3 n le_rfl]
        · by_cases z : c j = 0 <;> simp [z, a, b]
    dsimp only
    rw [e, card_insert_of_notMem hx]; omega
theorem fold_filled {f : ℕ → ℤ} (hf : ∀ i, f i ≠ 0) (l : List (Fin 256)) {s : (ℕ → ℤ) × ℕ} (h : Filled s) :
    Filled (l.foldl (place f) s) ∧ min 256 (s.2 + l.countP (·.val ≤ 207)) ≤ (l.foldl (place f) s).2 := by
  induction l generalizing s with
  | nil => exact ⟨h, by simp⟩
  | cons j l ih =>
    obtain ⟨a, b⟩ := ih (place_filled hf h j)
    refine ⟨a, le_trans ?_ b⟩
    have := h.1; have := h.2.1
    rw [List.countP_cons]
    unfold place
    split_ifs with t u u <;> simp only [decide_eq_true_eq] at * <;> omega

theorem drop_ofFn {X : Type} {a b n : ℕ} (h : a + b = n) (o : Fin n → X) :
    (List.ofFn o).drop a = List.ofFn fun i : Fin b => o ⟨a + i, by omega⟩ :=
  List.ext_getElem (by simp; omega) fun i _ _ => by simp
def tailOf (o : Out) : Fin 248 → Fin 256 := fun i => o ⟨8 + i, by omega⟩
theorem short_many {o : Out} (h : Short o) : 200 ≤ #{i | tailOf o i ∈ (univ.filter fun j : Fin 256 => 207 < j.val)} := by
  let f (i : ℕ) : ℤ := if (o (.ofNat _ ((i - 207) / 8))).val.testBit ((i - 207) % 8) then -1 else 1
  have hf (i) : f i ≠ 0 := by simp only [f]; split_ifs <;> norm_num
  have d : (List.ofFn o).drop 8 = List.ofFn (tailOf o) := drop_ofFn (by norm_num) o
  obtain ⟨⟨-, a2, -, a4⟩, b⟩ := fold_filled hf (List.ofFn (tailOf o)) (s := (fun _ => 0, 207)) ⟨le_rfl, by norm_num, fun _ _ => rfl, by simp⟩
  have e (k : Fin 256) : sampleInBall o k = ((List.ofFn (tailOf o)).foldl (place f) (fun _ => 0, 207)).1 k := by
    unfold sampleInBall; rw [d]; generalize List.ofFn (tailOf o) = l; rfl
  generalize (List.ofFn (tailOf o)).foldl (place f) (fun _ => 0, 207) = s at *
  have w : #{i | sampleInBall o i ≠ 0} = #{n ∈ range 256 | s.1 n ≠ 0} := by
    simp only [e]
    rw [← card_map Fin.valEmbedding]; congr 1; ext n
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ ⟨i.2, hi⟩, fun ⟨l, hn⟩ => ⟨⟨n, l⟩, hn, rfl⟩⟩
  have c : (List.ofFn (tailOf o)).countP (·.val ≤ 207) = #{i | (tailOf o i).val ≤ 207} := by
    rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter]
    simp
  have t := card_filter_add_card_filter_not (s := (univ : Finset (Fin 248))) fun i => (tailOf o i).val ≤ 207
  unfold Short at h
  simp only [mem_filter, mem_univ, true_and, not_le, card_univ, Fintype.card_fin] at t ⊢
  dsimp only at b
  omega

theorem short_rare : (unif Out).toOuterMeasure {o | Short o} ≤ .ofReal (1 / 2 ^ 310) := by
  let e : Fin 248 → Fin 256 := fun i => ⟨8 + i, by omega⟩
  have law : (unif Out).map tailOf = unif (Fin 248 → Fin 256) :=
    Byte.marginal e fun i j h => Fin.ext (by have := congrArg Fin.val h; simp only [e] at this; omega)
  have m := many_bad (N := 248) (R := 200) (p := 3 / 16) (univ.filter fun j : Fin 256 => 207 < j.val) (by norm_num) (by
    rw [show (univ.filter fun j : Fin 256 => 207 < j.val) = Ioi ⟨207, by norm_num⟩ from
      Finset.ext fun j => by rw [mem_filter, mem_Ioi, Fin.lt_def]; simp, Fin.card_Ioi]; norm_num)
  rw [← law, PMF.toOuterMeasure_map_apply] at m
  refine le_trans ((unif Out).toOuterMeasure.mono fun o h => ?_) (m.trans (ENNReal.ofReal_le_ofReal ?_))
  · exact short_many h
  rw [Nat.choose_symm_of_eq_add (show 248 = 200 + 48 by norm_num), Nat.choose_eq_descFactorial_div_factorial,
    show Nat.descFactorial 248 48 / Nat.factorial 48 = 5304562998062917251774803094937776643675737608454309 by decide +kernel]
  norm_num
theorem short_rare_law (y : Bytes) : (Box.Ora.law (.h y)).toOuterMeasure {o | Short o} ≤ .ofReal (1 / 2 ^ 310) := short_rare
end MoulinMajority.WithoutKeyFile.OnBytes
