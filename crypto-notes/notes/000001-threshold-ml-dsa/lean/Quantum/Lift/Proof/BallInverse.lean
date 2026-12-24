import Quantum.Lift.Proof.BallInverseTables
import Common.Tools.Given
/-! # The sampler lands, has equal fibres, and is near the answer given its challenge -/
noncomputable section
namespace Common.BallInverse
open Classical Finset Challenge
open scoped ENNReal
attribute [local irreducible] ball Ball Challenge.part Nat.choose Nat.factorial Common.sampleInBall Challenge.sampleInBall
  steps sample back split join
set_option linter.constructorNameAsVariable false

theorem mem_top {c : Fin 256 → ℤ} (hc : c ∈ Ball) : c ∈ Challenge.part 49 (207 + 49) :=
  (part_full 49).symm ▸ ball_eq ▸ hc
/-- The parts of an output. -/
theorem sample_parts {c : Fin 256 → ℤ} (hc : c ∈ Ball) {o : Out} {a : List Byte} (h : accepted (steps 207 49) (streamOf o) = some a) :
    let r := back 49 c (choices (split a).2)
    signsOf (sample c o) = setSigns (signsOf o) (fun m => r.2.getD m false) ∧
      streamOf (sample c o) = refill (steps 207 49) (streamOf o) r.1 ∧ accepted (steps 207 49) (streamOf (sample c o)) = some r.1 ∧
      refill (steps 207 49) (streamOf (sample c o)) a = streamOf o := by
  intro r
  obtain ⟨-, -, le, -⟩ := back_spec 49 le_rfl c (mem_top hc) _ (choices_le (split a).2)
  obtain ⟨x, y, z⟩ := refill_spec _ _ _ _ h le
  obtain ⟨p, p'⟩ := parts_assemble (setSigns (signsOf o) fun m => r.2.getD m false) (z.trans (stream_length o))
  rw [sample_some c h]
  exact ⟨p, p', p'.symm ▸ x, p'.symm ▸ y⟩
theorem lands : Lands := fun c hc o ho => by
  obtain ⟨a, h⟩ := (suffices_iff o).1 ho
  obtain ⟨p, -, x, -⟩ := sample_parts hc h
  refine ⟨(suffices_iff _).2 ⟨_, x⟩, tie ?_⟩
  rw [sib_parts, x, p, Option.map_some]
  exact congrArg some ((back_spec 49 le_rfl c (mem_top hc) _ (choices_le (split a).2)).2.2.2 _ fun m hm => by
    rw [bit_set _ _ (by omega), if_pos hm])

theorem short_count (o : Out) (h : ℕ → Bool) (r : List Byte) : ∀ (n a : ℕ) (c : Fin 256 → ℤ) (e : ℕ → ℤ), a + n = 256 →
    sibLoop h (steps a n) c r = none → (r.foldl (Negacyclic.ballStep o) (e, a)).2 < 256 := by
  have some0 (a c s) : sibLoop h (steps a 0) c s ≠ none := by unfold steps; simp [sibLoop]
  induction r with
  | nil =>
    intro n a c e han hs
    cases n with
    | zero => exact absurd hs (some0 _ _ _)
    | succ n => show a < 256; omega
  | cons j r ih =>
    intro n a c e han hs
    cases n with
    | zero => exact absurd hs (some0 _ _ _)
    | succ n =>
      have ha : (idx a).val = a := idx_val (by omega)
      rw [steps_succ, sibLoop_cons_stream] at hs
      rw [List.foldl_cons]
      by_cases hj : j ≤ idx a
      · rw [if_pos hj] at hs
        have : a < 256 ∧ j.val ≤ a := ⟨by omega, ha ▸ Fin.le_def.1 hj⟩
        simp only [Negacyclic.ballStep, this, and_self, if_true]
        exact ih n (a + 1) _ _ (by omega) hs
      · rw [if_neg hj, ← steps_succ] at hs
        have : ¬ (a < 256 ∧ j.val ≤ a) := fun u => hj (Fin.le_def.2 (ha.symm ▸ u.2))
        simp only [Negacyclic.ballStep, this, if_false]
        exact ih (n + 1) a c e han hs
theorem full : Full := fun o hc hs => by
  unfold Challenge.sampleInBall at hs
  rw [if_pos (by rw [List.length_ofFn]; omega)] at hs
  have lt : (Negacyclic.ball o).2 < 256 := short_count o _ _ 49 207 _ _ rfl hs
  obtain ⟨-, -, -, -, sum⟩ := Negacyclic.ball_inv o
  rw [sum_range] at sum
  have w := (mem_ball.1 (ball_eq ▸ hc)).2
  have : (Challenge.weight (Common.sampleInBall o) : ℤ) ≤ ∑ k : Fin 256, |Common.sampleInBall o k| := by
    rw [Challenge.weight, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
    refine sum_le_sum fun k _ => ?_
    split_ifs with hk
    · exact Int.one_le_abs hk
    · exact abs_nonneg _
  simp only [Negacyclic.sampleInBall_eq] at this
  have e : Challenge.weight (Common.sampleInBall o) = 49 := w
  rw [e] at this
  have := this.trans sum
  omega

theorem card_of_inv {α β : Type} [Fintype α] [Fintype β] (P : α → Prop) [DecidablePred P] (f : α → β) (g : β → α)
    (h₁ : ∀ y, P (g y)) (h₂ : ∀ x, P x → g (f x) = x) (h₃ : ∀ y, f (g y) = y) : #{x | P x} = Fintype.card β :=
  card_nbij' f g (fun _ _ => mem_coe.2 (mem_univ _)) (fun y _ => by simpa using h₁ y) (fun x hx => h₂ x (by simpa using hx))
    fun y _ => h₃ y
theorem fibres : Fibres := fun c hc o ho => by
  obtain ⟨ao, hao⟩ := (suffices_iff o).1 (full o (ho ▸ hc))
  have sh : shuffle (bit (signsOf o)) (steps 207 49) 0 ao = c := by
    refine (tie ?_).symm.trans ho
    rw [sib_parts, hao, Option.map_some]
  let bo := List.ofFn fun m : Fin 49 => bit (signsOf o) m
  have hbo (m) (hm : m < 49) : bo.getD m false = bit (signsOf o) m := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hm), List.getElem_ofFn]
  obtain ⟨k, hk, ek⟩ := back_onto 49 le_rfl ao bo ((accepted_length hao).trans (steps_length ..)) List.length_ofFn
    (accepted_le _ _ _ hao)
  rw [shuffle_steps_congr le_rfl _ _ hbo, sh] at ek
  let ko (m : Fin 49) : Fin (m.val + 1) := ⟨k m, Nat.lt_succ_of_le (hk m m.isLt)⟩
  have eko : back 49 c (choices ko) = (ao, bo) := (back_congr (k' := k) 49 c fun m hm => by rw [choices, dif_pos hm]).trans ek
  let inv (y : (Fin 49 → Bool) × Fin (Nat.choose 256 49)) : Out :=
    assemble (setSigns (signsOf o) fun m => if h : m < 49 then y.1 ⟨m, h⟩ else false) (refill (steps 207 49) (streamOf o) (join y.2 ko))
  have parts (y : (Fin 49 → Bool) × Fin (Nat.choose 256 49)) := parts_assemble (setSigns (signsOf o) fun m => if h : m < 49 then y.1 ⟨m, h⟩ else false)
    (((refill_spec _ _ _ _ hao (join_le y.2 ko)).2.2).trans (stream_length o))
  have acc (y) : accepted (steps 207 49) (streamOf (inv y)) = some (join y.2 ko) := by
    rw [(parts y).2]; exact (refill_spec _ _ _ _ hao (join_le y.2 ko)).1
  have card : Fintype.card ((Fin 49 → Bool) × Fin (Nat.choose 256 49)) = #Ball := by
    rw [Fintype.card_prod, Fintype.card_fin, card_Ball, mul_comm, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  refine Eq.trans ?_ card
  refine card_of_inv _ (fun o' => (fun m : Fin 49 => bit (signsOf o') m, (split ((accepted (steps 207 49) (streamOf o')).getD [])).1))
    inv (fun y => ⟨(suffices_iff _).2 ⟨_, acc y⟩, ?_⟩) (fun o' h' => ?_) fun y => ?_
  · rw [sample_some c (acc y), split_join, eko, (parts y).1, (parts y).2, set_back _ _ _ hbo,
      (refill_spec _ _ _ _ hao (join_le y.2 ko)).2.1, assemble_parts]
  · obtain ⟨s', e'⟩ := h'
    obtain ⟨a, ha⟩ := (suffices_iff o').1 s'
    obtain ⟨p, -, x, y⟩ := sample_parts hc ha
    rw [e'] at p x y
    obtain ⟨-, l, -, -⟩ := back_spec 49 le_rfl c (mem_top hc) _ (choices_le (split a).2)
    have e : back 49 c (choices (split a).2) = back 49 c (choices ko) := by
      rw [eko]
      refine Prod.ext (Option.some.inj (x.symm.trans hao)) (List.ext_getElem (l.trans (show bo.length = 49 from List.length_ofFn).symm) fun m h₁ h₂ => ?_)
      have hm : m < 49 := l ▸ h₁
      rw [← List.getD_eq_getElem _ false h₁, ← List.getD_eq_getElem _ false h₂, hbo m hm, p, bit_set _ _ (by omega), if_pos hm]
    have ke : ko = (split a).2 := funext fun m => Fin.ext (by
      have := back_inj 49 le_rfl c (mem_top hc) _ _ (choices_le _) (choices_le _) e m m.isLt
      simp only [choices, dif_pos m.isLt] at this
      exact this.symm)
    simp only [inv, ha, Option.getD_some]
    rw [ke, join_split (accepted_le _ _ _ ha), y, p, set_back _ _ _ fun m hm => dif_pos hm, assemble_parts]
  · refine Prod.ext (funext fun m => ?_) ?_
    · show bit (signsOf (inv y)) m = y.1 m
      rw [(parts y).1, bit_set _ _ (by omega), if_pos m.isLt, dif_pos m.isLt]
    · show (split ((accepted (steps 207 49) (streamOf (inv y))).getD [])).1 = y.2
      rw [acc, Option.getD_some, split_join]
theorem share {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    (mean (unif α) fun x => ind (E x)).toReal = #{x | E x} / Fintype.card α := by
  rw [mean_unif, card_filter, ENNReal.toReal_div, ENNReal.toReal_natCast, Nat.cast_sum,
    ENNReal.toReal_sum fun _ _ => by unfold ind; split <;> simp]
  refine congrArg (· / _) (sum_congr rfl fun x _ => ?_)
  unfold ind; split <;> simp
/-- The bound from counts, on any finite type. -/
theorem near_of_counts {α β : Type} [Fintype α] [Nonempty α] (S : α → Prop) (g : α → β) (c : β) (f : α → α) (B : ℕ) {ε : ℝ}
    (hε : ε < 1) (into : ∀ x, S x → g (f x) = c) (fib : ∀ y, g y = c → #{x | S x ∧ f x = y} = B)
    (bad : (mean (unif α) fun x => ind ¬ S x).toReal ≤ ε) (y : α) :
    (1 - ε) * (given (unif α) (g · = c) y).toReal ≤ ((unif α).map f y).toReal := by
  have N : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have split : #{x | S x} = #{y | g y = c} * B := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := {y | g y = c}) fun x hx => by simpa using into x (by simpa using hx),
      ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun y hy => by rw [filter_filter]; exact fib y (by simpa using hy)
  have good : 1 - ε ≤ #{x | S x} / (Fintype.card α : ℝ) := by
    have : (#{x | S x} : ℝ) + #{x | ¬ S x} = Fintype.card α := by exact_mod_cast card_filter_add_card_filter_not (s := univ) S
    rw [share, div_le_iff₀ N] at bad
    rw [le_div_iff₀ N]
    have e : (#{x | ¬ S x} : ℝ) ≤ ε * Fintype.card α := le_of_eq_of_le (by congr!) bad
    linarith
  have P : (0 : ℝ) < #{y | g y = c} := by
    have : 0 < #{x | S x} / (Fintype.card α : ℝ) := lt_of_lt_of_le (by linarith) good
    rw [split] at this
    exact_mod_cast Nat.pos_of_ne_zero fun z => by simp [z] at this
  have m : ((unif α).toOuterMeasure {y | g y = c}).toReal = #{y | g y = c} / Fintype.card α := by
    rw [← mean_ind, share]
  rw [given_apply fun z => by rw [z] at m; exact absurd m.symm (div_pos P N).ne']
  split
  · rename_i hy
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, m, ← mean_ind_eq (PMF.map f _), mean_map, share]
    have le : (B : ℝ) ≤ #{x | f x = y} := by
      rw [← fib y hy]; exact_mod_cast card_le_card fun x hx => by simpa using (mem_filter.1 hx).2.2
    rw [split] at good
    have u : (unif α y).toReal = (Fintype.card α : ℝ)⁻¹ := by simp
    rw [u]
    calc _ ≤ (#{y | g y = c} * B : ℕ) / (Fintype.card α : ℝ) * ((Fintype.card α : ℝ)⁻¹ * ((#{y | g y = c} : ℝ) / Fintype.card α)⁻¹) :=
          mul_le_mul_of_nonneg_right good (by positivity)
      _ = B / Fintype.card α := by push_cast; field_simp
      _ ≤ _ := by gcongr
  · simp
theorem near : Near := fun c hc o => by
  refine near_of_counts Suffices Common.sampleInBall c (sample c) #Ball
    ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by simp))) (fun x hx => (lands c hc x hx).2)
    (fun y hy => by convert fibres c hc y hy) ?_ o
  simpa using ENNReal.toReal_mono (by simp) runs_out
theorem small : Small := by
  unfold Small; rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem misses : Misses := by
  have n : accepted (steps 207 49) (streamOf fun _ => 255) = none := by decide +kernel
  have s : ¬ Suffices (fun _ => 255) := fun h => by obtain ⟨a, e⟩ := (suffices_iff _).1 h; cases n.symm.trans e
  refine ⟨(suffices_iff _).2 (Option.isSome_iff_exists.1 (by decide +kernel)), s, fun c hc e => s ?_⟩
  have : sample c (fun _ => 255) = fun _ => 255 := by
    unfold streamOf at n
    unfold sample
    simp only [n]
  rw [this] at e
  exact full _ (by rw [e]; exact hc)
theorem claim : Claim := ⟨asTables, lands, fibres, full, near, small, misses, needsBall⟩
end Common.BallInverse
