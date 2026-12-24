import Glaze.Samples.Proof.Column
import Glaze.Lasting.Proof.ColumnsBounds

/-! # The abort on digits

The game on known columns, with one column whose digit is the whole vector, keeps the set of all vectors that fit the
verdicts. One over its size is a potential whose mean no verdict raises, and at an abort this set is small. -/

noncomputable section

namespace Glaze.Samples

open Finset
open Glaze.Lasting hiding State start step
open scoped Classical

/-- The set that fits an unmarked pair is seldom small. -/
theorem small_fit {Pair X : Type} [Fintype Pair] [Fintype X] [Nonempty X] [Fintype (Pair → Unit → X)]
    (σ : List Bool → Test Pair Unit X) {B : ℕ} (hB : 1 ≤ B) :
    chance (fun Δ : Pair → Unit → X => ∃ t p, p ∉ (play σ Δ Lasting.start t).marked ∧
      ((play σ Δ Lasting.start t).fits p ()).card ≤ B) ≤ Fintype.card Pair * (B / Fintype.card X) := by
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : (0 : ℝ) ≤ B / Fintype.card X := by positivity
  have sup : Super fun (m : Set Pair) (G : Pair → Unit → Finset X) =>
      ∑ p, ∏ _i : Unit, factor m p 0 (gain (G p) * (B / Fintype.card X)) :=
    Super.sum univ fun p => super_prod (fun _ : Unit => p) (fun _ _ _ => rfl) (fun _ => 0)
      (fun _ x => gain x * (B / Fintype.card X)) (fun _ => le_rfl) (fun _ _ => mul_nonneg (gain_nonneg _) hK) fun _ x A => by
        rw [mul_zero, add_zero, ← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (vol_mul_gain x A) hK
  have pos : ∀ (m : Set Pair) (G : Pair → Unit → Finset X) p,
      0 ≤ ∏ _i : Unit, factor m p 0 (gain (G p) * (B / Fintype.card X)) := fun m G p =>
    prod_nonneg fun _ _ => le_factor le_rfl (mul_nonneg (gain_nonneg _) hK)
  have : Nonempty (Pair → Unit → X) := inferInstance
  have := (sup.hit σ (fun m G => sum_nonneg fun p _ => pos m G p) (fun s => ∃ p, p ∉ s.marked ∧ (s.fits p ()).card ≤ B)
    fun s ⟨p, hp, hg⟩ => le_trans (by
      have hg' : ((s.fits p ()).card : ℝ) ≤ B := by exact_mod_cast hg
      rw [Fintype.prod_unique, factor_not hp, gain, Fintype.prod_unique, Lasting.inv, mul_one_div, div_mul_div_comm,
        one_le_div (mul_pos (lt_max_of_lt_left one_pos) hX), mul_comm]
      exact mul_le_mul_of_nonneg_left (max_le hB' hg') hX.le) (single_le_sum (fun p _ => pos _ _ p) (mem_univ p))).all
  rw [chance_eq, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  refine this.trans (le_of_eq ?_)
  simp only [Lasting.start, Fintype.prod_unique, factor_not (Set.notMem_empty _), gain_univ, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- The vectors of digits at which a message passes. -/
@[irreducible] def Message.passes {Pair : Type} (m : Message Pair) : Finset (Column → Digit) :=
  (Fintype.piFinset m.column).filter fun x => ∀ C ∈ m.claims, x ∈ C

theorem Message.mem_passes {Pair : Type} (m : Message Pair) (x : Column → Digit) :
    x ∈ m.passes ↔ (∀ c, x c ∈ m.column c) ∧ ∀ C ∈ m.claims, x ∈ C := by
  simp only [Message.passes, mem_filter, Fintype.mem_piFinset]

/-- A message as a test on the whole vector of digits. -/
def Message.test {Pair : Type} (m : Message Pair) : Test Pair Unit (Column → Digit) := ⟨m.pair, fun _ => m.passes⟩

/-- Both games hold the same verdicts and marks, and the vectors that fit lie in `G`. -/
def Like {Pair : Type} (s : State Pair) (s' : Lasting.State Pair Unit (Column → Digit)) : Prop :=
  s.verdicts = s'.verdicts ∧ s.marked = s'.marked ∧ ∀ p, ∀ x ∈ s'.fits p (), ∀ c, x c ∈ s.G p c

theorem Like.step {Pair : Type} [Fintype Pair] (σ : List Bool → Message Pair) (Δ : Pair → Column → Digit) {s : State Pair}
    {s' : Lasting.State Pair Unit (Column → Digit)} (h : Like s s') :
    let t := Lasting.step (fun v => (σ v).test) (fun p _ => Δ p) s'
    Like (step σ Δ s) t ∧ ((step σ Δ s).abort → s.abort ∨ ∃ p, p ∉ t.marked ∧ (t.fits p ()).card ≤ 2 ^ 120) := by
  obtain ⟨v, mk, G, ab⟩ := s
  obtain ⟨v', mk', G'⟩ := s'
  obtain ⟨rfl, rfl, h⟩ : v = v' ∧ mk = mk' ∧ _ := h
  intro t
  by_cases h1 : (σ v).pair ∈ mk
  · have e : t = ⟨false :: v, mk, G'⟩ := step_marked _ _ h1
    rw [e, Samples.step, if_pos h1]
    exact ⟨⟨rfl, rfl, h⟩, .inl⟩
  by_cases h2 : (∀ c, Δ (σ v).pair c ∈ (σ v).column c) ∧ ∀ C ∈ (σ v).claims, Δ (σ v).pair ∈ C
  · have e : t = onPass ⟨v, mk, G'⟩ (σ v).test := step_pass (fun v => (σ v).test) (Δ := fun p _ => Δ p) (s := ⟨v, mk, G'⟩) h1
      fun _ => ((σ v).mem_passes (Δ (σ v).pair)).2 h2
    have sub : ∀ x ∈ t.fits (σ v).pair (), (∀ c, x c ∈ G (σ v).pair c ∩ (σ v).column c) ∧ ∀ C ∈ (σ v).claims, x ∈ C := by
      intro x hx
      rw [e] at hx
      simp only [onPass, Message.test, Function.update_self, mem_inter, Message.mem_passes] at hx
      exact ⟨fun c => mem_inter.2 ⟨h _ x hx.1 c, hx.2.1 c⟩, hx.2.2⟩
    rw [Samples.step, if_neg h1, if_pos h2]
    refine ⟨⟨by rw [e]; rfl, by rw [e]; rfl, fun p x hx c => ?_⟩, fun ha => ha.imp_right fun ha => ⟨(σ v).pair, by rw [e]; exact h1, ?_⟩⟩
    · by_cases hp : p = (σ v).pair
      · subst hp
        simp only [Function.update_self]
        exact (sub x hx).1 c
      · rw [e] at hx
        simp only [onPass, Message.test, Function.update_of_ne hp] at hx ⊢
        exact h p x hx c
    · rcases ha with ha | ⟨C, hC, ha⟩
      · rw [← Fintype.card_piFinset] at ha
        exact (card_le_card fun x hx => Fintype.mem_piFinset.2 (sub x hx).1).trans ha
      · exact (card_le_card fun x hx => mem_inter.2 ⟨Fintype.mem_piFinset.2 (sub x hx).1, (sub x hx).2 C hC⟩).trans ha
  · have e : t = onFail ⟨v, mk, G'⟩ (σ v).test := step_fail (fun v => (σ v).test) (Δ := fun p _ => Δ p) (s := ⟨v, mk, G'⟩) h1
      fun h' => h2 (((σ v).mem_passes (Δ (σ v).pair)).1 (h' ()))
    rw [e, Samples.step, if_neg h1, if_neg h2]
    exact ⟨⟨rfl, rfl, h⟩, .inl⟩

theorem abortClaim : AbortClaim := by
  intro V f σ
  have key : ∀ (Δ : Fin V × Fin f → Column → Digit) t,
      Like ((step σ Δ)^[t] start) (play (fun v => (σ v).test) (fun p _ => Δ p) Lasting.start t) ∧
      (((step σ Δ)^[t] start).abort → ∃ t p, p ∉ (play (fun v => (σ v).test) (fun p _ => Δ p) Lasting.start t).marked ∧
        ((play (fun v => (σ v).test) (fun p _ => Δ p) Lasting.start t).fits p ()).card ≤ 2 ^ 120) := fun Δ t => by
    induction t with
    | zero => exact ⟨⟨rfl, rfl, fun _ _ _ _ => mem_univ _⟩, False.elim⟩
    | succ t ih =>
      have := ih.1.step σ Δ
      rw [Function.iterate_succ_apply', play, Function.iterate_succ_apply']
      refine ⟨this.1, fun h => (this.2 h).elim ih.2 fun h => ⟨t + 1, ?_⟩⟩
      rw [play, Function.iterate_succ_apply']
      exact h
  have := small_fit (fun v => (σ v).test) (B := 2 ^ 120) Nat.one_le_two_pow
  rw [← chance_equiv (Equiv.piCongrRight fun _ : Fin V × Fin f => (Equiv.funUnique Unit (Column → Digit)).symm)] at this
  refine ((chance_mono fun Δ ⟨t, h⟩ => (key Δ t).2 h).trans this).trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [mul_div_assoc]
  norm_num
  ring

theorem step_cases {Pair : Type} (σ : List Bool → Message Pair) (Δ : Pair → Column → Digit) (s : State Pair) :
    ((step σ Δ s).verdicts = false :: s.verdicts ∧ (step σ Δ s).G = s.G ∧ (step σ Δ s).abort = s.abort) ∨
    ((∀ c, Δ (σ s.verdicts).pair c ∈ (σ s.verdicts).column c) ∧ (step σ Δ s).G = Function.update s.G (σ s.verdicts).pair
      (fun c => s.G (σ s.verdicts).pair c ∩ (σ s.verdicts).column c) ∧
      (step σ Δ s).abort = (s.abort ∨ ∏ c, (s.G (σ s.verdicts).pair c ∩ (σ s.verdicts).column c).card ≤ 2 ^ 120 ∨
        ∃ C ∈ (σ s.verdicts).claims, ((Fintype.piFinset fun c => s.G (σ s.verdicts).pair c ∩ (σ s.verdicts).column c) ∩ C).card ≤
          2 ^ 120)) := by
  unfold Samples.step
  dsimp only
  split_ifs with h1 h2
  exacts [.inl ⟨rfl, rfl, rfl⟩, .inr ⟨h2.1, rfl, rfl⟩, .inl ⟨rfl, rfl, rfl⟩]

theorem step_G {Pair : Type} (σ : List Bool → Message Pair) (Δ : Pair → Column → Digit) {s : State Pair}
    (h : ∀ q c, Δ q c ∈ s.G q c) (q : Pair) (c : Column) : Δ q c ∈ (step σ Δ s).G q c ∧ (step σ Δ s).G q c ⊆ s.G q c := by
  rcases step_cases σ Δ s with ⟨-, e, -⟩ | ⟨h', e, -⟩ <;> rw [e]
  · exact ⟨h q c, Subset.refl _⟩
  · by_cases hq : q = (σ s.verdicts).pair
    · subst hq
      rw [Function.update_self]
      exact ⟨mem_inter.2 ⟨h _ c, h' c⟩, inter_subset_left⟩
    · rw [Function.update_of_ne hq]
      exact ⟨h q c, Subset.refl _⟩

theorem passedClaim : PassedClaim := by
  refine ⟨fun Pair σ Δ t => ?_, fun p a θ G G' w hG h => ⟨h.1, fun c => (h.2 c).imp fun k hk δ hδ => hk δ (hG c hδ)⟩⟩
  have mem : ∀ t q c, Δ q c ∈ ((step σ Δ)^[t] start).G q c := fun t => by
    induction t with
    | zero => exact fun _ _ => mem_univ _
    | succ t ih => rw [Function.iterate_succ_apply']; exact fun q c => (step_G σ Δ ih q c).1
  intro s m s'
  refine ⟨step_G σ Δ (mem t), fun h => ?_, fun h na => ?_⟩
  · rcases step_cases σ Δ s with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e]
    exacts [h, .inl h]
  · rcases step_cases σ Δ s with ⟨e, -, -⟩ | ⟨-, e, e'⟩
    · rw [e] at h; simp at h
    · rw [e', not_or, not_or, not_le] at na
      rw [e, Function.update_self]
      exact ⟨fun c => inter_subset_right, na.2.1, fun C hC => not_le.1 fun h => na.2.2 ⟨C, hC, h⟩⟩

end Glaze.Samples

end
