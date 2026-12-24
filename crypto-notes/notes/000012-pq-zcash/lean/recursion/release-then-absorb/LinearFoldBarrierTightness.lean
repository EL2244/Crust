import Mathlib
import LinearFoldBarrier
/-! Tightness of the field barrier: the count of runs, the guessing term and the nonzero challenges. -/
namespace BarrierTightness
open LinearFoldBarrier
variable {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F M]

theorem lift (R : List (F × List F)) (x a : F) (k : List F → M) :
    ((R.map fun r => (x * r.1, a :: r.2)).map fun r => r.1 • form r.2 k).sum
      = (x * a * (R.map Prod.fst).sum) • k []
        + x • (R.map fun r => r.1 • form r.2 (fun v => k (a :: v))).sum := by
  induction R with
  | nil => simp
  | cons r R ih =>
    simp only [List.map_cons, List.sum_cons, ih, form]
    module

theorem lift1 (R : List (F × List F)) (x a : F) :
    ((R.map fun r => (x * r.1, a :: r.2)).map Prod.fst).sum = x * (R.map Prod.fst).sum := by
  induction R with
  | nil => simp
  | cons r R ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem inner (a b : F) (hab : a ≠ b) (n : ℕ) :
    ∃ R : List (F × List F), R.length = 2 ^ n ∧ (∀ r ∈ R, r.2.length = n ∧ ∀ c ∈ r.2, c = a ∨ c = b) ∧
      (R.map Prod.fst).sum = 1 ∧ ∀ k : List F → M, (R.map fun r => r.1 • form r.2 k).sum = 0 := by
  have h : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  induction n with
  | zero => exact ⟨[(1, [])], by simp, by simp, by simp, by simp [form]⟩
  | succ n ih =>
    obtain ⟨R, h1, h2, h3, h4⟩ := ih
    refine ⟨(R.map fun r => (b / (b - a) * r.1, a :: r.2)) ++
      (R.map fun r => (-a / (b - a) * r.1, b :: r.2)), by simp [h1]; ring, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr <;>
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
        refine ⟨by simp [(h2 s hs).1], fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · simp
        · exact (h2 s hs).2 c hc
    · rw [List.map_append, List.sum_append, lift1, lift1, h3]; field_simp; ring
    · intro k
      rw [List.map_append, List.sum_append, lift, lift, h3, h4, h4, smul_zero, smul_zero,
        add_zero, add_zero, ← add_smul]
      have : b / (b - a) * a * 1 + -a / (b - a) * b * 1 = 0 := by ring
      rw [this, zero_smul]

/-- With two distinct nonzero challenges, 2^n runs of length L = n+1 recover W_root exactly. -/
theorem tight (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (n : ℕ) :
    ∃ R : List (F × List F), R.length = 2 ^ n ∧ (∀ r ∈ R, r.2.length = n + 1 ∧ ∀ c ∈ r.2, c ≠ 0) ∧
      ∀ k : List F → M, (R.map fun r => r.1 • form r.2 k).sum = k [] := by
  obtain ⟨R, h1, h2, h3, h4⟩ := inner (M := M) a b hab n
  refine ⟨R.map fun r => (a⁻¹ * r.1, a :: r.2), by simp [h1], ?_, fun k => ?_⟩
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp [(h2 s hs).1], fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ha
    · rcases (h2 s hs).2 c hc with rfl | rfl <;> assumption
  · rw [lift, h3, h4]; simp [ha]

section game
variable {V Y : Type*} [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y] {L : ℕ}

/-- the answers to a fixed list of runs, asked in order -/
theorem ans_list (φ : V →ₗ[F] Y) (R : List (List F)) (d : List F) (W : Pre F L → V) (n : ℕ)
    (hn : n ≤ R.length) :
    ans φ (fun _ a => R.getD a.length d) W n = ((R.take n).map fun r => form r (ext W)).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : n < R.length := hn
    simp only [ans, ih h.le]
    rw [List.take_succ_eq_append_getElem h, List.map_append, List.reverse_append]
    simp [List.getD, Nat.min_eq_left h.le, h]

/-- In the game of the barrier, an extractor with 2^(L-1) runs opens the first commitment of every
prover. -/
theorem game_tight (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hL : 0 < L) (φ : V →ₗ[F] Y) :
    ∃ (next : (Pre F L → Y) → List V → List F) (out : (Pre F L → Y) → List V → V),
      (∀ U s, (next U s).length = L) ∧ (∀ U s, ∀ x ∈ next U s, x ≠ 0) ∧
      ∀ W, out (fun v => φ (W v)) (ans φ next W (2 ^ (L - 1))) = W ⟨[], hL⟩ := by
  obtain ⟨R, h1, h2, h3⟩ := tight (M := V) a b ha hb hab (L - 1)
  have key : ∀ n, ((R.map Prod.snd).getD n (List.replicate L a)).length = L ∧
      ∀ x ∈ (R.map Prod.snd).getD n (List.replicate L a), x ≠ 0 := fun n => by
    rcases h : (R.map Prod.snd)[n]? with _ | r
    · simp only [List.getD, h, Option.getD_none]
      exact ⟨by simp, fun x hx => List.eq_of_mem_replicate hx ▸ ha⟩
    · simp only [List.getD, h, Option.getD_some]
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? h)
      exact ⟨by have := (h2 s hs).1; omega, (h2 s hs).2⟩
  refine ⟨fun _ s => (R.map Prod.snd).getD s.length (List.replicate L a),
    fun _ s => (List.zipWith (fun r y => r.1 • y) R s.reverse).sum,
    fun _ s => (key _).1, fun _ s => (key _).2, fun W => ?_⟩
  have e : ext W [] = W ⟨[], hL⟩ := by simp [ext, hL]
  rw [← e, ← h3 (ext W)]
  simp only
  rw [ans_list φ _ _ W _ (by simp [h1]), List.reverse_reverse, ← h1,
    List.take_of_length_le (by simp), List.map_map, List.zipWith_map_right, List.zipWith_self]
  rfl

/-- With no run at all, a fixed preimage of the first commitment meets the bound with equality. -/
theorem guess_attains (hL : 0 < L) (φ : V →ₗ[F] Y) (next : (Pre F L → Y) → List V → List F) :
    ∃ out : (Pre F L → Y) → List V → V,
      Nat.card {W : Pre F L → V // out (fun v => φ (W v)) (ans φ next W 0) = W ⟨[], hL⟩}
        * Nat.card (LinearMap.ker φ) = Nat.card (Pre F L → V) := by
  classical
  have inv : ∀ w, φ (Function.invFun φ (φ w)) = φ w := fun w => Function.invFun_eq ⟨w, rfl⟩
  refine ⟨fun U _ => Function.invFun φ (U ⟨[], hL⟩), ?_⟩
  rw [← Nat.card_prod]
  refine Nat.card_eq_of_bijective
    (fun p => Function.update p.1.1 ⟨[], hL⟩ (p.1.1 ⟨[], hL⟩ + p.2)) ⟨?_, fun W => ?_⟩
  · rintro ⟨⟨W, hW⟩, x, hx⟩ ⟨⟨W', hW'⟩, x', hx'⟩ h
    have r := congrFun h ⟨[], hL⟩
    simp only [Function.update_self] at r hW hW'
    have e : φ (W ⟨[], hL⟩) = φ (W' ⟨[], hL⟩) := by
      have := congrArg φ r
      rwa [map_add, map_add, show φ x = 0 from hx, show φ x' = 0 from hx', add_zero, add_zero] at this
    have e2 : W ⟨[], hL⟩ = W' ⟨[], hL⟩ := by rw [← hW, e, hW']
    have e3 : x = x' := by rw [e2] at r; exact add_left_cancel r
    have e4 : W = W' := funext fun v => by
      by_cases hv : v = ⟨[], hL⟩
      · rw [hv, e2]
      · simpa [Function.update_of_ne hv] using congrFun h v
    subst e3 e4; rfl
  · refine ⟨⟨⟨Function.update W ⟨[], hL⟩ (Function.invFun φ (φ (W ⟨[], hL⟩))), by simp [inv]⟩,
      ⟨W ⟨[], hL⟩ - Function.invFun φ (φ (W ⟨[], hL⟩)), by simp [inv]⟩⟩, by simp⟩

/-- If a challenge may be zero, one run opens the first commitment. -/
theorem zero_challenge (n : ℕ) (k : List F → M) : form (1 :: List.replicate n 0) k = k [] := by
  have : ∀ (n : ℕ) (k : List F → M), form (List.replicate n 0) k = 0 := fun n => by
    induction n with
    | zero => intro k; rfl
    | succ n ih => intro k; simp [List.replicate_succ, form, ih]
  simp [form, this]
end game

end BarrierTightness
#print axioms BarrierTightness.tight
#print axioms BarrierTightness.game_tight
#print axioms BarrierTightness.guess_attains
#print axioms BarrierTightness.zero_challenge
