import Graupel.Proof.NoiseSlotCallRules
noncomputable section
namespace Graupel.Proof.Noise.Slots.Outs
open Finset Function Graupel.Proof.Rows
open Graupel (Spot maskSpot)

def stretch (u : Slot → ℤ) (n : ℕ) : Slot → ℤ := fun s => ∑ j ∈ range n, u (s.1, s.2.1, rotate s.2.2 j)
theorem along_along (a : Fin 256) (d e : ℕ) : rotate (rotate a d) e = rotate a (d + e) :=
  Fin.ext (by simp only [rotate]; omega)
theorem along_zero (a : Fin 256) : rotate a 0 = a := Fin.ext (by simp only [rotate]; omega)
theorem stretch_add (u) {k} (hk : k < 7) (n) :
    whole (stretch u (2 ^ k)) + (fun s => whole (stretch u n) (s.1, partner ⟨k, by omega⟩ s.2)) = whole (stretch u (2 ^ k + n)) :=
  funext fun s => by simp only [whole, stretch, partner, hk, if_true, sum_range_add, along_along, Pi.add_apply, Int.cast_add]
def doubled (u : Slot → ℤ) (k : ℕ) : Slot → ℤ :=
  if k < 8 then stretch u (2 ^ k) else fun s => stretch u 128 s + stretch u 128 (s.1, partner 7 s.2)
theorem doubled_succ (u) {k} (hk : k < 8) :
    whole (doubled u k) + (fun s => whole (doubled u k) (s.1, partner ⟨k, by omega⟩ s.2)) = whole (doubled u (k + 1)) := by
  rcases (by omega : k < 7 ∨ k = 7) with h | rfl
  · rw [doubled, doubled, if_pos hk, if_pos (by omega), stretch_add u h, pow_succ, mul_two]
  · exact funext fun s => by simp [doubled, whole]
variable [hF : Fact First] {r : Run} {x : Ct} {c : ℕ → Ct} {l : ℕ} {f : U} {u : Slot → ℤ}
theorem gives_doubled (hx : Has r x l f 4 (whole u)) : Gives r (loop (fun k c => do
    pure (update c (k + 1) (← add (c k) (← apply (c k) (.rs k))))) (fun _ => x) 8)
    fun c => ∀ k ≤ 8, Has r (c k) l f 4 (whole (doubled u k)) := by
  refine Gives.loop (fun i (c : ℕ → Ct) => ∀ k ≤ i, Has r (c k) l f 4 (whole (doubled u k))) (fun k hk => ?_) 8
    fun i hi c hc => (gives_rs (hc i le_rfl) le_rfl (by omega : i < 9)).bind fun _ ha =>
      (gives_add (hc i le_rfl) ha).bind fun _ hb => .pure fun k hk => ?_
  · obtain rfl : k = 0 := by omega
    exact hx.cast rfl rfl (funext fun s => by simp [doubled, stretch, along_zero, whole])
  · rcases eq_or_ne k (i + 1) with rfl | ne
    · rw [update_self]; exact hb.cast (min_self _) rfl (doubled_succ u hi)
    · rw [update_of_ne ne]; exact hc k (by omega)
theorem gives_firsts (hc : ∀ k ≤ 8, Has r (c k) l f 4 (whole (doubled u k))) : ∀ b t, (∀ k ∈ b :: t, k < 7) →
    Gives r (firsts c (b :: t)) (Has r · l f 4 (whole (stretch u ((b :: t).map (2 ^ ·)).sum)))
  | b, [], h => .pure (by
    have := h b (by simp)
    simpa [doubled, show b < 8 by omega] using hc b (by omega))
  | b, b' :: t, h => have hb := h b (by simp)
    (gives_firsts hc b' t fun k hk => h k (by simp [hk])).bind fun _ x => (gives_rs x le_rfl (by omega : b < 9)).bind fun _ y =>
      (gives_add (hc b (by omega)) y).mono fun _ z => z.cast (min_self _) rfl (by
        rw [doubled, if_pos (by omega)]; exact stretch_add u hb _)
omit hF

def coinSpot (q : Fin 20) (i : ℕ) : Spot := (q + if i < 256 then 0 else 10, .ofNat 256 i)
def coinPlace : Fin 7 → Fin 20 := ![0, 2, 3, 4, 6, 8, 9]
theorem headSpot_inl : ∀ k (i : Fin 346), noiseSpot k (.inl i) = coinSpot (coinPlace k) i := by decide +kernel
theorem coin_first : ∀ k, noiseSpot k (.inl 0) = (coinPlace k, 0) := by decide
theorem coin_low : ∀ q, ∀ i < 128, coinSpot q i = (q, rotate 0 i) ∧ coinSpot q (128 + i) = (q, rotate (0 + 128) i) ∧
    (i < 90 → coinSpot q (128 + 128 + i) = (q + 10, rotate 0 i)) := by decide +kernel
theorem coin_all (u : Slot → ℤ) (k) : doubled u 8 (0, coinPlace k, 0) + stretch u 90 (0, partner 8 (coinPlace k, 0)) =
    ∑ i : Fin 346, u (0, noiseSpot k (.inl i)) := by
  simp only [headSpot_inl k]
  rw [Fin.sum_univ_eq_sum_range (fun i => u (0, coinSpot (coinPlace k) i)) (128 + 128 + 90), sum_range_add, sum_range_add]
  simp only [doubled, stretch, Nat.lt_irrefl, if_false]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine sum_congr rfl fun i hi => ?_ <;> rw [mem_range] at hi
  · rw [(coin_low _ i hi).1]
  · rw [(coin_low _ i hi).2.1]; rfl
  · rw [(coin_low _ i (by omega)).2.2 hi]; rfl
theorem coin_second (u : Slot → ℤ) (k) :
    stretch u 123 (0, coinPlace k, 0) = ∑ i : Fin 346 with i.val < 123, u (0, noiseSpot k (.inl i)) := by
  simp only [headSpot_inl k, sum_filter]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < 123 then u (0, coinSpot (coinPlace k) i) else 0) 346,
    ← sum_filter, show filter (· < 123) (range 346) = range 123 from by ext; simp; omega]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [(coin_low _ i (by omega)).1]

theorem pick {ι : Type} [Fintype ι] (rows : Finset (Fin 3 × Fin 20)) (p : ι → Spot) (w : ι → ZMod P4) (g : Slot → ZMod P4)
    (h : ∀ i, (0, (p i).1) ∈ rows) :
    ∑ r ∈ rows, ∑ a, (if r.1 ≠ 0 then 0 else ∑ i, if p i = (r.2, a) then w i else 0) * g (r.1, r.2, a) =
      ∑ i, w i * g (0, p i) := by
  have one (r : Fin 3 × Fin 20) (a) : (if r.1 ≠ 0 then 0 else ∑ i, if p i = (r.2, a) then w i else 0) * g (r.1, r.2, a) =
      ∑ i, if (0, (p i).1) = r then if (p i).2 = a then w i * g (0, p i) else 0 else 0 := by
    obtain ⟨z, q⟩ := r
    by_cases hz : z = 0
    · subst hz
      simp only [ne_eq, not_true, if_false, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      generalize p i = s
      obtain ⟨q', a'⟩ := s
      by_cases q' = q <;> by_cases a' = a <;> simp [*]
    · simp [hz, Ne.symm hz]
  simp only [one]
  rw [sum_comm' (t' := univ) (s' := fun _ => rows) (by simp)]
  simp only [sum_comm (s := rows) (t := (univ : Finset ι))]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp [h i]

theorem digit (b : Fin 12 → ℕ) (h : ∀ i, b i ≤ 1) (j : Fin 12) : (∑ i, b i * 2 ^ (11 - i.val)) / 2 ^ (11 - j.val) % 2 = b j := by
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7; have := h 8
  have := h 9; have := h 10; have := h 11
  fin_cases j <;> simp [Fin.sum_univ_succ] <;> omega
end Graupel.Proof.Noise.Slots.Outs
