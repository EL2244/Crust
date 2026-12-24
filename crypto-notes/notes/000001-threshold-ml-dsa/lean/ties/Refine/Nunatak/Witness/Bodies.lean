import Refine.Nunatak.Proof.BodiesExpand
/-! # The premise on the streams can be met, and can fail -/
noncomputable section
namespace Refine.Nunatak.Witness
open Common Rust Set Classical

/-- The stream that repeats the bytes b. -/
def cycle {w : ℕ} [NeZero w] (b : Fin w → Fin 256) : Flow := fun i => b (.ofNat w i)
/-- Streams of zeros meet Enough, and a stream of bytes 255 holds no value to keep under any of the three rules. A stream
serves n values if each of n blocks of T candidates holds one that is kept. A candidate's bytes are its value and its unused
bits, one to one. No chance for a uniform stream is stated. A stream of bytes 1 holds a point of each field at once and values
below q without end, and a stream of zeros holds no point. -/
structure Streams : Prop where
  zeros : Enough fun _ _ => 0
  ones : ∀ R ∈ [Rule.modq, maskRule, mask'Rule], ∀ i, ¬ R.Finds (fun _ => 255) i
  blocks : ∀ (R : Rule) f i n T, (∀ k < n, ∃ t, T * k ≤ t ∧ t < T * (k + 1) ∧ R.value f (i + R.width * t) < R.bound) →
    R.Serves f i n
  modq : BijOn (fun b : Fin 3 → Fin 256 => (Rule.modq.value (cycle b) 0, (b 2).val / 128)) univ (Iio (2 ^ 23) ×ˢ Iio 2)
  mask : BijOn (fun b : Fin 2 → Fin 256 => (maskRule.value (cycle b) 0, (b 1).val / 2)) univ (Iio 512 ×ˢ Iio 128)
  mask' : BijOn (fun b : Fin 2 → Fin 256 => (mask'Rule.value (cycle b) 0, (b 0).val / 32 + 8 * b 1)) univ (Iio 32 ×ˢ Iio 2048)
  points : WordPoint (fun _ => 1) 0 0 ∧ ResiduePoint (fun _ => 1) 0 0 ∧ ∀ n, Rule.modq.Serves (fun _ => 1) 0 n
  nodes : ∀ m, ¬ WordPoint (fun _ => 0) 0 m ∧ ¬ ResiduePoint (fun _ => 0) 0 m

theorem blocks (R : Rule) (f : Flow) (i n T : ℕ)
    (h : ∀ k < n, ∃ t, T * k ≤ t ∧ t < T * (k + 1) ∧ R.value f (i + R.width * t) < R.bound) : R.Serves f i n := by
  have key : ∀ k ≤ n, (∃ m ≤ T * k, R.place f i k = i + R.width * m) ∧ R.Serves f i k := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨⟨0, le_rfl, rfl⟩, fun _ h => absurd h (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨⟨m, hm, e⟩, s⟩ := ih (by omega)
      obtain ⟨t, h1, h2, h3⟩ := h k hk
      have at' : R.value f (R.place f i k + R.width * (t - m)) < R.bound := by
        rwa [e, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
      have F : R.Finds f (R.place f i k) := ⟨_, at'⟩
      have le : R.refused f (R.place f i k) ≤ t - m := by rw [Rule.refused, dif_pos F]; exact Nat.find_min' F at'
      refine ⟨⟨m + (R.refused f (R.place f i k) + 1), by omega, ?_⟩, fun u hu => ?_⟩
      · rw [Rule.place_succ, Nat.mul_add, ← Nat.add_assoc, ← e]; rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with c | rfl
        exacts [s u c, F]
  exact (key n le_rfl).2
theorem masked_value (bound k : ℕ) (f : Flow) (i : ℕ) :
    (Rule.masked bound (2 ^ k - 1)).value f i = ((f i).val + 256 * (f (i + 1)).val) % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod ..

theorem streams : Streams where
  zeros := by
    have z (R : Rule) (h : ∀ i, R.value (fun _ => 0) i < R.bound) (i n) : R.Serves (fun _ => 0) i n := fun _ _ => ⟨0, h _⟩
    have a := z Rule.modq fun _ => (by decide : 0 + 256 * 0 + 65536 * (0 % 128) < q)
    have b := z maskRule fun _ => (by decide : (0 + 256 * 0) &&& 511 < 342)
    have c := z mask'Rule fun _ => (by decide : (0 + 256 * 0) &&& 31 < 18)
    exact ⟨a _ _, ⟨b _ _, c _ _⟩, a _ _, a _ _, a _ _⟩
  ones R hR i := by
    rintro ⟨t, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    exacts [absurd h (by decide : ¬ 255 + 256 * 255 + 65536 * (255 % 128) < q),
      absurd h (by decide : ¬ (255 + 256 * 255) &&& 511 < 342), absurd h (by decide : ¬ (255 + 256 * 255) &&& 31 < 18)]
  blocks := blocks
  modq := by
    have v (b : Fin 3 → Fin 256) : Rule.modq.value (cycle b) 0 = b 0 + 256 * b 1 + 65536 * ((b 2).val % 128) := rfl
    refine ⟨fun b _ => ?_, fun a _ b _ e => ?_, fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_⟩
    · have := (b 0).isLt; have := (b 1).isLt; have := (b 2).isLt
      simp only [mem_prod, mem_Iio, v]; omega
    · simp only [v, Prod.mk.injEq] at e
      have := (a 0).isLt; have := (a 1).isLt; have := (b 0).isLt; have := (b 1).isLt
      funext j; fin_cases j <;> exact Fin.ext (by simp only [Fin.reduceFinMk]; omega)
    · simp only [mem_Iio] at hx hy
      refine ⟨![⟨x % 256, by omega⟩, ⟨x / 256 % 256, by omega⟩, ⟨x / 65536 + 128 * y, by omega⟩], trivial, ?_⟩
      simp only [v, Prod.mk.injEq]; simp; omega
  mask := by
    have v (b : Fin 2 → Fin 256) : maskRule.value (cycle b) 0 = ((b 0).val + 256 * b 1) % 2 ^ 9 := masked_value 342 9 _ 0
    refine ⟨fun b _ => ?_, fun a _ b _ e => ?_, fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_⟩
    · have := (b 1).isLt
      simp only [mem_prod, mem_Iio, v]; omega
    · simp only [v, Prod.mk.injEq] at e
      have := (a 0).isLt; have := (b 0).isLt
      funext j; fin_cases j <;> exact Fin.ext (by simp only [Fin.reduceFinMk]; omega)
    · simp only [mem_Iio] at hx hy
      refine ⟨![⟨x % 256, by omega⟩, ⟨x / 256 + 2 * y, by omega⟩], trivial, ?_⟩
      simp only [v, Prod.mk.injEq]; simp; omega
  mask' := by
    have v (b : Fin 2 → Fin 256) : mask'Rule.value (cycle b) 0 = ((b 0).val + 256 * b 1) % 2 ^ 5 := masked_value 18 5 _ 0
    refine ⟨fun b _ => ?_, fun a _ b _ e => ?_, fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_⟩
    · have := (b 0).isLt; have := (b 1).isLt
      simp only [mem_prod, mem_Iio, v]; omega
    · simp only [v, Prod.mk.injEq] at e
      have := (a 0).isLt; have := (b 0).isLt
      funext j; fin_cases j <;> exact Fin.ext (by simp only [Fin.reduceFinMk]; omega)
    · simp only [mem_Iio] at hx hy
      refine ⟨![⟨x + 32 * (y % 8), by omega⟩, ⟨y / 8, by omega⟩], trivial, ?_⟩
      simp only [v, Prod.mk.injEq]; simp; omega
  points := by
    have s (n : ℕ) : Rule.modq.Serves (fun _ => 1) 0 n := fun _ _ => ⟨0, (by decide : 1 + 256 * 1 + 65536 * (1 % 128) < q)⟩
    refine ⟨⟨by decide, fun _ h => absurd h (by omega)⟩, ⟨s _, fun h => ?_, fun _ h => absurd h (by omega)⟩, s⟩
    exact absurd h.2 (by decide : ¬ 1 + 256 * 1 + 65536 * (1 % 128) < 2 ^ 16)
  nodes m := ⟨fun h => absurd h.1 (by show ¬ 2 ^ 16 ≤ number (List.replicate 32 0); decide),
    fun h => h.2.1 (by show Constant (List.replicate 11 0); exact ⟨by decide, by decide⟩)⟩

end Refine.Nunatak.Witness
