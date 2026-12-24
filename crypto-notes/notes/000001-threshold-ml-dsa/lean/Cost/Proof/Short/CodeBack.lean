import Cost.Proof.Short.CodeHint
/-! # Products with the transposed challenges, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common Common.Ladder ShortLived Val Cost.Mldsa Cost.Ladder Finset
open Data (code)
variable {E : Library} {v : Val} {c c' c₀ : Code} {m m' m₀ n k : ℕ}

/-- A sum of up to 2^13 vectors. -/
theorem sum_vectors {f : Fin n → Fin k → ℤ} (hn : n ≤ 2 ^ 13) (zero : Ev E v (0 : Fin k → ℤ) (table (sized 3)) c₀ m₀)
    (h : ∀ i : Fin n, Ev E (pair v (num i)) (f i) (table (sized 80)) c m)
    (add : ∀ (x y : Fin k → ℤ) u w, table (sized 100) x u → table (sized 80) y w → Ev E (pair u w) (x + y) (table (sized 102)) c' m') :
    Ev E v (∑ i, f i) (table (sized 100)) (upTo n c₀ (.comp c' (.pair .snd (.comp c .fst)))) (n * (m + m' + 50) + m₀ + 24) := by
  have s := (wd_slots hn).1
  let P (i : ℕ) : Fin k → ℤ := ∑ j ∈ range i, wide_tight f 0 j
  have fit {i : ℕ} (hi : i ≤ n) {t : Val} (u : ∀ e, t.get (code e).path = code (P i e) ∧ (P i e).natAbs ≤ i * 2 ^ 77) :
      table (sized 100) (P i) t := fun e => ⟨(u e).1, (u e).1 ▸ code_int (b := 96) (by have := (u e).2; omega)⟩
  refine (Ev.upTo (m := m + m' + 5) (fun i t => ∀ e, t.get (code e).path = code (P i e) ∧ (P i e).natAbs ≤ i * 2 ^ 77) zero
    (fun t u e => ⟨(u e).1, by simp [P]⟩) (fun i hi t u => ?_) fun t u => sum_wide f ▸ fit le_rfl u).le
    (by have := Nat.mul_le_mul_left n (show m + m' + 5 + 2 * n.size + 17 ≤ m + m' + 50 by omega); omega)
  have b (e) : (f ⟨i, hi⟩ e).natAbs ≤ 2 ^ 77 := by
    obtain ⟨w, -, -, g, -⟩ := (h ⟨i, hi⟩).out
    have := (size_int (f ⟨i, hi⟩ e)).1; have := (g e).1 ▸ (g e).2
    exact (Nat.size_le.1 (by omega)).le
  refine (((ev_snd (fit hi.le u)).via (h ⟨i, hi⟩).inRound (add _ _)).as fun t' u' e => ?_).le (by omega)
  have : P (i + 1) e = (P i + f ⟨i, hi⟩) e := by simp only [P, sum_range_succ, wide_lt hi]
  rw [this]
  exact ⟨(u' e).1, (Int.natAbs_add_le _ _).trans (by have := (u e).2; have := b e; omega)⟩
theorem vector_parts : ∀ k ∈ [256, 5 * 256, 6 * 256],
    (Made 60 fun c => ∀ E v, Ev E v (0 : Fin k → ℤ) (table (sized 3)) c 130000) ∧
    Made 200 fun c => ∀ E (x y : Fin k → ℤ) u w, table (sized 100) x u → table (sized 80) y w →
      Ev E (pair u w) (x + y) (table (sized 102)) c 3800000 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> exact ⟨⟨_, fun E v => Ev.le inferInstance (by decide +kernel), Sized.out.trans (by decide +kernel)⟩,
    _, fun E x y u w p p' => have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩; Ev.le inferInstance (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem conj_made : Made 200 fun k => ∀ E (x : Fin 256 → ℤ) w, ball x w → Ev E w (Negacyclic.conj x) (table (sized 6)) k 200000 :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    have e : Negacyclic.conj x = fun j => if j.val = 0 then x j else -x (j - j - j) := funext fun j => by
      rw [Negacyclic.conj, sub_self, zero_sub]
      by_cases h : j = 0
      · simp [h]
      · rw [if_neg h, if_neg (by simpa using h)]
    rw [e]
    exact Ev.mono (r := table (sized _)) inferInstance (fun _ y i => sized_up (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance {x s} [g : Ev E v x s c m] [e : Sub s ball] : Ev E v (Negacyclic.conj x) (table (sized 6)) (.comp conj_made.code c) (m + 200000 + 1) :=
  g.use e (conj_made.spec E x)
theorem times_made : Made 520 fun k => ∀ E (x y : Fin 256 → ℤ) u w, table (sized 6) x u → ball y w →
    Ev E (pair u w) (Negacyclic.mul x y) (table (sized 80)) k 110000000 :=
  ⟨_, fun E x y u w p p' => have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    Ev.mono (r := table (sized _)) (e := fun k => ∑ e, (if e ≤ k then x (k - e) else -x (k - e)) * y e) inferInstance
      (fun _ y i => sized_up (by decide +kernel) (y i)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem held_index (hn : n ≤ 2 ^ 13) (i : Fin n) : sized 15 i (num i) := sized_up (wd_slots hn).2 (size_fin i le_rfl)
theorem gram_made (hn : n ≤ 2 ^ 13) : Made 1100 fun k => ∀ E (cs : Fin n → Fin 256 → ℤ) w, table ball cs w →
    Ev E w (gram cs) (table (sized 100)) k (n * 114100000 + 130024) := by
  have : Sized (.num n) 15 := ⟨Nat.succ_le_succ (wd_slots hn).1⟩
  have V := vector_parts 256 (by simp)
  apply Exists.intro
  refine ⟨fun E cs w p => ?_, ?_⟩
  · have : Has _ cs w := ⟨p⟩
    refine (sum_vectors hn (V.1.spec E w) (fun i => have : Has _ i (num i) := ⟨held_index hn i⟩
      (inferInstance : Ev E (pair w (num i)) (Negacyclic.conj (cs i)) _ _ _).via (inferInstance : Ev E (pair w (num i)) (cs i) _ _ _)
        (times_made.spec E _ _)) (V.2.spec E)).le ?_
    exact (add_assoc _ _ _).trans_le (Nat.add_le_add (Nat.mul_le_mul_left n (by decide +kernel)) le_rfl)
  · exact Sized.out.trans (by decide +kernel)
theorem back_made (hn : n ≤ 2 ^ 13) : ∀ k ∈ [5, 6], Made 1100 fun c => ∀ E (cs : Fin n → Fin 256 → ℤ) (h : Fin n → Vec k ℤ) u w,
    table ball cs u → table (table (sized 60)) h w → Ev E (pair u w) (back cs h) (table (sized 100)) c (n * 1300000000 + 130024) := by
  have : Sized (.num n) 15 := ⟨Nat.succ_le_succ (wd_slots hn).1⟩
  have V := vector_parts (5 * 256) (by simp); have V' := vector_parts (6 * 256) (by simp)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_⟩
  apply Exists.intro; refine ⟨fun E cs h u w p p' => ?_, ?_⟩
  · have : Has _ cs u := ⟨p⟩; have : Has _ h w := ⟨p'⟩
    refine (sum_vectors hn (V.1.spec E _) (fun i => have : Has _ i (num i) := ⟨held_index hn i⟩
      (inferInstance : Ev E (pair (pair u w) (num i)) (scale (Negacyclic.conj (cs i)) (h i)) (table (sized _)) _ _).as
        fun _ y j => sized_up (by decide +kernel) (y j)) (V.2.spec E)).le ?_
    exact (add_assoc _ _ _).trans_le (Nat.add_le_add (Nat.mul_le_mul_left n (by decide +kernel)) le_rfl)
  · exact Sized.out.trans (by decide +kernel)
  apply Exists.intro; refine ⟨fun E cs h u w p p' => ?_, ?_⟩
  · have : Has _ cs u := ⟨p⟩; have : Has _ h w := ⟨p'⟩
    refine (sum_vectors hn (V'.1.spec E _) (fun i => have : Has _ i (num i) := ⟨held_index hn i⟩
      (inferInstance : Ev E (pair (pair u w) (num i)) (scale (Negacyclic.conj (cs i)) (h i)) (table (sized _)) _ _).as
        fun _ y j => sized_up (by decide +kernel) (y j)) (V'.2.spec E)).le ?_
    exact (add_assoc _ _ _).trans_le (Nat.add_le_add (Nat.mul_le_mul_left n (by decide +kernel)) le_rfl)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Short
