import Quantum.Lift.Proof.BallInverseStream
/-! # The backward shuffle undoes SampleInBall, one to one in its choices -/
noncomputable section
namespace Common.BallInverse
open Classical Finset Challenge
set_option linter.constructorNameAsVariable false
attribute [local irreducible] ball Challenge.part

theorem steps_concat (a n : ℕ) : steps a (n + 1) = steps a n ++ [idx (a + n)] := by
  simp [steps, List.range'_concat]
theorem steps_length (a n : ℕ) : (steps a n).length = n := by simp [steps]
theorem shuffle_append (h : ℕ → Bool) (l₂ : List (Fin 256)) (a₂ : List Byte) : ∀ (l₁ : List (Fin 256)) (c : Fin 256 → ℤ)
    (a₁ : List Byte), a₁.length = l₁.length → shuffle h (l₁ ++ l₂) c (a₁ ++ a₂) = shuffle h l₂ (shuffle h l₁ c a₁) a₂
  | [], c, [], _ => rfl
  | i :: l, c, j :: a, e => shuffle_append h l₂ a₂ l _ a (by simpa using e)
theorem shuffle_congr {h h' : ℕ → Bool} : ∀ (is : List (Fin 256)) (c : Fin 256 → ℤ) (a : List Byte),
    (∀ i ∈ is, h (i + τ - 256) = h' (i + τ - 256)) → shuffle h is c a = shuffle h' is c a
  | [], _, _, _ => rfl
  | i :: is, c, a, e => by
    simp only [shuffle]
    rw [e i (by simp)]
    exact shuffle_congr is _ _ fun x hx => e x (by simp [hx])
theorem sign_index {m : ℕ} (hm : m < 49) : (idx (207 + m)).val + τ - 256 = m := by
  rw [idx_val (by omega)]; unfold τ; omega
theorem mem_steps {i : Fin 256} {n : ℕ} (hn : n ≤ 49) (hi : i ∈ steps 207 n) : ∃ m < n, i = idx (207 + m) := by
  simp only [steps, List.mem_map, List.mem_range'] at hi
  obtain ⟨x, ⟨h1, h2⟩, rfl⟩ := hi
  refine ⟨x - 207, by omega, ?_⟩
  rw [show 207 + (x - 207) = x by omega]
theorem shuffle_steps_congr {h h' : ℕ → Bool} {n : ℕ} (hn : n ≤ 49) (c : Fin 256 → ℤ) (a : List Byte)
    (e : ∀ m < n, h m = h' m) : shuffle h (steps 207 n) c a = shuffle h' (steps 207 n) c a :=
  shuffle_congr _ _ _ fun i hi => by
    obtain ⟨m, hm, rfl⟩ := mem_steps hn hi
    rw [sign_index (by omega)]; exact e m hm
theorem shuffle_part (h : ℕ → Bool) (n : ℕ) : ∀ (a m : ℕ) (c : Fin 256 → ℤ) (js : List Byte), a + n ≤ 256 →
    c ∈ Challenge.part m a → List.Forall₂ (· ≤ ·) js (steps a n) → shuffle h (steps a n) c js ∈ Challenge.part (m + n) (a + n) := by
  induction n with
  | zero => intro a m c js _ hc hj; cases hj; simpa [steps, shuffle] using hc
  | succ n ih =>
    intro a m c js han hc hj
    rw [steps_succ] at hj ⊢
    cases hj with
    | cons h0 hj' =>
      rename_i j js'
      have ha : (idx a).val = a := idx_val (by omega)
      have h2 := swapIn_mem_part (h ((idx a).val + τ - 256)) (by rw [ha]; exact hc) h0
      rw [ha] at h2
      have := ih (a + 1) (m + 1) _ js' (by omega) h2 hj'
      simp only [shuffle, List.headD_cons, List.tail_cons, ha]
      rw [show m + 1 + n = m + (n + 1) by omega, show a + 1 + n = a + (n + 1) by omega] at this
      exact this

theorem mem_places {c : Fin 256 → ℤ} {p : Fin 256} : p ∈ places c ↔ c p ≠ 0 := by
  rw [places, List.mem_filter, decide_eq_true_iff]; exact and_iff_right (List.mem_finRange p)
theorem places_nodup (c : Fin 256 → ℤ) : (places c).Nodup := (List.nodup_finRange _).filter _
theorem places_length {c : Fin 256 → ℤ} {m : ℕ} (hc : c ∈ ball m) : (places c).length = m := by
  rw [← List.toFinset_card_of_nodup (places_nodup c), ← (mem_ball.1 hc).2, Challenge.weight]
  exact congrArg card (Finset.ext fun p => by rw [List.mem_toFinset, mem_places, mem_filter]; exact (and_iff_right (mem_univ p)).symm)
theorem swapOut_mem_part {n : ℕ} {t j : Fin 256} {c : Fin 256 → ℤ} (hc : c ∈ Challenge.part (n + 1) (t.val + 1)) (hj : c j ≠ 0) :
    swapOut t j c ∈ Challenge.part n t.val ∧ j ≤ t := by
  rw [mem_part] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have hjt : j ≤ t := by
    by_contra hn
    exact hj (h3 j (by have := not_le.mp hn; exact Fin.lt_def.mp this))
  have hs := swapIn_swapOut t j c (h1 j) hj
  have hz : swapOut t j c t = 0 := by simp [swapOut_apply]
  have w := weight_swapIn (j := j) (decide (c j = -1)) hz
  rw [hs, h2] at w
  refine ⟨mem_part.2 ⟨fun k => ?_, by omega, fun k hk => ?_⟩, hjt⟩
  · rw [swapOut_apply]; split_ifs
    · simp
    · exact h1 t
    · exact h1 k
  · rw [swapOut_apply]
    split_ifs with a b
    · rfl
    · subst b; exact absurd (Fin.le_def.mp hjt) (by have := Fin.val_ne_of_ne a; omega)
    · exact h3 k (by have := Fin.val_ne_of_ne a; omega)

theorem back_congr {k k' : ℕ → ℕ} (n : ℕ) : ∀ (c : Fin 256 → ℤ), (∀ m < n, k m = k' m) → back n c k = back n c k' := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro c e
    simp only [back, e n (by omega), ih _ fun m hm => e m (by omega)]

/-- The backward shuffle gives accepted bytes and signs whose shuffle is c. -/
theorem back_spec (n : ℕ) : n ≤ 49 → ∀ (c : Fin 256 → ℤ), c ∈ Challenge.part n (207 + n) → ∀ (k : ℕ → ℕ), (∀ m < n, k m ≤ m) →
    (back n c k).1.length = n ∧ (back n c k).2.length = n ∧ List.Forall₂ (· ≤ ·) (back n c k).1 (steps 207 n) ∧
    ∀ h : ℕ → Bool, (∀ m < n, h m = (back n c k).2.getD m false) → shuffle h (steps 207 n) 0 (back n c k).1 = c := by
  induction n with
  | zero =>
    intro _ c hc _ _
    rw [part_zero, mem_singleton] at hc; subst hc
    exact ⟨rfl, rfl, .nil, fun _ _ => rfl⟩
  | succ n ih =>
    intro hn c hc k hk
    have ht : (idx (207 + n)).val = 207 + n := idx_val (by omega)
    have hl := places_length (mem_ball.2 ⟨(mem_part.1 hc).1, (mem_part.1 hc).2.1⟩)
    have hkn : k n < (places c).length := by rw [hl]; have := hk n (by omega); omega
    set j := (places c).getD (k n) 0 with hjdef
    have hjm : j ∈ places c := by rw [hjdef, List.getD_eq_getElem _ _ hkn]; exact List.getElem_mem _
    have hc' : c ∈ Challenge.part (n + 1) ((idx (207 + n)).val + 1) := by rw [ht]; exact hc
    obtain ⟨hp, hjt⟩ := swapOut_mem_part hc' (mem_places.1 hjm)
    rw [ht] at hp
    obtain ⟨l1, l2, l3, l4⟩ := ih (by omega) _ hp k fun m hm => hk m (by omega)
    have e : back (n + 1) c k = ((back n (swapOut (idx (207 + n)) j c) k).1 ++ [j],
        (back n (swapOut (idx (207 + n)) j c) k).2 ++ [decide (c j = -1)]) := rfl
    rw [e]
    refine ⟨by simp [l1], by simp [l2], ?_, fun h hh => ?_⟩
    · rw [steps_concat]
      exact List.rel_append l3 (.cons hjt .nil)
    · rw [steps_concat, shuffle_append _ _ _ _ _ _ (by rw [l1, steps_length])]
      have s1 : shuffle h (steps 207 n) 0 (back n (swapOut (idx (207 + n)) j c) k).1 = swapOut (idx (207 + n)) j c :=
        l4 h fun m hm => by rw [hh m (by omega), List.getD_append _ _ _ _ (by rw [l2]; exact hm)]
      rw [s1]
      simp only [shuffle, List.headD_cons]
      have hb : h ((idx (207 + n)).val + τ - 256) = decide (c j = -1) := by
        rw [sign_index (by omega), hh n (by omega), List.getD_append_right _ _ _ _ (by rw [l2])]
        simp [l2]
      rw [hb]
      exact swapIn_swapOut _ _ c ((mem_part.1 hc).1 j) (mem_places.1 hjm)

theorem forall₂_concat {l₁ : List Byte} {l₂ : List (Fin 256)} {a : Byte} {b : Fin 256} (e : l₁.length = l₂.length)
    (h : List.Forall₂ (· ≤ ·) (l₁ ++ [a]) (l₂ ++ [b])) : List.Forall₂ (· ≤ ·) l₁ l₂ ∧ a ≤ b := by
  have h1 := List.forall₂_take l₁.length h
  have h2 := List.forall₂_drop l₁.length h
  rw [List.take_left' rfl, e, List.take_left' rfl] at h1
  rw [List.drop_left' rfl] at h2
  rw [e, List.drop_left' rfl] at h2
  cases h2 with
  | cons hab _ => exact ⟨h1, hab⟩
theorem split_last {α : Type} {l : List α} {n : ℕ} (h : l.length = n + 1) : ∃ l' x, l = l' ++ [x] ∧ l'.length = n := by
  have ne : l ≠ [] := List.ne_nil_of_length_eq_add_one h
  exact ⟨l.dropLast, l.getLast ne, (List.dropLast_append_getLast ne).symm, by simp [h]⟩
theorem sgn_decide (b : Bool) : decide (sgn b = -1) = b := by cases b <;> simp [sgn]

/-- Each accepted bytes and signs whose shuffle is c come from some choices. -/
theorem back_onto (n : ℕ) : n ≤ 49 → ∀ (js : List Byte) (bs : List Bool), js.length = n → bs.length = n →
    List.Forall₂ (· ≤ ·) js (steps 207 n) → ∃ k : ℕ → ℕ, (∀ m < n, k m ≤ m) ∧
      back n (shuffle (fun m => bs.getD m false) (steps 207 n) 0 js) k = (js, bs) := by
  induction n with
  | zero =>
    intro _ js bs hj hb _
    refine ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
    rw [List.length_eq_zero_iff.1 hj, List.length_eq_zero_iff.1 hb]; rfl
  | succ n ih =>
    intro hn js bs hj hb hf
    obtain ⟨js', j, rfl, hj'⟩ := split_last hj
    obtain ⟨bs', b, rfl, hb'⟩ := split_last hb
    rw [steps_concat] at hf
    obtain ⟨hf', hjt⟩ := forall₂_concat (by rw [hj', steps_length]) hf
    set t := idx (207 + n)
    have ht : t.val = 207 + n := idx_val (by omega)
    set h : ℕ → Bool := fun m => (bs' ++ [b]).getD m false
    have hh : ∀ m < n, h m = bs'.getD m false := fun m hm => List.getD_append _ _ _ _ (by rw [hb']; exact hm)
    have hbn : h n = b := by
      simp only [h]; rw [List.getD_append_right _ _ _ _ (by rw [hb'])]; simp [hb']
    set c' := shuffle (fun m => bs'.getD m false) (steps 207 n) 0 js'
    have hc' : c' ∈ Challenge.part n (207 + n) := by
      have := shuffle_part (fun m => bs'.getD m false) n 207 0 0 js' (by omega) (by rw [part_zero]; simp) hf'
      rw [zero_add] at this; exact this
    have hct : c' t = 0 := (mem_part.1 hc').2.2 t (by rw [ht])
    have e1 : shuffle h (steps 207 (n + 1)) 0 (js' ++ [j]) = swapIn t j b c' := by
      rw [steps_concat, shuffle_append _ _ _ _ _ _ (by rw [hj', steps_length]),
        shuffle_steps_congr (by omega) _ _ hh]
      simp only [shuffle, List.headD_cons]
      rw [sign_index (by omega), hbn]
    rw [e1]
    set c := swapIn t j b c'
    have hc : c ∈ Challenge.part (n + 1) (207 + (n + 1)) := by
      have := swapIn_mem_part b (by rw [ht]; exact hc') hjt
      rwa [ht, show 207 + n + 1 = 207 + (n + 1) by omega] at this
    have hcj : c j = sgn b := by simp [c, swapIn_apply]
    have hjm : j ∈ places c := mem_places.2 (by rw [hcj]; exact sgn_ne_zero b)
    have hl := places_length (mem_ball.2 ⟨(mem_part.1 hc).1, (mem_part.1 hc).2.1⟩)
    set x := (places c).idxOf j
    have hx : x < (places c).length := List.idxOf_lt_length_iff.2 hjm
    have hgx : (places c).getD x 0 = j := by rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_idxOf hx
    obtain ⟨k', hk', e'⟩ := ih (by omega) js' bs' hj' hb' hf'
    refine ⟨fun m => if m = n then x else k' m, fun m hm => ?_, ?_⟩
    · by_cases e : m = n
      · subst e; simp only [if_true]; omega
      · simp only [e, if_false]; exact hk' m (by omega)
    · have e2 : back (n + 1) c (fun m => if m = n then x else k' m) =
          ((back n (swapOut t ((places c).getD x 0) c) (fun m => if m = n then x else k' m)).1 ++ [(places c).getD x 0],
           (back n (swapOut t ((places c).getD x 0) c) (fun m => if m = n then x else k' m)).2 ++
             [decide (c ((places c).getD x 0) = -1)]) := by simp only [back, if_true]; rfl
      rw [e2, hgx, swapOut_swapIn _ _ _ _ hct, back_congr n _ (k' := k') fun m hm => by simp [Nat.ne_of_lt hm], e', hcj,
        sgn_decide]

/-- Different choices give different bytes or signs. -/
theorem back_inj (n : ℕ) : n ≤ 49 → ∀ (c : Fin 256 → ℤ), c ∈ Challenge.part n (207 + n) → ∀ (k k' : ℕ → ℕ),
    (∀ m < n, k m ≤ m) → (∀ m < n, k' m ≤ m) → back n c k = back n c k' → ∀ m < n, k m = k' m := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ m hm; exact absurd hm (Nat.not_lt_zero _)
  | succ n ih =>
    intro hn c hc k k' hk hk' e m hm
    have hl := places_length (mem_ball.2 ⟨(mem_part.1 hc).1, (mem_part.1 hc).2.1⟩)
    have hkn : k n < (places c).length := by rw [hl]; have := hk n (by omega); omega
    have hkn' : k' n < (places c).length := by rw [hl]; have := hk' n (by omega); omega
    set t := idx (207 + n)
    have ht : t.val = 207 + n := idx_val (by omega)
    have l1 := (back_spec n (by omega) _ ((swapOut_mem_part (t := t) (j := (places c).getD (k n) 0) (by rw [ht]; exact hc)
      (mem_places.1 (by rw [List.getD_eq_getElem _ _ hkn]; exact List.getElem_mem _))).1 |> fun h => by rw [ht] at h; exact h) k
      fun m hm => hk m (by omega)).1
    have l1' := (back_spec n (by omega) _ ((swapOut_mem_part (t := t) (j := (places c).getD (k' n) 0) (by rw [ht]; exact hc)
      (mem_places.1 (by rw [List.getD_eq_getElem _ _ hkn']; exact List.getElem_mem _))).1 |> fun h => by rw [ht] at h; exact h) k'
      fun m hm => hk' m (by omega)).1
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [back] at e1 e2
    obtain ⟨a1, a2⟩ := List.append_inj e1 (by rw [l1, l1'])
    have hj : k n = k' n := by
      have := List.head_eq_of_cons_eq a2
      rw [List.getD_eq_getElem _ _ hkn, List.getD_eq_getElem _ _ hkn'] at this
      exact (List.Nodup.getElem_inj_iff (places_nodup c)).1 this
    by_cases hmn : m = n
    · subst hmn; exact hj
    · have hjj : (places c).getD (k' n) 0 = (places c).getD (k n) 0 := by rw [hj]
      rw [hjj] at a1 e2
      have b2 := (List.append_inj e2 (by
        rw [(back_spec n (by omega) _ ((swapOut_mem_part (t := t) (j := (places c).getD (k n) 0) (by rw [ht]; exact hc)
          (mem_places.1 (by rw [List.getD_eq_getElem _ _ hkn]; exact List.getElem_mem _))).1 |> fun h => by rw [ht] at h; exact h)
          k fun m hm => hk m (by omega)).2.1,
          (back_spec n (by omega) _ ((swapOut_mem_part (t := t) (j := (places c).getD (k n) 0) (by rw [ht]; exact hc)
          (mem_places.1 (by rw [List.getD_eq_getElem _ _ hkn]; exact List.getElem_mem _))).1 |> fun h => by rw [ht] at h; exact h)
          k' fun m hm => hk' m (by omega)).2.1])).1
      have hp := (swapOut_mem_part (t := t) (j := (places c).getD (k n) 0) (by rw [ht]; exact hc)
          (mem_places.1 (by rw [List.getD_eq_getElem _ _ hkn]; exact List.getElem_mem _))).1
      rw [ht] at hp
      exact ih (by omega) _ hp k k' (fun m hm => hk m (by omega)) (fun m hm => hk' m (by omega)) (Prod.ext a1 b2) m
        (by omega)
end Common.BallInverse
