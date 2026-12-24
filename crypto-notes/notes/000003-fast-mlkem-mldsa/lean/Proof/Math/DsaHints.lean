import Proof.Math.DsaBall
/-!
# Hints as masks

The code keeps the hints of a row as 256 bits: 32 bytes, read as a little-endian number (`little`).
-/
namespace PQ.Math.Dsa
open PQ.Spec PQ.Spec.Dsa

def ofMask (m : Nat) : Poly := poly fun j => if m.testBit j then 1 else 0

/-- The positions of the ones, in increasing order. -/
def places (m : Nat) : List Nat := (List.range 256).filter m.testBit

theorem ofMask_at (m : Nat) {j : Nat} (h : j < 256) : (ofMask m).at j = if m.testBit j then 1 else 0 := at_poly _ h

theorem count_ofMask (m : Nat) : (ofMask m).toList.count 1 = (places m).length := by
  rw [toList_eq, List.count_eq_countP, List.countP_map, places, ← List.countP_eq_length_filter]
  refine List.countP_congr fun j hj => ?_
  simp only [Function.comp, ofMask_at m (List.mem_range.1 hj)]
  cases m.testBit j <;> simp

theorem ones_ofMask (ms : List Nat) : ones (ms.map ofMask) = (ms.flatMap places).length := by
  simp only [ones, List.map_map, List.length_flatMap]
  rw [List.map_congr_left (g := fun m => (places m).length) fun m _ => by rw [Function.comp, count_ofMask]]

/-! ## Algorithm 20 -/

/-- The positions of all ones, zeros up to ω bytes, and the running counts. -/
def packHints (ω : Nat) (ms : List Nat) : List Byte :=
  (ms.flatMap places).map (.ofNat 8) ++ List.replicate (ω - (ms.flatMap places).length) 0 ++
    (List.range ms.length).map fun i => .ofNat 8 ((ms.take (i + 1)).flatMap places).length

theorem write_row (p : Nat → Bool) (c : List Byte) : ∀ (l : List Nat) (a : List Byte) (z : Nat), (l.filter p).length ≤ z →
    l.foldl (fun (s : List Byte × Nat) j => if p j then (s.1.set s.2 (.ofNat 8 j), s.2 + 1) else s) (a ++ List.replicate z 0 ++ c, a.length) =
      (a ++ (l.filter p).map (.ofNat 8) ++ List.replicate (z - (l.filter p).length) 0 ++ c, a.length + (l.filter p).length)
  | [], a, z, _ => by simp
  | j :: l, a, z, h => by
    rw [List.foldl_cons]
    cases e : p j with
    | false => simpa [e] using write_row p c l a z (by simpa [e] using h)
    | true =>
      rw [List.filter_cons_of_pos e] at h ⊢
      obtain ⟨z, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by simp at h; omega⟩
      have := write_row p c l (a ++ [.ofNat 8 j]) z (by simpa using h)
      simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc, List.cons_append,
        List.nil_append, List.map_cons, Nat.zero_add] at this ⊢
      rw [ite_eq_left trivial, List.replicate_succ, List.cons_append, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self,
        List.set_cons_zero, this, Nat.add_sub_add_right, Nat.add_assoc, Nat.add_comm 1]

theorem foldl_same {σ α : Type} {f g : σ → α → σ} : ∀ (l : List α) (s : σ), (∀ s, ∀ x ∈ l, f s x = g s x) → l.foldl f s = l.foldl g s
  | [], _, _ => rfl
  | x :: l, s, h => by
    rw [List.foldl_cons, List.foldl_cons, h s x (List.mem_cons_self ..)]
    exact foldl_same l _ fun s y hy => h s y (List.mem_cons_of_mem _ hy)

theorem hintBitPack_eq (P : Params) {ms : List Nat} (hk : ms.length = P.k) (hω : (ms.flatMap places).length ≤ P.ω) :
    hintBitPack P (ms.map ofMask) = packHints P.ω ms := by
  let all (n : Nat) := (ms.take n).flatMap places
  have grow {n} (h : n < ms.length) : all (n + 1) = all n ++ places ms[n] := by
    simp only [all, List.take_succ_eq_append_getElem h, List.flatMap_append, List.flatMap_singleton]
  have fits (n : Nat) : (all n).length ≤ P.ω := by
    have : (ms.flatMap places).length = (all n).length + ((ms.drop n).flatMap places).length := by
      rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
    omega
  have key : ∀ n ≤ P.k, (List.range n).foldl (init := (List.replicate (P.ω + P.k) (0 : Byte), 0)) (fun (y, index) i =>
      let (y, index) := (List.range 256).foldl (init := (y, index)) fun (y, index) j =>
        if ((ms.map ofMask).getD i 0).at j ≠ 0 then (y.set index (.ofNat 8 j), index + 1) else (y, index)
      (y.set (P.ω + i) (.ofNat 8 index), index)) =
      ((all n).map (.ofNat 8) ++ List.replicate (P.ω - (all n).length) 0 ++
        ((List.range n).map (fun i => .ofNat 8 (all (i + 1)).length) ++ List.replicate (P.k - n) 0), (all n).length) := by
    intro n
    induction n with
    | zero => intro _; simp [all]
    | succ n ih =>
      intro h
      have hn : n < ms.length := by omega
      have f := fits (n + 1)
      rw [grow hn, List.length_append] at f
      have row := write_row ms[n].testBit
        ((List.range n).map (fun i => BitVec.ofNat 8 (all (i + 1)).length) ++ List.replicate (P.k - n) 0) (List.range 256)
        ((all n).map (.ofNat 8)) (P.ω - (all n).length) (by change (places _).length ≤ _; omega)
      rw [List.length_map, ← places] at row
      rw [List.range_succ (n := n), List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      have same : ∀ s : List Byte × Nat, (List.range 256).foldl (init := s) (fun (y, index) j =>
          if ((ms.map ofMask).getD n 0).at j ≠ 0 then (y.set index (.ofNat 8 j), index + 1) else (y, index)) =
          (List.range 256).foldl (fun (s : List Byte × Nat) j => if ms[n].testBit j then (s.1.set s.2 (.ofNat 8 j), s.2 + 1) else s) s :=
        fun s => foldl_same _ s fun s j hj => by
          have : (ms.map ofMask).getD n 0 = ofMask ms[n] := by simp [hn]
          rw [this, ofMask_at _ (List.mem_range.1 hj)]
          cases ms[n].testBit j <;> simp
      dsimp only
      rw [same, row, ← List.map_append, ← List.length_append, ← grow hn]
      dsimp only
      have e : P.ω - (all n).length - (places ms[n]).length = P.ω - (all (n + 1)).length := by
        rw [grow hn, List.length_append]; omega
      have f := fits (n + 1)
      rw [e, List.set_append_right _ _ (by simp; omega), List.set_append_right _ _ (by simp; omega),
        show P.k - n = P.k - (n + 1) + 1 by omega, List.replicate_succ]
      simp only [List.length_append, List.length_map, List.length_replicate, List.length_range]
      rw [show P.ω + n - ((all (n + 1)).length + (P.ω - (all (n + 1)).length)) - n = 0 by omega]
      simp
  rw [hintBitPack, key P.k (Nat.le_refl _), packHints, ← hk]
  simp [all]

/-- The code goes through a mask word by word. -/
theorem places_words (m : Nat) :
    places m = (List.range 4).flatMap fun a => ((List.range 64).filter (digit 64 m a).testBit).map (64 * a + ·) := by
  have part (a : Nat) : (List.range' (64 * a) 64).filter m.testBit = ((List.range 64).filter (digit 64 m a).testBit).map (64 * a + ·) := by
    rw [List.range'_eq_map_range, List.filter_map]
    congr 1
    refine List.filter_congr fun j hj => ?_
    rw [Function.comp, digit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (List.mem_range.1 hj),
      Bool.true_and, Nat.add_comm]
  have : List.range 256 = (List.range 4).flatMap fun a => List.range' (64 * a) 64 := by decide +kernel
  rw [places, this, List.filter_flatMap]
  exact congrArg (List.flatMap · _) (funext part)

/-- In a word it takes the lowest one, at t, and clears it. -/
theorem lowest_one {w t n : Nat} (ht : w.testBit t = true) (low : ∀ j < t, w.testBit j = false) (hn : t < n) :
    (List.range n).filter w.testBit = t :: (List.range n).filter (w &&& (w - 1)).testBit := by
  have e : w = 2 ^ (t + 1) * (w / 2 ^ (t + 1)) + 2 ^ t := by
    have : w % 2 ^ (t + 1) = 2 ^ t := Nat.eq_of_testBit_eq fun j => by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
      rcases Nat.lt_trichotomy j t with h | rfl | h
      · simp [low j h]; omega
      · simp [ht]
      · simp [show ¬ j < t + 1 by omega]; omega
    rw [← this, Nat.div_add_mod]
  have pos := Nat.two_pow_pos t
  have bit (j : Nat) : (w &&& (w - 1)).testBit j = (w.testBit j && decide (j ≠ t)) := by
    have lt : 2 ^ t - 1 < 2 ^ (t + 1) := by rw [Nat.pow_succ]; omega
    have : w - 1 = 2 ^ (t + 1) * (w / 2 ^ (t + 1)) + (2 ^ t - 1) := by omega
    rw [Nat.testBit_and, this, Nat.testBit_two_pow_mul_add _ lt, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
    rcases Nat.lt_trichotomy j t with h | rfl | h
    · simp [low j h]
    · simp
    · simp [show ¬ j < t + 1 by omega, show j - (t + 1) + (t + 1) = j by omega, show j ≠ t by omega]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have split : List.range (t + k + 1) = List.range t ++ t :: List.range' (t + 1) k := by
    rw [Nat.add_assoc, List.range_add, List.range_succ_eq_map, List.map_cons, List.map_map, List.range'_eq_map_range]
    congr 2
    exact List.map_congr_left fun j _ => by simp; omega
  rw [split, List.filter_append, List.filter_append,
    (List.filter_eq_nil_iff (l := List.range t)).2 fun j hj => by simp [low j (List.mem_range.1 hj)],
    (List.filter_eq_nil_iff (l := List.range t)).2 fun j hj => by simp [bit, low j (List.mem_range.1 hj)],
    List.filter_cons_of_pos ht, List.filter_cons_of_neg (by simp [bit]), List.nil_append, List.nil_append]
  congr 1
  refine List.filter_congr fun j hj => ?_
  have := List.mem_range'_1.1 hj
  simp [bit, show j ≠ t by omega]

/-! ## Algorithm 21 -/

/-- The same loops, on masks. -/
def unpackHints (k ω : Nat) (y : List Byte) : Option (List Nat) := do
  let y (i : Nat) : Nat := (y.getD i 0).toNat
  let (h, index) ← (List.range k).foldlM (init := (([] : List Nat), 0)) fun (h, first) i => do
    if y (ω + i) < first ∨ y (ω + i) > ω then none
    let m ← (List.range' first (y (ω + i) - first)).foldlM (init := 0) fun m index =>
      if index > first ∧ y (index - 1) ≥ y index then none else some (m ||| 2 ^ y index)
    pure (h ++ [m], y (ω + i))
  if (List.range' index (ω - index)).any fun i => y i ≠ 0 then none else pure h

theorem foldlM_map {σ τ α : Type} (φ : σ → τ) {f : σ → α → Option σ} {g : τ → α → Option τ}
    (h : ∀ s x, g (φ s) x = (f s x).map φ) : ∀ (l : List α) (s : σ), l.foldlM g (φ s) = (l.foldlM f s).map φ
  | [], _ => rfl
  | x :: l, s => by
    rw [List.foldlM_cons, List.foldlM_cons, h]
    cases f s x with
    | none => rfl
    | some t => exact foldlM_map φ h l t

theorem foldlM_keeps {σ α : Type} (I : Nat → σ → Prop) {f : σ → α → Option σ} (h : ∀ n s x t, I n s → f s x = some t → I (n + 1) t) :
    ∀ (l : List α) (n : Nat) (s t : σ), I n s → l.foldlM f s = some t → I (n + l.length) t
  | [], _, _, _, i, e => by cases e; exact i
  | x :: l, n, s, t, i, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨u, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    rw [List.length_cons, Nat.add_comm l.length, ← Nat.add_assoc]
    exact foldlM_keeps I h l _ u t (h n s x u i e1) e2

theorem ofMask_zero : ofMask 0 = 0 := poly_ext fun j hj => by rw [ofMask_at _ hj, at_zero]; simp

theorem ofMask_set (m : Nat) {i : Nat} (hi : i < 256) : (ofMask m).put i 1 = ofMask (m ||| 2 ^ i) :=
  poly_ext fun j hj => by
    rw [at_put _ hi, ofMask_at _ hj, ofMask_at _ hj, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases e : j = i
    · simp [e]
    · simp [e, Ne.symm e]

theorem hintBitUnpack_eq (P : Params) (y : List Byte) : hintBitUnpack P y = (unpackHints P.k P.ω y).map (·.map ofMask) := by
  unfold hintBitUnpack unpackHints
  dsimp only
  have := foldlM_map (fun s : List Nat × Nat => (s.1.map ofMask, s.2)) (α := Nat)
    (f := fun (h, first) i => do
      if (y.getD (P.ω + i) 0).toNat < first ∨ (y.getD (P.ω + i) 0).toNat > P.ω then none
      let m ← (List.range' first ((y.getD (P.ω + i) 0).toNat - first)).foldlM (init := 0) fun m index =>
        if index > first ∧ (y.getD (index - 1) 0).toNat ≥ (y.getD index 0).toNat then none else some (m ||| 2 ^ (y.getD index 0).toNat)
      pure (h ++ [m], (y.getD (P.ω + i) 0).toNat))
    (g := fun (h, first) i => do
      if (y.getD (P.ω + i) 0).toNat < first ∨ (y.getD (P.ω + i) 0).toNat > P.ω then none
      let hi ← (List.range' first ((y.getD (P.ω + i) 0).toNat - first)).foldlM (init := (0 : Poly)) fun hi index =>
        if index > first ∧ (y.getD (index - 1) 0).toNat ≥ (y.getD index 0).toNat then none else some (hi.put (y.getD index 0).toNat 1)
      pure (h ++ [hi], (y.getD (P.ω + i) 0).toNat))
    (fun s i => by
      dsimp only
      split
      · rfl
      · rw [← ofMask_zero, foldlM_map ofMask (f := fun m index =>
          if index > s.2 ∧ (y.getD (index - 1) 0).toNat ≥ (y.getD index 0).toNat then none else some (m ||| 2 ^ (y.getD index 0).toNat))
          (fun m index => by
            split
            · rfl
            · rw [ofMask_set _ (y.getD index 0).isLt]; rfl)]
        generalize List.foldlM (m := Option) _ 0 _ = r
        cases r <;> simp) (List.range P.k) ([], 0)
  rw [List.map_nil] at this
  rw [this]
  generalize List.foldlM (m := Option) _ (([] : List Nat), 0) (List.range P.k) = r
  cases r with
  | none => rfl
  | some r => simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]; split <;> rfl

/-- k masks of 256 bits. -/
theorem unpackHints_shape {k ω : Nat} {y : List Byte} {ms : List Nat} (h : unpackHints k ω y = some ms) :
    ms.length = k ∧ ∀ m ∈ ms, m < 2 ^ 256 := by
  obtain ⟨r, e, h⟩ := Option.bind_eq_some_iff.1 h
  have : r.1 = ms := by
    dsimp only at h; split at h
    · cases h
    · exact Option.some.inj h
  subst this
  have := foldlM_keeps (fun n (s : List Nat × Nat) => s.1.length = n ∧ ∀ m ∈ s.1, m < 2 ^ 256) (fun n s i t I e => by
    dsimp only at e
    split at e
    · cases e
    · obtain ⟨m, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      cases e2
      have := foldlM_keeps (fun _ (m : Nat) => m < 2 ^ 256) (fun _ m index t I e => by
        split at e
        · cases e
        · cases e
          exact Nat.or_lt_two_pow I (Nat.pow_lt_pow_right (by decide) (y.getD index 0).isLt)) _ 0 0 m (Nat.two_pow_pos _) e1
      refine ⟨by simp [I.1], fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact I.2 x hx
      · cases List.mem_singleton.1 hx; exact this) _ 0 _ r ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩ e
  simpa using this

example : packHints 4 [5, 0, 2 ^ 255] = [0, 2, 255, 0, 2, 2, 3] := by decide +kernel
example : unpackHints 3 4 [0, 2, 255, 0, 2, 2, 3] = some [5, 0, 2 ^ 255] := by decide +kernel
example : unpackHints 3 4 [2, 0, 255, 0, 2, 2, 3] = none := by decide +kernel

end PQ.Math.Dsa
