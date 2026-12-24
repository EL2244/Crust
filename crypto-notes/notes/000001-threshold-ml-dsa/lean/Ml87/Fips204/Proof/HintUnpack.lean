import Ml87.Fips204.Proof.Bits
-- A copy of `Fips204.Proof.HintUnpack` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # HintBitUnpack as three tests and a set of places -/
namespace Fips204
variable {p : Params}
/-! ## Hints -/
/-- The end of row i's places in y, and its start. -/
def lastOf (p : Params) (y : Bytes) (i : ℕ) : ℕ := (y.getD (p.omega + i) 0).val
def firstOf (p : Params) (y : Bytes) (i : ℕ) : ℕ := if i = 0 then 0 else lastOf p y (i - 1)
/-- The three tests of Algorithm 21. -/
def Hinted (p : Params) (y : Bytes) : Prop := (∀ i < p.k, firstOf p y i ≤ lastOf p y i ∧ lastOf p y i ≤ p.omega) ∧
  (∀ i < p.k, ∀ j, firstOf p y i < j → j < lastOf p y i → (y.getD (j - 1) 0).val < (y.getD j 0).val) ∧
  ∀ j, firstOf p y p.k ≤ j → j < p.omega → (y.getD j 0).val = 0

theorem forIn_option {ι σ : Type} (g : σ → ι → Option σ) (f : ι → σ → Option (ForInStep σ)) (h : ∀ a s, f a s = (g s a).map .yield)
    (l : List ι) (s : σ) : forIn l s f = l.foldlM g s := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => rw [List.forIn_cons, List.foldlM_cons, h]; cases g s a <;> simp [ih]
abbrev HS (p : Params) := Vector R2 p.k × ℕ
def innerStep (y : Bytes) (i : Fin p.k) (first : ℕ) (s : HS p) (_ : ℕ) : Option (HS p) :=
  if s.2 > first ∧ y.getD (s.2 - 1) 0 ≥ y.getD s.2 0 then none else some (s.1.set i (s.1[i].set (y.getD s.2 0) true), s.2 + 1)
def outerStep (y : Bytes) (s : HS p) (i : Fin p.k) : Option (HS p) :=
  if lastOf p y i < s.2 ∨ lastOf p y i > p.omega then none else (List.range (lastOf p y i - s.2)).foldlM (innerStep y i s.2) s
theorem zeros_loop (y : Bytes) (l : List ℕ) : l.foldlM (fun (_ : PUnit.{1}) i => if y.getD i 0 ≠ 0 then none else some PUnit.unit) PUnit.unit =
    if ∀ i ∈ l, y.getD i 0 = 0 then some PUnit.unit else none := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.foldlM_cons]; by_cases h : y.getD a 0 = 0
                   · rw [if_neg (not_not.2 h)]; refine ih.trans (if_congr ?_ rfl rfl); simp only [List.forall_mem_cons, h, true_and]
                   · rw [if_pos h, if_neg fun z => h (z a List.mem_cons_self)]; rfl
theorem hintBitUnpack_fold (y : Bytes) : hintBitUnpack p y =
    ((List.finRange p.k).foldlM (outerStep y) (.replicate _ (.replicate _ false), 0)).bind fun s =>
      if ∀ i ∈ List.range' s.2 (p.omega - s.2), y.getD i 0 = 0 then some s.1 else none := by
  (rewrite [hintBitUnpack_fun]; beta_reduce)
  dsimp only
  rw [forIn_option (outerStep y) _ ?_]
  · refine congrArg _ (funext fun s => ?_)
    rw [forIn_option (fun (_ : PUnit.{1}) i => if y.getD i 0 ≠ 0 then none else some PUnit.unit) _ fun a s => by split <;> rfl, zeros_loop]
    split <;> rfl
  · intro i s
    rw [outerStep, forIn_option (innerStep y i s.2) _ fun a s => by rw [innerStep]; split <;> rfl]
    unfold lastOf
    split
    · rfl
    · cases (List.range _).foldlM (innerStep y i s.2) (s.1, s.2) <;> rfl
theorem mark_get {n m : ℕ} (h : Vector (Vector Bool m) n) (i r : Fin n) (x c : Fin m) :
    (h.set i (h[i].set x true))[r][c] = true ↔ h[r][c] = true ∨ r = i ∧ x = c := by
  by_cases e : r = i
  · subst e
    by_cases f : x = c
    · subst f; simp
    · have : x.val ≠ c.val := fun z => f (Fin.ext z)
      simp [this, f]
  · have : i.val ≠ r.val := fun x => e (Fin.ext x.symm)
    simp [this, e]
theorem inner_loop (y : Bytes) (i : Fin p.k) (first : ℕ) (l : List ℕ) (s : HS p) :
    let good := ∀ j, s.2 ≤ j → j < s.2 + l.length → first < j → (y.getD (j - 1) 0).val < (y.getD j 0).val
    (good → ∃ h, l.foldlM (innerStep y i first) s = some (h, s.2 + l.length) ∧ ∀ (r : Fin p.k) (c : Fin 256),
      (h[r][c] = true ↔ s.1[r][c] = true ∨ r = i ∧ ∃ j, s.2 ≤ j ∧ j < s.2 + l.length ∧ y.getD j 0 = c)) ∧
    (¬ good → l.foldlM (innerStep y i first) s = none) := by
  induction l generalizing s with
  | nil => exact ⟨fun _ => ⟨s.1, rfl, fun r c => ⟨.inl, fun h => h.elim id fun ⟨_, j, a, b, _⟩ => by simp at b; omega⟩⟩,
      fun h => absurd (fun j a b => by simp at b; omega) h⟩
  | cons a l ih =>
    intro good
    rw [List.foldlM_cons, innerStep]
    by_cases bad : s.2 > first ∧ y.getD (s.2 - 1) 0 ≥ y.getD s.2 0
    · rw [if_pos bad]
      exact ⟨fun g => absurd (g s.2 le_rfl (by simp) bad.1) (not_lt.2 bad.2), fun _ => rfl⟩
    · rw [if_neg bad]
      obtain ⟨u, v⟩ := ih (s.1.set i (s.1[i].set (y.getD s.2 0) true), s.2 + 1)
      simp only [List.length_cons] at good ⊢
      refine ⟨fun g => ?_, fun g => v fun g' => g fun j a b c => ?_⟩
      · obtain ⟨h, e, t⟩ := u fun j a b c => g j (by simp at a; omega) (by simp at b ⊢; omega) c
        refine ⟨h, e.trans (by simp; omega), fun r c => (t r c).trans ?_⟩
        rw [mark_get]
        dsimp only
        constructor
        · rintro ((a | ⟨a, b⟩) | ⟨a, j, b, c, d⟩)
          exacts [.inl a, .inr ⟨a, s.2, le_rfl, by omega, b⟩, .inr ⟨a, j, by omega, by omega, d⟩]
        · rintro (a | ⟨a, j, b, c, d⟩)
          · exact .inl (.inl a)
          · rcases b.eq_or_lt with rfl | b
            exacts [.inl (.inr ⟨a, d⟩), .inr ⟨a, j, b, by omega, d⟩]
      · rcases a.eq_or_lt with rfl | a
        · exact not_le.1 fun x => bad ⟨c, x⟩
        · exact g' j a (by simp at b ⊢; omega) c
/-- The first two tests on the rows below m. -/
def Rows (p : Params) (y : Bytes) (m : ℕ) : Prop := ∀ i < m, (firstOf p y i ≤ lastOf p y i ∧ lastOf p y i ≤ p.omega) ∧
  ∀ j, firstOf p y i < j → j < lastOf p y i → (y.getD (j - 1) 0).val < (y.getD j 0).val
theorem outer_loop (y : Bytes) (m : ℕ) (hm : m ≤ p.k) :
    let r := ((List.finRange p.k).take m).foldlM (outerStep y) (.replicate _ (.replicate _ false), 0)
    (Rows p y m → ∃ h, r = some (h, firstOf p y m) ∧ ∀ (i : Fin p.k) (c : Fin 256),
      (h[i][c] = true ↔ i < m ∧ ∃ j, firstOf p y i ≤ j ∧ j < lastOf p y i ∧ y.getD j 0 = c)) ∧ (¬ Rows p y m → r = none) := by
  induction m with
  | zero => exact ⟨fun _ => ⟨_, rfl, by simp⟩, fun h => absurd (fun _ h => by omega) h⟩
  | succ m ih =>
    obtain ⟨u, v⟩ := ih (by omega)
    intro r
    have er : r = (((List.finRange p.k).take m).foldlM (outerStep y) (.replicate _ (.replicate _ false), 0)).bind
        fun s => outerStep y s ⟨m, hm⟩ := by
      simp only [r]
      rw [List.take_succ_eq_append_getElem (by simpa using hm), List.foldlM_append]
      simp
    by_cases g : Rows p y m
    · obtain ⟨h, e, t⟩ := u g
      rw [e, Option.bind_some, outerStep] at er
      obtain ⟨a, b⟩ := inner_loop y ⟨m, hm⟩ (firstOf p y m) (List.range (lastOf p y m - firstOf p y m)) (h, firstOf p y m)
      simp only [List.length_range] at a b er
      refine ⟨fun G => ?_, fun G => ?_⟩
      · obtain ⟨⟨g1, g2⟩, g3⟩ := G m (by omega)
        obtain ⟨h', e', t'⟩ := a fun j x z w => g3 j w (by omega)
        refine ⟨h', by rw [er, if_neg (by omega), e', Nat.add_sub_cancel' g1]; rfl, fun i c => (t' i c).trans ?_⟩
        rw [t, Nat.add_sub_cancel' g1]
        constructor
        · rintro (⟨x, z⟩ | ⟨rfl, z⟩)
          exacts [⟨by omega, z⟩, ⟨by simp, z⟩]
        · rintro ⟨x, z⟩
          rcases (Nat.lt_succ_iff.1 x).eq_or_lt with x | x
          · obtain rfl : i = ⟨m, hm⟩ := Fin.ext x
            exact .inr ⟨rfl, z⟩
          · exact .inl ⟨x, z⟩
      · rw [er]; split
        · rfl
        · refine b fun w => G fun i hi => ?_
          rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | x
          · exact ⟨by omega, fun j x z => w j x.le (by omega) x⟩
          · exact g i x
    · rw [v g] at er
      exact ⟨fun G => absurd (fun i hi => G i (by omega)) g, fun _ => er⟩
theorem hintBitUnpack_cases (y : Bytes) : (Hinted p y → ∃ h, hintBitUnpack p y = some h ∧ ∀ (i : Fin p.k) (c : Fin 256),
    (h[i][c] = true ↔ ∃ j, firstOf p y i ≤ j ∧ j < lastOf p y i ∧ y.getD j 0 = c)) ∧ (¬ Hinted p y → hintBitUnpack p y = none) := by
  obtain ⟨u, v⟩ := outer_loop (p := p) y p.k le_rfl
  rw [List.take_of_length_le (by simp)] at u v
  rw [hintBitUnpack_fold]
  refine ⟨fun ⟨a, b, c⟩ => ?_, fun H => ?_⟩
  · obtain ⟨h, e, t⟩ := u fun i hi => ⟨a i hi, b i hi⟩
    refine ⟨h, ?_, fun i c => by simpa using t i c⟩
    rw [e, Option.bind_some, if_pos]
    intro j hj
    rw [List.mem_range'_1] at hj
    exact Fin.ext (c j hj.1 (by omega))
  · by_cases g : Rows p y p.k
    · obtain ⟨h, e, -⟩ := u g
      rw [e, Option.bind_some, if_neg]
      refine fun z => H ⟨fun i hi => (g i hi).1, fun i hi => (g i hi).2, fun j a b => ?_⟩
      rw [z j (List.mem_range'_1.2 ⟨a, by omega⟩)]; rfl
    · rw [v g]; rfl
end Fips204
