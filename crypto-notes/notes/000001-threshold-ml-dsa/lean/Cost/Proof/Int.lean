import Cost.Proof.Bytes
import Cost.Proof.Logic
/-! # Arithmetic on integers

An integer is held as its sign and its size. Each operation has one code, which reads each operand once. -/
noncomputable section
set_option synthInstance.maxSize 4000
namespace Cost
open Classical Common Val
open Data (code)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' : Code} {a b d k m m' n : ℕ} {x y : ℤ}

theorem Ev.tight [Data α] {e : α} (h : Ev E v e (sized a) c m) (hb : (code e).size ≤ b) : Ev E v e (sized b) c m :=
  h.as fun _ u => ⟨u.1, u.1 ▸ hb⟩
theorem Ev.bound [Data α] {e : α} (h : Ev E v e (sized a) c m) : (code e).size ≤ a :=
  let ⟨_, _, _, u, _⟩ := h.out; u.1 ▸ u.2
/-- A code for pairs of parts runs on the results of two codes. -/
theorem Ev.via {s : α} {t : β} {e : γ} {r r' r''} {g : Code} (h : Ev E v s r c m) (h' : Ev E v t r' c' m')
    (hg : ∀ u u', r s u → r' t u' → Ev E (pair u u') e r'' g k) : Ev E v e r'' (.comp g (.pair c c')) (m + m' + 1 + k + 1) :=
  (h.two h').comp fun _ ⟨u, u', e, p, p'⟩ => e ▸ hg u u' p p'
theorem size_int (z : ℤ) : z.natAbs.size + 3 ≤ (code z).size ∧ (code z).size ≤ z.natAbs.size + 4 ∧
    (0 ≤ z → (code z).size = z.natAbs.size + 3) := by
  simp only [code, Val.size]; split_ifs <;> simp <;> omega
instance : Inj ℤ := ⟨fun x y h => by
  simp only [code, pair.injEq, num.injEq] at h
  obtain ⟨h, h'⟩ := h; split_ifs at h <;> omega⟩

/-! ## Integers from natural numbers -/
/-- An integer from its sign and its size. -/
def signed (p : Prop) (n : ℕ) : ℤ := if p then -n else n
theorem signed_spec (p : Prop) (n : ℕ) : (signed p n).natAbs = n ∧ (signed p n < 0 ↔ p ∧ 0 < n) := by
  unfold signed; split_ifs with hp <;> simp [hp]
instance {p : Prop} [h : Ev E v p (sized a) c m] [h' : Ev E v n (sized b) c' m'] : Ev E v (signed p n) (sized (b + 3))
    (.comp (.pair (.ite .fst (.ite .snd (.num 1) (.num 0)) (.num 0)) .snd) (.pair c c')) (m + m' + 1 + 8 + 1) :=
  h.via (k := 8) h' fun u u' g g' => by
    obtain ⟨rfl, l⟩ := sized_num.1 g'
    have P : Ev E (pair u (num n)) p (sized a) .fst 1 := ⟨_, _, rfl, g, le_rfl⟩
    have N : Ev E (pair u (num n)) n (sized b) .snd 1 := ⟨_, _, rfl, g', le_rfl⟩
    have T : Ev E (pair u (num n)) (0 < n) (sized 2) (.ite .snd (.num 1) (.num 0)) (1 + max 2 1 + 1) :=
      N.branch (fun _ t => by rw [(sized_num.1 t).1]; simp) ev_true ev_false
    have A := (inferInstance : Ev E (pair u (num n)) (p ∧ 0 < n) _ _ _)
    refine ((A.two N).as fun _ ⟨_, _, e, t, t'⟩ => ?_).le (by decide)
    have := size_int (signed p n); have s := signed_spec p n
    have e' : code (signed p n) = pair (code (p ∧ 0 < n)) (num n) := by simp [code, s]
    rw [e, t.1, t'.1]; exact ⟨e'.symm, by change (pair (code (p ∧ 0 < n)) (num n)).size ≤ _; rw [← e']; rw [s.1] at this; omega⟩
instance [h : Ev E v n (sized b) c m] : Ev E v (n : ℤ) (sized (b + 2)) (.pair (.num 0) c) (1 + m + 1) :=
  ((ev_num 0 1).two h).as fun _ ⟨_, _, e, u, u'⟩ => by
    obtain ⟨rfl, -⟩ := u; obtain ⟨rfl, g⟩ := (sized_num (x := n)).1 u'; subst e
    exact ⟨by simp [code], by simp [code, Val.size]; omega⟩
theorem ev_int (k : ℕ) : Ev E v (k : ℤ) (sized (wd k + 2)) (.pair (.num 0) (.num k)) (1 + wd k + 1) :=
  (inferInstance : Ev E v ((lit k : ℕ) : ℤ) _ _ _)
instance (priority := 600) [k.AtLeastTwo] :
    Ev E v (no_index (OfNat.ofNat k : ℤ)) (sized (wd k + 2)) (.pair (.num 0) (.num k)) (1 + wd k + 1) := ev_int k
instance : Ev E v (0 : ℤ) (sized 3) (.pair (.num 0) (.num 0)) 3 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
instance : Ev E v (1 : ℤ) (sized 4) (.pair (.num 0) (.num 1)) 4 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
/-- The parts above and below zero. -/
abbrev plus (z : ℤ) : ℕ := if z < 0 then 0 else z.natAbs
abbrev minus (z : ℤ) : ℕ := if z < 0 then z.natAbs else 0
def diff (s t : ℕ) : ℤ := s - t
theorem diff_made : Made 40 fun g => ∀ a b E (s t : ℕ) u w, sized a s u → sized b t w →
    Ev E (pair u w) (diff s t) (sized (max a b + 3)) g (5 * (a + b) + 40) :=
  ⟨_, fun a b E s t u w p p' => by
    have : Ev E (pair u w) s _ .fst 1 := ⟨_, _, rfl, p, le_rfl⟩; have : Ev E (pair u w) t _ .snd 1 := ⟨_, _, rfl, p', le_rfl⟩
    have h := (inferInstance : Ev E (pair u w) (signed (s < t) (s - t + (t - s))) _ _ _)
    rw [show signed (s < t) (s - t + (t - s)) = diff s t by unfold signed diff; split_ifs <;> omega] at h
    refine (h.tight ?_).le (by omega)
    have := size_int (diff s t); have l := (sized_num.1 p).2; have l' := (sized_num.1 p').2
    have : (diff s t).natAbs.size ≤ max s.size t.size := by
      rcases le_total s t with e | e
      · exact le_max_of_le_right (Nat.size_le_size (by unfold diff; omega))
      · exact le_max_of_le_left (Nat.size_le_size (by unfold diff; omega))
    omega, Sized.out.trans (by decide +kernel)⟩
instance {s t : ℕ} [h : Ev E v s (sized a) c m] [h' : Ev E v t (sized b) c' m'] : Ev E v (diff s t) (sized (max a b + 3))
    (.comp diff_made.code (.pair c c')) (m + m' + 1 + (5 * (a + b) + 40) + 1) := h.via h' (diff_made.spec a b E s t)

/-! ## The operations -/
theorem size_add {s t u : ℕ} (h : u ≤ s + t) : u.size ≤ max s.size t.size + 1 := Nat.size_le.2 (by
  have := (Nat.lt_size_self s).trans_le (Nat.pow_le_pow_right two_pos (le_max_left s.size t.size))
  have := (Nat.lt_size_self t).trans_le (Nat.pow_le_pow_right two_pos (le_max_right s.size t.size))
  rw [pow_succ]; omega)
theorem size_mul (s t : ℕ) : (s * t).size ≤ s.size + t.size :=
  Nat.size_le.2 (by rw [pow_add]; exact Nat.mul_lt_mul'' (Nat.lt_size_self s) (Nat.lt_size_self t))
/-- One code for an operation on two integers, with the bits d of the result and the steps k. -/
abbrev Binary {γ : Type} [Data γ] (f : ℤ → ℤ → γ) (d k : ℕ → ℕ → ℕ) (g : Code) : Prop :=
  ∀ a b E (x y : ℤ) u w, sized a x u → sized b y w → Ev E (pair u w) (f x y) (sized (d a b)) g (k a b)
theorem add_made : Made 120 (Binary (· + ·) (fun a b => max a b + 2) fun a b => 12 * (a + b) + 120) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have h := (inferInstance : Ev E (pair u w) (diff (plus x + plus y) (minus x + minus y)) _ _ _)
    rw [show diff (plus x + plus y) (minus x + minus y) = x + y by unfold diff plus minus; split_ifs <;> omega] at h
    have := size_int x; have := size_int y; have := size_int (x + y); have := p.1 ▸ p.2; have := p'.1 ▸ p'.2
    have := size_add (Int.natAbs_add_le x y)
    exact (h.tight (by beta_reduce; omega)).le (by beta_reduce; omega), Sized.out.trans (by decide +kernel)⟩
theorem sub_made : Made 120 (Binary (· - ·) (fun a b => max a b + 2) fun a b => 12 * (a + b) + 120) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have h := (inferInstance : Ev E (pair u w) (diff (plus x + minus y) (minus x + plus y)) _ _ _)
    rw [show diff (plus x + minus y) (minus x + plus y) = x - y by unfold diff plus minus; split_ifs <;> omega] at h
    have := size_int x; have := size_int y; have := size_int (x - y); have := p.1 ▸ p.2; have := p'.1 ▸ p'.2
    have := size_add (Int.natAbs_sub_le x y)
    exact (h.tight (by beta_reduce; omega)).le (by beta_reduce; omega), Sized.out.trans (by decide +kernel)⟩
theorem lt_made : Made 80 (Binary (· < ·) (fun _ _ => 2) fun a b => 4 * (a + b) + 80) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have h := (inferInstance : Ev E (pair u w) (plus x + minus y < minus x + plus y) _ _ _)
    have := size_int x; have := size_int y; have := p.1 ▸ p.2; have := p'.1 ▸ p'.2
    exact (h.test (by unfold plus minus; split_ifs <;> omega)).le (by beta_reduce; omega),
    Sized.out.trans (by decide +kernel)⟩
/-- The signs differ. -/
abbrev Odds (x y : ℤ) : Prop := x < 0 ∧ ¬ y < 0 ∨ ¬ x < 0 ∧ y < 0
theorem mul_made : Made 70 (Binary (· * ·) (fun a b => a + b) fun a b => a * b + 60) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have h := (inferInstance : Ev E (pair u w) (signed (Odds x y) (x.natAbs * y.natAbs)) _ _ _)
    rw [show signed (Odds x y) (x.natAbs * y.natAbs) = x * y by
      unfold signed; push_cast
      by_cases e : x < 0 <;> by_cases e' : y < 0 <;> simp [e, e', abs_of_neg, abs_of_nonneg, not_lt.1]] at h
    have := size_int x; have := size_int y; have := size_int (x * y); have := p.1 ▸ p.2; have := p'.1 ▸ p'.2
    have := size_mul x.natAbs y.natAbs; rw [← Int.natAbs_mul] at this
    exact (h.tight (by beta_reduce; omega)).le (by beta_reduce; omega), Sized.out.trans (by decide +kernel)⟩
theorem ediv_nat (x : ℤ) (k : ℕ) :
    signed (x < 0) (if x < 0 then (x.natAbs + k - 1) / k else x.natAbs / k) = x / (k : ℤ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [signed]
  unfold signed; split_ifs with e
  · obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero e
    rw [Int.negSucc_ediv _ (by omega), Int.natAbs_negSucc, show n.succ + k - 1 = n + k by omega, Nat.add_div_right _ hk]
    rfl
  · push_cast; rw [abs_of_nonneg (not_lt.1 e)]
theorem div_made : Made 100 (Binary (· / ·) (fun a _ => a + 1) fun a b => (a + b + 1) * b + 2 * (a + b) + 90) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have h := (inferInstance : Ev E (pair u w) (signed (Odds x y)
      (if x < 0 then (x.natAbs + y.natAbs - 1) / y.natAbs else x.natAbs / y.natAbs)) _ _ _)
    rw [show signed (Odds x y) (if x < 0 then (x.natAbs + y.natAbs - 1) / y.natAbs else x.natAbs / y.natAbs) = x / y by
      have := ediv_nat x y.natAbs
      by_cases e' : y < 0
      · rw [show y = -(y.natAbs : ℤ) by omega, Int.ediv_neg, ← this]; unfold signed
        by_cases e : x < 0 <;> simp [e, show 0 < y.natAbs by omega, show y ≠ 0 by omega]
      · rw [show x / y = x / (y.natAbs : ℤ) by congr 1; omega, ← this]; simp only [Odds, e', not_false_iff, and_true, and_false, or_false]] at h
    have := size_int x; have := size_int (x / y); have := p.1 ▸ p.2
    have := Nat.size_le_size (Int.natAbs_ediv_le_natAbs x y)
    have := Nat.mul_le_mul_right b (show max a b + 1 ≤ a + b + 1 by omega)
    have := Nat.mul_le_mul_right b (show a ≤ a + b + 1 by omega)
    exact (h.tight (by beta_reduce; omega)).le (by beta_reduce; omega), Sized.out.trans (by decide +kernel)⟩
theorem emod_nat (x : ℤ) {k : ℕ} (hk : k ≠ 0) :
    ((if x < 0 then (k - x.natAbs % k) % k else x.natAbs % k : ℕ) : ℤ) = x % (k : ℤ) := by
  split_ifs with e
  · have := (Nat.mod_lt x.natAbs (Nat.pos_of_ne_zero hk)).le
    push_cast [this]; rw [abs_of_neg e, Int.sub_emod, Int.emod_emod_of_dvd _ dvd_rfl, ← Int.sub_emod]; simp
  · push_cast; rw [abs_of_nonneg (not_lt.1 e)]
theorem mod_made : Made 100 (Binary (· % ·) (fun a b => max a b) fun a b => (a + b) * b + 2 * (a + b) + 90) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    have h := (inferInstance : Ev E (pair u w) (if 0 < y.natAbs then
      ((if x < 0 then (y.natAbs - x.natAbs % y.natAbs) % y.natAbs else x.natAbs % y.natAbs : ℕ) : ℤ) else x) _ _ _)
    have e : (if 0 < y.natAbs then ((if x < 0 then (y.natAbs - x.natAbs % y.natAbs) % y.natAbs else
        x.natAbs % y.natAbs : ℕ) : ℤ) else x) = x % y := by
      split_ifs with e
      all_goals first | (rw [show y = 0 by omega]; simp) | skip
      all_goals have := emod_nat x e.ne'; simp only [*, if_true, if_false] at this; rw [this, ← Int.abs_eq_natAbs, Int.emod_abs]
    rw [e] at h
    have := size_int x; have := size_int y; have s := size_int (x % y); have := p.1 ▸ p.2; have := p'.1 ▸ p'.2
    refine (h.tight ?_).le (by simp only [Nat.add_mul]; omega)
    beta_reduce
    by_cases e : y = 0
    · rw [e, Int.emod_zero]; omega
    · have := Nat.size_le_size (show (x % y).natAbs ≤ y.natAbs by
        have := Int.emod_nonneg x e; have := Int.emod_lt_abs x e; rw [Int.abs_eq_natAbs] at this; omega)
      have := s.2.2 (Int.emod_nonneg x e); omega, Sized.out.trans (by decide +kernel)⟩
section
variable [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m']
instance : Ev E v (x + y) (sized (max a b + 2)) (.comp add_made.code (.pair c c')) (m + m' + 1 + (12 * (a + b) + 120) + 1) :=
  h.via h' (add_made.spec a b E x y)
instance : Ev E v (x - y) (sized (max a b + 2)) (.comp sub_made.code (.pair c c')) (m + m' + 1 + (12 * (a + b) + 120) + 1) :=
  h.via h' (sub_made.spec a b E x y)
instance (priority := 900) : Ev E v (x < y) (sized 2) (.comp lt_made.code (.pair c c')) (m + m' + 1 + (4 * (a + b) + 80) + 1) :=
  h.via h' (lt_made.spec a b E x y)
instance : Ev E v (x * y) (sized (a + b)) (.comp mul_made.code (.pair c c')) (m + m' + 1 + (a * b + 60) + 1) :=
  h.via h' (mul_made.spec a b E x y)
instance : Ev E v (x / y) (sized (a + 1)) (.comp div_made.code (.pair c c'))
    (m + m' + 1 + ((a + b + 1) * b + 2 * (a + b) + 90) + 1) := h.via h' (div_made.spec a b E x y)
instance : Ev E v (x % y) (sized (max a b)) (.comp mod_made.code (.pair c c'))
    (m + m' + 1 + ((a + b) * b + 2 * (a + b) + 90) + 1) := h.via h' (mod_made.spec a b E x y)
end
/-- The rest after division by a constant is shorter than the constant. -/
instance [k.AtLeastTwo] [h : Ev E v x (sized a) c m] : Ev E v (x % no_index (OfNat.ofNat k : ℤ)) (sized (wd k + 2))
    (.comp mod_made.code (.pair c (.pair (.num 0) (.num k))))
    (m + (1 + wd k + 1) + 1 + ((a + (wd k + 2)) * (wd k + 2) + 2 * (a + (wd k + 2)) + 90) + 1) :=
  (h.via (ev_int k) (mod_made.spec a _ E x (k : ℤ))).tight (by
    have e : (k : ℤ) ≠ 0 := by have := Nat.AtLeastTwo.prop (n := k); omega
    have := (size_int (x % k)).2.2 (Int.emod_nonneg x e); have := Int.emod_nonneg x e
    have := Int.emod_lt_of_pos x (show (0 : ℤ) < k by omega)
    have := Nat.size_le_size (show (x % k).natAbs ≤ k by omega)
    change (code (x % (k : ℤ))).size ≤ _; rw [wd_eq]; omega)
instance [h : Ev E v (¬ y < x) (sized b) c m] : Ev E v (x ≤ y) (sized 2) c m := h.test not_lt
theorem neg_made : Made 30 fun g => ∀ a E (x : ℤ) u, sized a x u → Ev E u (-x) (sized (a + 1)) g 25 :=
  ⟨_, fun a E x u p => by
    have : Has _ x u := ⟨p⟩
    have h := (inferInstance : Ev E u (signed (¬ x < 0) x.natAbs) _ _ _)
    rw [show signed (¬ x < 0) x.natAbs = -x by unfold signed; split_ifs <;> omega] at h
    have := size_int x; have := size_int (-x); have := p.1 ▸ p.2; rw [Int.natAbs_neg] at *
    exact (h.tight (by omega)).le (by omega), Sized.out.trans (by decide +kernel)⟩
instance [h : Ev E v x (sized a) c m] : Ev E v (-x) (sized (a + 1)) (.comp neg_made.code c) (m + 25 + 1) :=
  h.comp (neg_made.spec a E x)
instance [h : Ev E v x (sized a) c m] : Ev E v x.toNat (sized a) (.comp (.ite .fst (.num 0) .snd) c) (m + 3 + 1) :=
  h.comp fun u p => by
    have := size_int x; have := p.1 ▸ p.2
    have T : Ev E u (x < 0) (sized 2) .fst 1 := ⟨_, _, rfl, ⟨by rw [p.1]; simp [code, fst], by rw [p.1]; simp only [code, fst]; split_ifs <;> decide⟩, le_rfl⟩
    exact T.branch (fun _ => test_zero) (fun e => (ev_num 0 1).as fun _ t => sized_num.2 ⟨by rw [t.1]; congr 1; omega, by
        rw [show x.toNat = 0 by omega]; simp; omega⟩)
      fun e => (⟨_, _, rfl, sized_num.2 ⟨by rw [p.1]; show num _ = num _; congr 1; omega, by
        rw [show x.toNat = x.natAbs by omega]; omega⟩, le_rfl⟩ : Ev E u x.toNat (sized a) .snd 1)
instance [h : Ev E v (x.natAbs : ℤ) (sized a) c m] : Ev E v |x| (sized a) c m := Int.abs_eq_natAbs x ▸ h
end Cost
