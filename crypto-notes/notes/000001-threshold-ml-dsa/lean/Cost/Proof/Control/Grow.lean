import Cost.Statement.Terms
/-! # Control: numbers grow by at most one bit a step

A run with no draw, call or box ends, and no number of its result has more bits than the input's longest number plus
the steps. So repeated squaring, and the huge numbers that would do many operations at once, are paid by the bit. -/
noncomputable section
namespace Cost
open Classical Common Val

theorem Val.wide_fst (v : Val) : v.fst.wide ≤ v.wide := by cases v <;> simp [fst, wide]
theorem Val.wide_snd (v : Val) : v.snd.wide ≤ v.wide := by cases v <;> simp [snd, wide]
theorem Val.wide_nat (v : Val) : v.nat.size ≤ v.wide := by cases v <;> simp [nat, wide]
theorem Val.wide_get (t : Val) (p : List Bool) : (t.get p).wide ≤ t.wide := by
  induction p generalizing t with
  | nil => exact le_rfl
  | cons b p ih => exact (ih _).trans (by cases b; exacts [t.wide_fst, t.wide_snd])
theorem Val.wide_put (t : Val) (p : List Bool) (x : Val) : (t.put p x).wide ≤ max t.wide x.wide := by
  induction p generalizing t with
  | nil => exact le_max_right _ _
  | cons b p ih =>
    have := t.wide_fst; have := t.wide_snd; have := ih t.fst; have := ih t.snd
    cases b <;> simp only [put, wide, if_true, if_false, Bool.false_eq_true] <;> omega
theorem size_add_le (x y : ℕ) : (x + y).size ≤ max x.size y.size + 1 := Nat.size_le.2 (by
  have := Nat.size_le.1 (le_max_left x.size y.size); have := Nat.size_le.1 (le_max_right x.size y.size)
  rw [pow_succ]; omega)
theorem size_mul_le (x y : ℕ) : (x * y).size ≤ x.size + y.size :=
  Nat.size_le.2 (pow_add 2 _ _ ▸ Nat.mul_lt_mul'' x.lt_size_self y.lt_size_self)
theorem size_shl_le (x y : ℕ) : (x * 2 ^ y).size ≤ x.size + y :=
  Nat.size_le.2 (pow_add 2 _ _ ▸ Nat.mul_lt_mul_of_pos_right x.lt_size_self (by positivity))
theorem Op.wide_run (o : Op) (v : Val) : (o.run v.fst v.snd).1.wide ≤ v.wide + (o.run v.fst v.snd).2 := by
  have hx := v.fst.wide_nat.trans v.wide_fst; have hy := v.snd.wide_nat.trans v.wide_snd
  cases o <;> simp only [run, wide]
  case add => have := size_add_le v.fst.nat v.snd.nat; omega
  case sub => have := Nat.size_le_size (Nat.sub_le v.fst.nat v.snd.nat); omega
  case mul => have := size_mul_le v.fst.nat v.snd.nat; nlinarith
  case div => have := Nat.size_le_size (Nat.div_le_self v.fst.nat v.snd.nat); omega
  case mod => have := Nat.size_le_size (Nat.mod_le v.fst.nat v.snd.nat); omega
  case shl => have := size_shl_le v.fst.nat v.snd.nat; omega
  case shr => have := Nat.size_le_size (Nat.div_le_self v.fst.nat (2 ^ v.snd.nat)); omega
  case low => have := Nat.size_le_size (Nat.mod_le v.fst.nat (2 ^ v.snd.nat)); omega
  case bits => have := Nat.size_le.2 (Nat.lt_two_pow_self (n := v.fst.nat.size)); omega
  case eq =>
    have : 0 < v.fst.size := by cases v.fst <;> simp [Val.size]
    split <;> simp <;> omega
  case get => have := (v.fst.wide_get v.snd.path).trans v.wide_fst; omega
  case put =>
    have := v.fst.wide_put v.snd.fst.path v.snd.snd; have := v.wide_fst; have := v.snd.wide_snd.trans v.wide_snd; omega
theorem again_slow (f : Val → Run (Val × ℕ)) (hf : ∀ v, ∃ w m, f v = pure (w, m) ∧ w.wide ≤ v.wide + m) (n : ℕ) (s : Val) :
    ∃ w m, again f n s = pure (w, m) ∧ w.wide ≤ s.wide + m := by
  induction n generalizing s with
  | zero => exact ⟨s, 1, rfl, Nat.le_add_right _ _⟩
  | succ n ih =>
    obtain ⟨r, a, e, h⟩ := hf s; have := r.wide_snd
    by_cases h0 : r.fst = num 0
    · exact ⟨r.snd, a + 0 + (n + 1).size, by rw [again, e]; show Prog.bind (ite _ _ _) _ = _; rw [if_pos h0]; rfl, by omega⟩
    · obtain ⟨w, b, e', h'⟩ := ih r.snd
      exact ⟨w, a + b + (n + 1).size, by rw [again, e]; show Prog.bind (ite _ _ _) _ = _; rw [if_neg h0, e']; rfl, by omega⟩
theorem numbers_grow_slowly (E : Library) (c : Code) (hc : c.Still) (v : Val) :
    ∃ w m, run E c v = pure (w, m) ∧ w.wide ≤ v.wide + m := by
  induction c generalizing v with
  | id => exact ⟨_, _, rfl, Nat.le_add_right _ _⟩
  | fst => exact ⟨_, _, rfl, v.wide_fst.trans (Nat.le_add_right _ _)⟩
  | snd => exact ⟨_, _, rfl, v.wide_snd.trans (Nat.le_add_right _ _)⟩
  | num n => exact ⟨_, _, rfl, by simp only [wide]; omega⟩
  | op o => exact ⟨_, _, rfl, o.wide_run v⟩
  | pair f g ihf ihg =>
    obtain ⟨a, m, e, h⟩ := ihf hc.1 v; obtain ⟨b, n, e', h'⟩ := ihg hc.2 v
    exact ⟨pair a b, m + n + 1, by rw [run, e, e']; rfl, by simp only [wide]; omega⟩
  | comp f g ihf ihg =>
    obtain ⟨a, m, e, h⟩ := ihg hc.2 v; obtain ⟨b, n, e', h'⟩ := ihf hc.1 a
    exact ⟨b, m + n + 1, by rw [run, e]; show Prog.bind (run E f a) _ = _; rw [e']; rfl, by omega⟩
  | ite c t e ihc iht ihe =>
    obtain ⟨a, m, e1, -⟩ := ihc hc.1 v
    obtain ⟨b, n, e2, h2⟩ := iht hc.2.1 v; obtain ⟨b', n', e3, h3⟩ := ihe hc.2.2 v
    by_cases h0 : a = num 0
    · exact ⟨b', m + n' + 1, by rw [run, e1]; show Prog.bind (ite _ _ _) _ = _; rw [if_pos h0, e3]; rfl, by omega⟩
    · exact ⟨b, m + n + 1, by rw [run, e1]; show Prog.bind (ite _ _ _) _ = _; rw [if_neg h0, e2]; rfl, by omega⟩
  | loop b ih =>
    obtain ⟨w, m, e, h⟩ := again_slow _ (ih hc) v.fst.rounds v.snd
    exact ⟨w, m, e, by have := v.wide_snd; omega⟩
  | ask | draw _ | keep _ | box _ => exact hc.elim
  | serve e h ihe _ =>
    obtain ⟨a, m, e1, h1⟩ := ihe hc.1 v.fst
    exact ⟨pair a v.snd, m + 0 + 1, by rw [run, e1]; rfl, by have := v.wide_fst; have := v.wide_snd; simp only [wide]; omega⟩
end Cost
