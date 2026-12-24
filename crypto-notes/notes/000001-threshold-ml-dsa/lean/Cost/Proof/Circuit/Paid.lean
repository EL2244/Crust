import Cost.Proof.Circuit.Trace
/-! # Controls on the circuit count: what each rule pays, and what it refuses -/
noncomputable section
set_option linter.unusedVariables false
namespace Cost.Circuit
open Classical Common Val Cost.Circuit.Shape
open Data (code)
variable {L : Lent} {a g m n : ℕ} {t u x y : Shape} {d : Need} {k : Need → ℕ × Need} {X : Laid}

theorem laid_out (h : X ∈ laid u m k) : X.out = u ∧ X.pre = m + 1 := by cases h; exact ⟨rfl, rfl⟩
theorem laid_live (h : X ∈ laid u m k) (hu : u.value = none) (hd : d ≠ .none) : X.back d = k d := by
  cases h
  dsimp only
  rw [hu]; cases d <;> first | rfl | exact absurd rfl hd

/-! ## Calls -/
/-- A call whose answer is read pays the wires of its key, its fee, and g for each full block of its key and each permutation that
gives what is read. -/
theorem call_pays {j : Option ℕ} (h : X ∈ called L g j t) (hu : X.out.value = none) (hd : d ≠ .none) :
    t.whole + L.fee j t X.out d + g * ((t.size - 1) / 1088 + max 1 (L.squeeze j t X.out d)) ≤ (X.back d).1 := by
  obtain ⟨u, -, h⟩ := Option.mem_bind_iff.1 h
  rw [(laid_out h).1] at hu ⊢
  rw [laid_live h hu hd]
theorem call_live {j : Option ℕ} (h : X ∈ called L g j t) (hu : X.out.value = none) (hd : d ≠ .none) : g ≤ (X.back d).1 :=
  le_trans (Nat.le_mul_of_pos_right g (by omega)) (le_of_add_le_right (call_pays h hu hd))
theorem bits_value (h : 0 < n) : (Shape.bits n).value = none ∧ (Shape.bits n).width = n := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; exact ⟨rfl, rfl⟩

/-! ## Places add up -/
/-- Both parts of a pair, both steps of a sequence, and the test with both branches in superposition are paid. -/
theorem places_add {b c c' : Code} (hd : d ≠ .none) (hu : X.out.value = none) :
    (X ∈ lay L a g (.pair c c') t → ∃ x ∈ lay L a g c t, ∃ y ∈ lay L a g c' t,
      x.pre + (x.back d.fst).1 + (y.pre + (y.back d.snd).1) < X.pre + (X.back d).1) ∧
    (X ∈ lay L a g (.comp c c') t → ∃ x ∈ lay L a g c' t, ∃ y ∈ lay L a g c x.out,
      x.pre + (x.back (y.back d).2).1 + (y.pre + (y.back d).1) < X.pre + (X.back d).1) ∧
    ∀ k ∈ lay L a g b t, ∀ w p q, k.out = cell w p q → X ∈ lay L a g (.ite b c c') t → ∃ x ∈ lay L a g c t, ∃ y ∈ lay L a g c' t,
      k.pre + (k.back (.part (w + 1) .none .none)).1 + (x.pre + (x.back (X.out.trim d)).1) + (y.pre + (y.back (X.out.trim d)).1) +
        w + X.out.reads d < X.pre + (X.back d).1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun k hk w p q e h => ?_⟩
  iterate 2
    simp only [lay, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    refine ⟨x, hx, y, hy, ?_⟩
    rw [laid_live h ((laid_out h).1 ▸ hu) hd, (laid_out h).2]; dsimp only; omega
  simp only [lay, Option.mem_def, Option.bind_eq_bind, Option.mem_def.1 hk, Option.bind_some, e, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, h⟩ := h
  refine ⟨x, hx, y, hy, ?_⟩
  rw [laid_live h ((laid_out h).1 ▸ hu) hd, (laid_out h).2, (laid_out h).1]; dsimp only; omega
/-- An operation on classical parts pays its steps. -/
theorem known_pays {o : Op} {p q : Val} : ∀ X ∈ lay L a g (.op o) (node (known p) (known q)), (o.run p q).2 < X.pre :=
  fun X h => (laid_out (u := known (o.run p q).1) (k := (0, ·)) h).2 ▸ Nat.lt_succ_self _

/-! ## Tests of equality, reads and writes -/
theorem op_wired {o : Op} (h : x.value = none ∨ y.value = none) : lay L a g (.op o) (node x y) = wired a o x y := by
  show (match node x y, x.value, y.value with
    | cell .., _, _ => none | _, some x, some y => laid (.known (o.run x y).1) (o.run x y).2 (0, ·) | _, _, _ => wired a o x y) = _
  rcases h with h | h <;> rw [h]
  cases x.value <;> rfl
/-- A test of equality pays for the known parts that it compares. -/
theorem eq_pays (h : x.value = none ∨ y.value = none) (hX : X ∈ lay L a g (.op .eq) (node x y)) :
    x.text + y.text ≤ (X.back .all).1 := by
  rw [op_wired h] at hX
  have e : X ∈ laid (.bits 1) (0 + (x.width + y.width + 1) / 2 ^ 64) fun d => let n := d.cut (1 + 1)
      if n ≤ 1 then (0, .none) else (x.whole + y.whole, .part 0 .all .all) := by
    unfold wired at hX; cases y.value <;> exact hX
  rw [laid_live (d := .all) e rfl nofun]
  change _ ≤ x.whole + y.whole
  unfold Shape.whole; omega
theorem eq_known_paid (b b' : Val) : ∀ X ∈ lay L a g (.op .eq) (node (node (known b) (.bits 1)) (node (known b') (.bits 1))),
    b.size + b'.size ≤ (X.back .all).1 := fun X h => le_trans (by simp only [text]; omega) (eq_pays (.inl rfl) h)
/-- A read pays a for each wire and node that is read of the cell. -/
theorem get_pays {T : Val} (h : y.value = none) (hX : X ∈ lay L a g (.op .get) (node (.table T u) y)) (hu : u.value = none)
    (hd : d ≠ .none) : (y.whole + u.reads d + 2 * a) * a ≤ (X.back d).1 := by
  rw [op_wired (.inr h)] at hX
  have e : X ∈ laid u y.text fun d => ((y.whole + u.reads d + 2 * a) * a, .part 0 .none .all) := by
    unfold wired at hX; rw [h] at hX
    change X ∈ (if keyBits < y.size then none else _) at hX
    split_ifs at hX
    · cases hX
    · exact hX
  rw [laid_live e hu hd]
def chain : ℕ → Shape | 0 => .bits 1 | n + 1 => cell 0 (chain n) (known (num 0))
/-- The need that walks down to the two wires of a chain. -/
def deep : ℕ → Need | 0 => .all | n + 1 => .part 1 (deep n) .none
theorem chain_reads : ∀ n, n < (chain n).reads .all ∧ n < (chain n).reads (deep n) ∧ (chain n).value = none ∧ deep n ≠ .none
  | 0 => ⟨by decide, by decide, rfl, nofun⟩
  | n + 1 => by
    obtain ⟨h1, h2, -, -⟩ := chain_reads n
    exact ⟨show _ < _ + (chain n).reads .all + _ + 1 by omega, show _ < _ + (chain n).reads (deep n) + _ + 1 by omega, rfl, nofun⟩
/-- The shape holds an empty cell and a chain of n pairs, and a read of such cells costs n a. -/
theorem chain_paid {T : Val} (h : y.value = none) :
    ((Shape.table (num 0) (chain n)).Holds (num 0) ∧ (chain n).Holds ((pair · (num 0))^[n] (num 1))) ∧
    ∀ X ∈ lay L a g (.op .get) (node (.table T (chain n)) y), n * a ≤ (X.back .all).1 ∧ n * a ≤ (X.back (deep n)).1 := by
  refine ⟨⟨⟨rfl, fun k => ?_⟩, ?_⟩, fun X hX => ?_⟩
  · have e : ∀ l, (num 0).get l = num 0 := fun l => by induction l <;> simp_all [Val.get, Val.fst, Val.snd]
    rw [e]; cases n <;> exact Nat.zero_le _
  · induction n with
    | zero => exact Nat.size_one.le
    | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨ih, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := chain_reads n
  exact ⟨le_trans (Nat.mul_le_mul_right a (by omega)) (get_pays h hX h3 nofun),
    le_trans (Nat.mul_le_mul_right a (by omega)) (get_pays h hX h3 h4)⟩
theorem put_wired : wired a .put x y = none := by unfold wired; cases y.value <;> rfl
/-- A write gives a known value and no table, and only a table is read in superposition. -/
theorem put_known (hX : X ∈ lay L a g (.op .put) t) : ∃ v, X.out = .known v := by
  have hX : X ∈ (match t, t.left.value, t.right.value with
    | cell .., _, _ => none | _, some x, some y => laid (.known (Op.put.run x y).1) (Op.put.run x y).2 (0, ·)
    | _, _, _ => wired a .put t.left t.right) := hX
  split at hX
  · cases hX
  · exact ⟨_, (laid_out hX).1⟩
  · rw [put_wired] at hX; cases hX
theorem known_unread {T : Val} (h : y.value = none) : lay L a g (.op .get) (node (known T) y) = none := by
  rw [op_wired (.inr h)]; unfold wired; rw [h]
theorem refused (b c : Code) (j : ℕ) : lay L a g (.loop b) t = none ∧ lay L a g (.draw j) t = none ∧
    lay L a g (.box j) t = none ∧ lay L a g (.serve b c) t = none := ⟨rfl, rfl, rfl, rfl⟩
/-- A key past keyBits is refused. -/
theorem long_key {T : Val} (h : y.value = none) (hk : keyBits < y.size) : lay L a g (.op .get) (node (.table T u) y) = none := by
  rw [op_wired (.inr h)]; unfold wired; rw [h]; exact if_pos hk

/-! ## Copies of tables -/
/-- A move between two tables pays the key and a whole slot for each cell that differs, whatever parts the tables share. -/
theorem cells_paid {κ : ℕ} {T s s' : Val} (C : Finset Val) (hC : ∀ k ∈ C, k.size ≤ κ ∧ s.get k.path ≠ s'.get k.path)
    (h : (Shape.table T u).Writes κ s s' n) : ∑ k ∈ C, (2 * k.size + u.whole) ≤ n := by
  obtain ⟨K, h1, h2⟩ := h
  exact (Finset.sum_le_sum_of_subset fun k hk => by_contra fun c => (hC k hk).2 (h1 k c (hC k hk).1)).trans (le_of_add_le_right h2)
/-- One changed cell also pays a turn of the walk that finds it. -/
theorem swap_paid {κ : ℕ} {T s s' key : Val} (hk : key.size ≤ κ) (e : s.get key.path ≠ s'.get key.path)
    (h : (Shape.table T u).Writes κ s s' n) : 2 * key.size + u.whole < n := by
  obtain ⟨K, h1, h2⟩ := h
  have m : key ∈ K := by_contra fun c => e (h1 key c hk)
  have := Finset.single_le_sum (f := fun k : Val => 2 * k.size + u.whole) (fun _ _ => Nat.zero_le _) m
  have : 0 < apart s s' := by
    have ne : s ≠ s' := fun c => e (c ▸ rfl)
    cases s' <;> simp [apart, ne]
  omega
/-- So a move that swaps two marked tables with a changed cell is not free. -/
theorem swap_parts {κ : ℕ} {T T' s s' key : Val} (hk : key.size ≤ κ) (e : s.get key.path ≠ s'.get key.path)
    (h : (node (.table T u) (.table T' u)).Writes κ (pair s s') (pair s' s) n) : 2 * (2 * key.size + u.whole) < n := by
  obtain ⟨m, hm, h1, h2⟩ := h
  have := swap_paid hk e h1; have := swap_paid hk e.symm h2
  omega
/-- A test of equality whose bit is read pays for the wires and the known parts of both sides. -/
theorem eq_wires (h : x.value = none ∨ y.value = none) (hX : X ∈ lay L a g (.op .eq) (node x y)) (hd : 1 < d.cut 2) :
    x.whole + y.whole ≤ (X.back d).1 := by
  rw [op_wired h] at hX
  have e : X ∈ laid (.bits 1) (0 + (x.width + y.width + 1) / 2 ^ 64) fun d => let n := d.cut (1 + 1)
      if n ≤ 1 then (0, .none) else (x.whole + y.whole, .part 0 .all .all) := by
    unfold wired at hX; cases y.value <;> exact hX
  rw [laid_live e rfl (by rintro rfl; exact absurd hd (by decide))]
  dsimp only
  rw [if_neg (not_le.2 hd)]
/-- An operation on classical parts pays its steps, whatever shape holds them. -/
theorem steps_paid {o : Op} {p q : Val} (h : t.left.value = some p) (h' : t.right.value = some q) (hX : X ∈ lay L a g (.op o) t) :
    (o.run p q).2 < X.pre := by
  have hX : X ∈ (match t, t.left.value, t.right.value with
    | cell .., _, _ => none | _, some x, some y => laid (.known (o.run x y).1) (o.run x y).2 (0, ·)
    | _, _, _ => wired a o t.left t.right) := hX
  rw [h, h'] at hX
  cases t <;> first | exact (laid_out (u := known (o.run p q).1) (k := (0, ·)) hX).2 ▸ Nat.lt_succ_self _ | cases hX
end Cost.Circuit
