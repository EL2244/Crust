import Cost.Proof.Term
noncomputable section
set_option linter.unusedVariables false
namespace Cost.Flat
open Classical Common Cost.Val
open Cost.Data (code)
variable {E : Library} {ρ D a g m m' n N : ℕ} {c f base step : Code}
  {v w ctx : Val}

def To' (E : Library) (v : Val) (c : Code) (w : Val) (m : ℕ) : Prop := ∃ j ≤ m, run E c v = pure (w, j)
theorem To'.le (h : To' E v c w m) (e : m ≤ m') : To' E v c w m' := let ⟨j, a, b⟩ := h; ⟨j, a.trans e, b⟩
theorem To'.of {α : Type} {x : α} {r : Rep α} (h : Ev E v x r c m) (e : ∀ u, r x u → u = w) : To' E v c w m :=
  let ⟨u, j, h1, h2, h3⟩ := h.out; ⟨j, h3, e u h2 ▸ h1⟩
theorem To'.ev {α : Type} {x : α} {r : Rep α} (h : To' E v c w m) (e : r x w) : Ev E v x r c m := let ⟨j, a, b⟩ := h; ⟨w, j, b, e, a⟩
theorem To'.pair {c' : Code} {w' : Val} (h : To' E v c w m) (h' : To' E v c' w' m') : To' E v (.pair c c') (Val.pair w w') (m + m' + 1) :=
  let ⟨j, a, b⟩ := h; let ⟨j', a', b'⟩ := h'; ⟨j + j' + 1, by omega, by simp only [run, b, b']; rfl⟩
theorem To'.comp {c' : Code} {w' : Val} (h : To' E v c w m) (h' : To' E w c' w' m') : To' E v (.comp c' c) w' (m + m' + 1) :=
  let ⟨j, a, b⟩ := h; let ⟨j', a', b'⟩ := h'
  ⟨j + j' + 1, by omega, by rw [run, b]; change Prog.bind (run E c' w) _ = _; rw [b']; rfl⟩
theorem To'.yes {b f' : Code} {x : Val} (h : To' E v b x m) (e : x ≠ num 0) (h' : To' E v f w m') : To' E v (.ite b f f') w (m + m' + 1) :=
  let ⟨j, a, p⟩ := h; let ⟨j', a', p'⟩ := h'
  ⟨j + j' + 1, by omega, by rw [run, p]; change Prog.bind (if x = num 0 then _ else _) _ = _; rw [if_neg e, p']; rfl⟩
theorem To'.no {b f' : Code} (h : To' E v b (num 0) m) (h' : To' E v f' w m') : To' E v (.ite b f f') w (m + m' + 1) :=
  let ⟨j, a, p⟩ := h; let ⟨j', a', p'⟩ := h'
  ⟨j + j' + 1, by omega, by rw [run, p]; change Prog.bind (if num 0 = num 0 then _ else _) _ = _; rw [if_pos rfl, p']; rfl⟩
theorem To'.now {j : ℕ} (h : run E c v = pure (w, j)) : To' E v c w j := ⟨j, le_rfl, h⟩
theorem To'.lit (i : ℕ) : To' E v (.num i) (num i) (i.size + 1) := .now rfl
theorem To'.op (o : Op) {c' : Code} {w' : Val} (h : To' E v c w m) (h' : To' E v c' w' m') :
    To' E v (ap o c c') (o.run w w').1 (m + m' + 1 + (o.run w w').2 + 1) := (h.pair h').comp (.now rfl)
section
variable {c' : Code} {x y : ℕ} (h : To' E v c (num x) m) (h' : To' E v c' (num y) m')
include h h'
theorem To'.add : To' E v (ap .add c c') (num (x + y)) (m + m' + x.size + y.size + 3) := (h.op .add h').le (by simp only [Op.run, nat]; omega)
theorem To'.sub : To' E v (ap .sub c c') (num (x - y)) (m + m' + x.size + y.size + 3) := (h.op .sub h').le (by simp only [Op.run, nat]; omega)
theorem To'.shr : To' E v (ap .shr c c') (num (x / 2 ^ y)) (m + m' + x.size + y.size + 3) := (h.op .shr h').le (by simp only [Op.run, nat]; omega)
theorem To'.low : To' E v (ap .low c c') (num (x % 2 ^ y)) (m + m' + x.size + y.size + 3) := (h.op .low h').le (by simp only [Op.run, nat]; omega)
theorem To'.shl : To' E v (ap .shl c c') (num (x * 2 ^ y)) (m + m' + x.size + y.size + y + 3) :=
  (h.op .shl h').le (by simp only [Op.run, nat]; omega)
theorem To'.eq : To' E v (ap .eq c c') (num (if x = y then 1 else 0)) (m + m' + x.size + y.size + 4) := by
  have := (h.op .eq h').le (m' := m + m' + x.size + y.size + 4) (by simp only [Op.run, Val.size]; omega)
  simpa only [Op.run, num.injEq] using this
end

end Cost.Flat
