import NistP.Cores.P384Ifma256.Model.TableScripts
/-! # The doublings on the slope plane and the table of odd multiples -/
namespace NistP.P384Ifma256
open Sched OverScript

section
variable {R : Type} [CommRing R]

/-- The state after `i` doublings. -/
def state (x y : R) : ℕ → List R
  | 0 => enter.eval [x, y]
  | i + 1 => planeDbl.eval (state x y i)

/-- Its coordinates. -/
def co (x y : R) (i q : ℕ) : R := (state x y i).getD q 0

theorem state_eq (x y : R) (i : ℕ) : state x y i = [co x y i 0, co x y i 1, co x y i 2, co x y i 3] := by
  have : (state x y i).length = 4 := by cases i <;> simp only [state, Slp.eval, List.length_map] <;> rfl
  unfold co
  match state x y i, this with
  | [_, _, _, _], _ => rfl

theorem dbl_co (x y : R) (i : ℕ) : planeDbl.eval [co x y i 0, co x y i 1, co x y i 2, co x y i 3] =
    [co x y (i + 1) 0, co x y (i + 1) 1, co x y (i + 1) 2, co x y (i + 1) 3] := by
  rw [← state_eq, ← state_eq, state]

theorem run_append (env : List R) (l l' : List (Slp × List Expr)) :
    Chain.run env (l ++ l') = Chain.run (Chain.run env l) l' := by
  induction l generalizing env with
  | nil => rfl
  | cons t l ih => exact ih _

def states (x y : R) (n : ℕ) : List R := [x, y] ++ (List.range n).flatMap (state x y)

theorem length_states (x y : R) (n : ℕ) : (states x y n).length = 2 + 4 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [states, List.range_succ, List.flatMap_append, ← List.append_assoc, List.length_append] at ih ⊢
    rw [ih, List.flatMap_singleton, state_eq]; rfl

theorem states_succ (x y : R) (n : ℕ) : states x y (n + 1) = states x y n ++ state x y n := by
  simp [states, List.range_succ]

theorem states_getD (x y : R) {n i q : ℕ} (hi : i < n) (hq : q < 4) : (states x y n).getD (2 + 4 * i + q) 0 = co x y i q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [states_succ]
    by_cases e : i = n
    · subst e
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, length_states, co]
    · rw [getD_prefix _ _ (by rw [length_states]; omega), ih (by omega)]

def dblApp (i : ℕ) : Slp × List Expr := (planeDbl, [.var (2 + 4 * i + 0), .var (2 + 4 * i + 1), .var (2 + 4 * i + 2), .var (2 + 4 * i + 3)])

theorem run_dbl (x y : R) (n : ℕ) : Chain.run (states x y 1) ((List.range n).map dblApp) = states x y (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, run_append, ih, states_succ x y (n + 1)]
    simp only [List.map_cons, List.map_nil, Chain.run, dblApp, Expr.eval, Int.cast_zero]
    rw [states_getD x y n.lt_succ_self (by omega), states_getD x y n.lt_succ_self (by omega),
      states_getD x y n.lt_succ_self (by omega), states_getD x y n.lt_succ_self (by omega), ← state_eq, state]

/-- A chain that ends with a program and returns its results. -/
theorem eval_last (n k : ℕ) (l : List (Slp × List Expr)) (f : Slp) (as : List Expr) (x : List R)
    (hk : (Chain.run x l).length = k) :
    Chain.eval ⟨n, l ++ [(f, as)], (List.range f.outs.length).map fun i => .var (k + i)⟩ x =
      f.eval (as.map (·.eval (Chain.run x l))) := by
  simp only [Chain.eval, run_append, Chain.run]
  apply List.ext_getElem
  · simp [Slp.eval]
  · intro i h1 h2
    simp [Expr.eval, ← hk, List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_eq_getElem h2]

def triples : List (ℕ × ℕ × ℕ) := (List.range 3).flatMap fun g => (List.range 4).flatMap fun q => (List.range 4).map fun j => (g, q, j)

theorem tableChain_eval (x y : R) : tableChain.eval [x, y] = table.eval (triples.map fun t => co x y (96 * t.2.2 + t.1) t.2.1) := by
  have : tableChain = ⟨2, ((enter, [.var 0, .var 1]) :: (List.range 290).map dblApp) ++
      [(table, triples.map fun t => .var (2 + 4 * (96 * t.2.2 + t.1) + t.2.1))],
      (List.range table.outs.length).map fun i => .var (1166 + i)⟩ := by decide +kernel
  have e : Chain.run [x, y] ((enter, [.var 0, .var 1]) :: (List.range 290).map dblApp) = states x y 291 := by
    rw [← run_dbl x y 290]; simp [Chain.run, states, state, Expr.eval]
  rw [this, eval_last _ _ _ _ _ _ (by rw [e, length_states]), e, List.map_map]
  refine congrArg table.eval (List.map_congr_left fun t ht => ?_)
  have : ∀ t ∈ triples, 96 * t.2.2 + t.1 < 291 ∧ t.2.1 < 4 := by decide
  simpa only [Function.comp, Expr.eval, Int.cast_zero] using states_getD x y (this t ht).1 (this t ht).2

theorem lanesChain_eval (x y K0 K1 K2 K3 : R) :
    lanesChain.eval [co x y 0 0, co x y 0 1, co x y 0 2, co x y 0 3, K0, co x y 96 0, co x y 96 1, co x y 96 2, co x y 96 3, K1,
      co x y 192 0, co x y 192 1, co x y 192 2, co x y 192 3, K2, co x y 288 0, co x y 288 1, co x y 288 2, co x y 288 3, K3] =
      tableChain.eval [x, y] := by
  have : lanesChain = ⟨20, lanesChain.apps.dropLast ++ [(table, (lanesChain.apps.getLastD default).2)],
      (List.range table.outs.length).map fun i => .var (52 + i)⟩ := by decide +kernel
  rw [this, tableChain_eval, eval_last]
  · refine congrArg table.eval ?_
    simp [lanesChain, lanesChain.apps0, Chain.run, Expr.eval, dbl_co, triples, List.range_succ]
  · simp [lanesChain, lanesChain.apps0, Chain.run, Expr.eval, dbl_co]

end

def OnPlane (Q : Pt') (w t s eta K : F) : Prop := All (fun i => [w, t, s, eta, K].getD i 0) [Q] (planeFacts 1 0 0)

theorem onPlane (ho : ∀ Q : Pt', Q ≠ 0 → addOrderOf Q = P384.n) {P : Pt'} {x y : F} (h : IsAff P x y) (i : ℕ) :
    ∃ K, OnPlane ((2 : ℤ) ^ i • P) (co x y i 0) (co x y i 1) (co x y i 2) (co x y i 3) K := by
  induction i with
  | zero =>
    obtain ⟨g, key⟩ := checkChain_sound (m := params384.p) two_ne (orders ho) enter_script [x, y] rfl [P] (by
      simp only [All, List.forall_mem_cons, Fact.Holds, Lin.eval, ev]
      exact ⟨.of_isAff (by simpa using h) (by simp) (by simp), by simpa using h.ne_zero, by simp⟩)
    have : enterChain.eval [x, y] = [co x y 0 0, co x y 0 1, co x y 0 2, co x y 0 3] := by
      have := state_eq x y 0
      rw [state] at this
      simp [enterChain, enterChain.apps0, Chain.eval, Chain.run, Expr.eval, this]
    rw [this] at key
    exact ⟨g.getD 0 0, by simpa [OnPlane, All, planeFacts, Fact.Holds, ev, numer, cube] using key⟩
  | succ i ih =>
    obtain ⟨K, ih⟩ := ih
    obtain ⟨g, key⟩ := checkChain_sound (m := params384.p) two_ne (orders ho) step_script _ rfl _ (All.append ih (by
      simpa only [All, List.forall_mem_singleton, Fact.Holds] using Over.ne_zero (ih _ List.mem_cons_self)))
    have : stepChain.eval [co x y i 0, co x y i 1, co x y i 2, co x y i 3, K] =
        [co x y (i + 1) 0, co x y (i + 1) 1, co x y (i + 1) 2, co x y (i + 1) 3] := by
      simp [stepChain, stepChain.apps0, Chain.eval, Chain.run, Expr.eval, dbl_co]
    rw [this] at key
    exact ⟨g.getD 0 0, by
      simpa [OnPlane, All, planeFacts, Fact.Holds, ev, numer, cube, Lin.eval, pow_succ', mul_smul] using key⟩

theorem tableChain_outs : tableChain.outs.length = 68 := by decide +kernel

theorem OnPlane.at {Q : Pt'} {w t s eta K : F} (h : OnPlane Q w t s eta K) {ρ : ℕ → F} {Ps : List Pt'} {j o : ℕ}
    (hQ : Ps.getD j 0 = Q) (e : [ρ o, ρ (o + 1), ρ (o + 2), ρ (o + 3), ρ (o + 4)] = [w, t, s, eta, K]) :
    All ρ Ps (planeFacts 1 j o) ∧ (Fact.pnz [(1, j)]).Holds ρ Ps := by
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  subst hQ
  exact ⟨by simpa [OnPlane, All, planeFacts, Fact.Holds, ev, numer, cube, Lin.eval] using h,
    Over.ne_zero (h _ List.mem_cons_self)⟩

theorem lanes_correct (ho : ∀ Q : Pt', Q ≠ 0 → addOrderOf Q = P384.n) {Q : ℕ → Pt'}
    {w0 t0 s0 e0 K0 w1 t1 s1 e1 K1 w2 t2 s2 e2 K2 w3 t3 s3 e3 K3 : F} (h0 : OnPlane (Q 0) w0 t0 s0 e0 K0)
    (h1 : OnPlane (Q 1) w1 t1 s1 e1 K1) (h2 : OnPlane (Q 2) w2 t2 s2 e2 K2) (h3 : OnPlane (Q 3) w3 t3 s3 e3 K3) :
    ∃ g : List F, All (fun i => (lanesChain.eval [w0, t0, s0, e0, K0, w1, t1, s1, e1, K1, w2, t2, s2, e2, K2, w3, t3, s3, e3, K3] ++
      g).getD i 0) ((List.range 4).map Q) tableClaims :=
  checkChain_sound (m := params384.p) two_ne (orders ho) table_script _ rfl _ (by
    refine All.append (h0.at rfl rfl).1 (All.append (h1.at rfl rfl).1 (All.append (h2.at rfl rfl).1
      (All.append (h3.at rfl rfl).1 ?_)))
    simp only [All, List.forall_mem_cons]
    exact ⟨Over.ne_zero (h0 _ List.mem_cons_self), Over.ne_zero (h1 _ List.mem_cons_self),
      Over.ne_zero (h2 _ List.mem_cons_self), Over.ne_zero (h3 _ List.mem_cons_self), by simp⟩)

theorem table_correct (ho : ∀ Q : Pt', Q ≠ 0 → addOrderOf Q = P384.n) {P : Pt'} {x y : F} (h : IsAff P x y)
    {T : List F} (hT : T = tableChain.eval [x, y]) :
    T.length = 68 ∧ T.getD 64 0 * T.getD 66 0 ≠ 0 ∧ T.getD 64 0 = T.getD 65 0 ∧ T.getD 66 0 = T.getD 67 0 ∧
    ∀ j < 4, ∀ i < 8, Over ((((2 * i + 1 : ℕ) : ℤ) * 2 ^ (96 * j)) • P) (T.getD 64 0 * T.getD 66 0)
      (T.getD (16 * j + i) 0) (2 * T.getD (16 * j + 8 + i) 0) := by
  choose K hK using onPlane ho h
  obtain ⟨g, key⟩ := lanes_correct ho (Q := fun j => (2 : ℤ) ^ (96 * j) • P) (hK (96 * 0)) (hK (96 * 1)) (hK (96 * 2)) (hK (96 * 3))
  have hP : ∀ j < 4, ((List.range 4).map fun j => (2 : ℤ) ^ (96 * j) • P).getD j 0 = (2 : ℤ) ^ (96 * j) • P := by
    intro j hj; simp [List.getD_eq_getElem?_getD, hj]
  generalize ((List.range 4).map fun j => (2 : ℤ) ^ (96 * j) • P) = Ps at hP key
  simp only [Nat.reduceMul] at key
  rw [lanesChain_eval, ← hT] at key
  have hl : T.length = 68 := hT ▸ (eval_length _ _).trans tableChain_outs
  have e : ∀ i < 68, (T ++ g).getD i 0 = T.getD i 0 := fun i hi => getD_prefix _ _ (hl ▸ hi) _
  simp only [All, tableClaims, List.forall_mem_cons, Fact.Holds, ev] at key
  obtain ⟨k1, k2, k3, k4⟩ := key
  rw [e _ (by omega), e _ (by omega)] at k1 k2 k3
  refine ⟨hl, k1, sub_eq_zero.1 k2, sub_eq_zero.1 k3, fun j hj i hi => ?_⟩
  have := k4 _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩)
  simp only [ev, Lin.eval, hP j hj] at this
  rw [e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega)] at this
  simpa [mul_smul] using this

end NistP.P384Ifma256
