import Cost.Statement.Budgets
/-! # The budgets are met exactly -/
noncomputable section
namespace Cost.Budgets
open Classical Common Val Circuit Shape
open Data (code)

theorem run_wait (E : Library) (v : Val) : ∀ k, run E (wait k) v = .ret (v, 2 * k + 1)
  | 0 => rfl
  | k + 1 => by rw [wait, run, run_wait E v k]; rfl
theorem run_after (E : Library) (c : Code) (v : Val) (k : ℕ) :
    run E (.comp c (wait k)) v = (run E c v).bind fun r => .ret (r.1, 2 * k + 1 + r.2 + 1) := by rw [run, run_wait]; rfl
theorem coin_mem {ζ j : ℕ} {v w : Val} : w ∈ ((coins ζ).law j v).support ↔ w = num 0 ∨ w = num 1 :=
  (PMF.mem_support_map_iff ..).trans ⟨fun ⟨i, _, e⟩ => by subst e; fin_cases i <;> simp,
    fun h => h.elim (fun e => ⟨0, PMF.mem_support_uniformOfFintype _, e.symm⟩) fun e => ⟨1, PMF.mem_support_uniformOfFintype _, e.symm⟩⟩
theorem branch (E : Library) (k m : ℕ) (w : Val) : (((if w = num 0 then run E .id (num 0) else run E (wait k) (num 0)) : Run _).bind
    fun r => .ret (r.1, m + r.2 + 1)) = .ret (num 0, if w = num 0 then m + 2 else m + (2 * k + 1) + 1) := by
  rw [run_wait]; split <;> rfl
theorem ends_ping {β : Type} {ζ ρ m : ℕ} {P : β → ℕ → Prop} {k : Val → Run β} :
    Ends Bit (coins ζ) ρ P (.ask (.inl (num 0)) k) m ↔ ∀ r : Bool, (code r).size ≤ ρ → Ends Bit (coins ζ) ρ P (k (code r)) (m + ζ) :=
  ⟨fun h => h.2 () rfl, fun h => ⟨⟨(), rfl⟩, fun _ _ => h⟩⟩
theorem worst : Worst := fun ζ k u n => by
  have a : run (coins ζ) (.ite ping (wait k) .id) (num 0) =
      .ask (.inl (num 0)) fun w => .ret (num 0, if w = num 0 then 3 + 2 else 3 + (2 * k + 1) + 1) :=
    congrArg (Prog.ask _) (funext fun w => branch _ k 3 w)
  have b : run (coins ζ) (.ite (.draw 0) (wait k) .id) (num 0) =
      .draw ((coins ζ).law 0 (num 0)) fun w => .ret (num 0, if w = num 0 then 1 + 2 else 1 + (2 * k + 1) + 1) :=
    congrArg (Prog.draw _) (funext fun w => branch _ k 1 w)
  have c : run (coins ζ) (.ite (.keep 0) (wait k) .id) (num 0) =
      .ask (.inr (0, num 0)) fun w => .ret (num 0, if w = num 0 then 2 + 2 else 2 + (2 * k + 1) + 1) :=
    congrArg (Prog.ask _) (funext fun w => branch _ k 2 w)
  simp only [Pays, a, b, c, ends_ping]
  simp only [Ends, coin_mem, Bool.forall_bool, code, Val.size, forall_eq_or_imp, forall_eq, show ∀ z, (coins ζ).toll z = ζ from fun _ => rfl]
  simp [Nat.size_one]
  omega
theorem fees : Fees := fun E ρ j v u n => by
  obtain ⟨b, hb⟩ := (E.law j v).support_nonempty
  refine ⟨⟨fun h => ?_, fun h _ _ => ⟨?_, trivial⟩⟩, ⟨fun h => ?_, fun h _ _ => ⟨?_, trivial⟩⟩, fun w e => ?_⟩
  · have : E.fee j v + 1 + u ≤ n := (h b hb).1
    omega
  · show E.fee j v + 1 + u ≤ n; omega
  · have : E.fee j v + 2 * v.size + (u + E.toll (.inr (j, v))) ≤ n := (h b hb).1
    omega
  · show E.fee j v + 2 * v.size + (u + E.toll (.inr (j, v))) ≤ n; omega
  · simp only [Pays, run, e]
    show E.fee j v + 1 + u ≤ n ∧ True ↔ _
    simp only [and_true]; omega
theorem run_first (E : Library) (a u : ℕ) (v : Val) : run E (.comp (.pair (.num u) (.num 0)) (wait a)) v =
    .ret (pair (num u) (num 0), 2 * a + 1 + (u.size + 1 + 1 + 1) + 1) := run_after ..
theorem run_last (E : Library) (a u : ℕ) (v : Val) : run E (.comp (.num u) (wait a)) v = .ret (num u, 2 * a + 1 + (u.size + 1) + 1) := run_after ..
theorem run_ans (E : Library) (a u : ℕ) (v : Val) : run E (.comp (.num u) (.comp ping (wait a))) v =
    .ask (.inl (num 0)) fun _ => .ret (num u, 2 * a + 1 + 3 + 1 + (u.size + 1) + 1) := by rw [run, run_after]; rfl
theorem run_host (E : Library) (a u : ℕ) (v : Val) : run E (.comp (.pair (.num u) (.num 1)) (.comp ping (wait a))) v =
    .ask (.inl (num 0)) fun _ => .ret (pair (num u) (num 1), 2 * a + 1 + 3 + 1 + (u.size + 1 + 2 + 1) + 1) := by rw [run, run_after]; rfl
theorem codes_num (u : ℕ) : Codes ℕ (num u) := ⟨u, rfl⟩
theorem both_ways {γ : Type 1} {P : γ → Prop} {x y : γ} : (∀ r : Whole true, P (if r = 1 then x else y)) ↔ P x ∧ P y :=
  ⟨fun h => ⟨by simpa using h 1, by simpa using h 0⟩, fun h r => by split; exacts [h.1, h.2]⟩
theorem parts : Parts := fun ζ a e b c u v w β => by
  refine ⟨fun T ok => ?_, fun τ s => ?_⟩
  · simp only [Reduction.Costs, Pays, slow, run_first, Ends, caller, Reduction.Own, PMF.mem_support_uniformOfFintype, Bool.forall_bool, run_host, ends_ping]
    simp [Reduction.Own, Pays, run_last, Ends, code, Val.size, Val.fst, Val.snd, codes_num, Nat.size_one]
    rw [both_ways (P := fun p => Reduction.Own ℕ Bit (coins ζ) _ id 2 β ok p (num 1) _)]
    simp [Reduction.Own, Pays, run_host, run_last, ends_ping, Ends, code, Val.size, Val.fst, Val.snd, codes_num, Nat.size_one]
    by_cases ok (num 0) <;> by_cases ok (num 1) <;> simp [*]
    omega
  · simp only [Reduction.Quick, Pays, slow, run_ans, ends_ping, Ends, Bool.forall_bool]
    simp [code, Val.size, codes_num, Nat.size_one]
    omega
theorem junk : Junk := fun ζ β T => by
  have no : ¬ Codes ℕ (pair (num 0) (num 0)) := fun ⟨_, e⟩ => nomatch e
  refine ⟨fun h => no (h () le_rfl).2.1.1, fun h => ?_, fun h => ?_, fun τ s h => no (h true rfl).2.1⟩
  · exact no (((h () le_rfl).2.2.2 false (PMF.mem_support_uniformOfFintype _)).2).2.1.1
  · simp only [Reduction.Costs, Pays, slow, run_first, Ends, caller, Reduction.Own, PMF.mem_support_uniformOfFintype, Bool.forall_bool, run_host, ends_ping] at h
    simp [Reduction.Own, Pays, run, Ends, code, Val.size, Val.fst, Val.snd, no, pure, bind, Prog.bind] at h

theorem lay_wait (L : Lent) (a g : ℕ) (t : Shape) : ∀ k, ∃ f, lay L a g (wait k) t = some ⟨t, 2 * k + 1, f⟩ ∧ ∀ d, (f d).1 = 0
  | 0 => ⟨_, rfl, fun d => by split <;> rfl⟩
  | k + 1 => by
    obtain ⟨f, e, hf⟩ := lay_wait L a g t k
    refine ⟨_, by simp only [wait, lay, e, laid, Option.bind_eq_bind, Option.bind_some]; rfl, fun d => ?_⟩
    simp only [hf]
    split <;> [rfl; rfl; (split <;> rfl)]
theorem units : Units := fun L a g t n s => by
  refine ⟨fun k x hx => ?_, fun φ b h => ?_, fun M T h => ?_⟩
  · obtain ⟨f, e, hf⟩ := lay_wait L a g (node t (known s)) k
    obtain ⟨u, -, rfl⟩ : ∃ u, L.out none t = some u ∧ x = ⟨u, 1, fun d => match u.value, d with
        | some _, _ | _, .none => (0, .none) | _, _ => (t.whole + L.fee none t u d + g * ((t.size - 1) / 1088 + max 1 (L.squeeze none t u d)), .all)⟩ := by
      obtain ⟨u, h, e⟩ := Option.bind_eq_some_iff.1 hx
      exact ⟨u, h, (Option.some.inj e).symm⟩
    have e' : called L g none t = some _ := hx
    simp only [Wired, answering, lay, Shape.fill, Shape.Holds, e, e', laid, Shape.part, Shape.left, Option.bind_eq_bind, Option.bind_some, Option.mem_def,
      Option.some.injEq, exists_eq_left', true_and]
    refine forall_congr' fun d => ?_
    rcases hv : u.value with _ | v <;> rcases ht : t.value with _ | v' <;> cases d <;> simp [hf] <;> omega
  · obtain ⟨-, x, hx, -⟩ := h
    exact nomatch hx
  · exact nomatch h.1.2 (num 0)
theorem table_pays {κ T u s s' n} {C : Finset Val} (h : (table T u).Writes κ s s' n) (hC : ∀ k ∈ C, k.size ≤ κ ∧ s.get k.path ≠ s'.get k.path) :
    C.card * u.whole ≤ n := by
  obtain ⟨K, same, le⟩ := h
  have : C ⊆ K := fun k hk => by_contra fun no => (hC k hk).2 (same k no (hC k hk).1)
  have a : C.card * u.whole ≤ ∑ k ∈ C, (2 * k.size + u.whole) := Finset.card_nsmul_le_sum C _ _ fun _ _ => Nat.le_add_left _ _
  exact a.trans ((Finset.sum_le_sum_of_subset this).trans (le_of_add_le_right le))
theorem cells : Cells := fun ζ D n M T u T' u' X s C C' h => by
  refine ⟨fun a b => ?_, fun x hx r m e a b => ?_⟩
  · obtain ⟨m, lt, p, q⟩ := h.1
    have := table_pays p a; have := table_pays q b; omega
  · have := h.2 x hx
    rw [e] at this
    obtain ⟨m, lt, p, q⟩ := this
    have := table_pays p a; have := table_pays q b; omega
theorem get_zero : ∀ p, (num 0).get p = num 0
  | [] => rfl
  | b :: p => by cases b <;> exact get_zero p
theorem oneCell : OneCell := fun ζ D n => by
  have w : (bits 1).whole = 6 := by decide
  have ap : apart (num 0) (pair (pair (num 1) (num 0)) (num 0)) = 3 := by simp [apart, Val.fst, Val.snd]
  have e : ∃ m, run (coins ζ) (.pair (.num 0) (.comp (.op .put) (.pair .snd (.pair (.num 0) (.num 1))))) (pair (code false) (num 0)) =
      .ret (pair (num 0) (pair (pair (num 1) (num 0)) (num 0)), m) := ⟨_, rfl⟩
  obtain ⟨m, e⟩ := e
  simp only [Stays, answering, Set.mem_singleton_iff, forall_eq, e, Ends, Val.snd, Shape.Writes, ap, w]
  refine ⟨fun ⟨_, K, same, le⟩ => ?_, fun h => ⟨⟨∅, fun _ _ _ => trivial, by simp [apart]⟩, {num 0}, fun k hk _ => ?_, by simp [Val.size]; omega⟩⟩
  · have : num 0 ∈ K := by_contra fun no => nomatch same _ no (by decide)
    have := Finset.single_le_sum (f := fun k : Val => 2 * k.size + 6) (fun _ _ => Nat.zero_le _) this
    simp only [Val.size, Nat.size_zero] at this; omega
  · rw [get_zero]
    match k, hk with
    | pair a b, _ => exact (get_zero _).symm
    | num j, hk =>
      have : j.bits ≠ [] := fun z => hk (by
        have := Nat.size_eq_bits_len j
        rw [z] at this; simp [Nat.size_eq_zero.1 this.symm])
      obtain ⟨b, l, z⟩ := List.exists_cons_of_ne_nil this
      simp only [Val.path, z, List.flatMap_cons, List.cons_append, List.nil_append]
      exact (get_zero (b :: _)).symm
end Cost.Budgets
