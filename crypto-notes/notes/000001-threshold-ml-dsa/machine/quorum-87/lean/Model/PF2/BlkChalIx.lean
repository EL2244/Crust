import Model.PF2.BlkAt
/-! The calls chalIx and key. -/
namespace E2E.PF2.Bk
open MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog
variable {E : Env} {k : FKey} {w : Nat → Int} {n : Nat}

theorem rows_some {I r o} (h : RowsRel I (some r) o) : ∃ r', o = some r' ∧ r.length = 2 * (nonces I).length ∧ r'.length = r.length ∧
    r.map Prod.fst = r'.map Prod.fst ∧ firstChalIx (bits r) = firstChalIx (bits r') ∧
    ∀ j x x', firstChalIx (bits r) = some j → r[j]? = some x → r'[j]? = some x' → ∀ m, m < 1792 → x.2.2 m = x'.2.2 m := by
  cases o with
  | none => exact h.elim
  | some r' =>
    refine ⟨r', rfl, h.1, ?_, h.2⟩
    have := congrArg List.length h.2.1
    simpa using this.symm
theorem zOpen_eq {r r' : List Row} (l : r'.length = r.length) (a : firstChalIx (bits r) = firstChalIx (bits r'))
    (z : ∀ j x x', firstChalIx (bits r) = some j → r[j]? = some x → r'[j]? = some x' → ∀ m, m < 1792 → x.2.2 m = x'.2.2 m) :
    zOpen r' = zOpen r := by
  unfold bits at a z
  unfold zOpen
  rw [← a]
  cases e : firstChalIx (r.map (·.2.1)) with
  | none => rfl
  | some j =>
    show tab 1792 (zAt r' j) = tab 1792 (zAt r j)
    unfold tab zAt
    refine List.map_congr_left fun m hm => ?_
    by_cases c : j < r.length
    · have c' : j < r'.length := l ▸ c
      rw [List.getElem?_eq_getElem c, List.getElem?_eq_getElem c']
      exact (z j _ _ e (List.getElem?_eq_getElem c) (List.getElem?_eq_getElem c') m (List.mem_range.1 hm)).symm
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt c), List.getElem?_eq_none (l ▸ Nat.le_of_not_lt c)]
theorem Rel.rows {s : S3 × (PSt × Tb)} {s' : SW × Lighter.StS} (h : Rel E k w n s s') {b I r}
    (e : (s.1.1.at b I).bind (·.2.1.rows) = some r) : ∃ r' φ, (s'.1.1.at b I).bind (·.2.1.rows) = some r' ∧ φ ∈ s.1.1.phs ∧ φ.b = b ∧ φ.I = I ∧
      φ.rows = some r ∧ r'.map Prod.fst = r.map Prod.fst ∧ firstChalIx (r'.map (·.2.1)) = firstChalIx (r.map (·.2.1)) ∧ zOpen r' = zOpen r := by
  obtain ⟨⟨B, φ, u⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨W, φ', e', -, -, hu, -, eb, eI, pr, -⟩ := h.at e1
  have e2 : φ.rows = some r := e2
  have q := pr.rows
  rw [e2] at q
  obtain ⟨r', a, -, l, c, d, z⟩ := rows_some q
  exact ⟨r', φ, by rw [e']; exact a, List.mem_of_getElem? hu, eb, eI, e2, c.symm, d.symm, zOpen_eq l d z⟩

theorem step_chalIx (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (b : Nat) (I : List Nat) : StepAt E k w n (.chalIx b I) := by
  intro s s' h f f' hf h0
  have nn : 0 ≤ (wrap (funK E k n) (stF E k w) s' (.chalIx b I)).E f' := E_nonneg _ h0
  simp only [wrap, E_map] at nn ⊢
  simp only [fun3W, reduceCtorEq, false_and, if_false]
  cases e : s.1.1.chalIx b I with
  | none => simp only [fun3, e, E_run_fail]; exact nn
  | some a =>
    have e' : s'.1.1.chalIx b I = some a := by
      obtain ⟨r, e1, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨r', -, c, -, -, -, -, c1, c2, c3⟩ := h.rows e1
      unfold St3.chalIx
      rw [c, Option.map_some, c1, c2, c3]
    simp only [fun3, funW, e, e', run, E_pure]
    exact hf _ _ _ h
theorem step_key (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (b : Nat) (I : List Nat) (g : Nat) : StepAt E k w n (.key b I g) := by
  intro s s' h f f' hf h0
  have nn : 0 ≤ (wrap (funK E k n) (stF E k w) s' (.key b I g)).E f' := E_nonneg _ h0
  simp only [wrap, E_map] at nn ⊢
  simp only [fun3W, reduceCtorEq, false_and, if_false]
  cases e : s.1.1.key b I g with
  | none => simp only [fun3, e, E_run_fail]; exact nn
  | some t =>
    obtain ⟨r, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨r', φ, c, hφ, eb, eI, hr, -, c2, -⟩ := h.rows e1
    have d : firstChalIx (r.map (·.2.1)) = some g := Classical.byContradiction fun x => by rw [if_neg x] at e2; cases e2
    rw [if_pos d] at e2
    have e' : s'.1.1.key b I g = some { s'.1.1 with ret := (back I g).map (b, ·) ++ s'.1.1.ret } := by
      unfold St3.key
      rw [c, Option.bind_some, if_pos (c2.trans d)]
    simp only [fun3, funW, e, e', run, E_pure]
    cases e2
    refine hf _ _ _ { h with ret := ?_, codes := ?_ }
    · show _ ++ s'.1.1.ret = _ ++ s.1.1.ret
      rw [h.ret]
    · have := codes_key h.codes hφ hr d
      rwa [eb, eI] at this

end E2E.PF2.Bk
