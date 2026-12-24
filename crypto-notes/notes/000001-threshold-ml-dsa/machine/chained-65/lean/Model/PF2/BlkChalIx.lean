import Model.PF2.BlkAt
import Model.PF2.BlkChalIxA
/-! The calls chalIx, lock and key. -/
namespace E2E.PF2.Bk
open MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog
variable {E : Env} {k : FKey} {w : Nat → Int} {n : Nat}

theorem rows_some {I r o} (h : RowsRel I (some r) o) : ∃ r', o = some r' ∧ r.length = 2 * (nonces I).length ∧ r'.length = r.length ∧
    firstChalIx (bits r) = firstChalIx (bits r') ∧
    ∀ j x x', firstChalIx (bits r) = some j → r[j]? = some x → r'[j]? = some x' → ∀ m, m < 1280 → x.2.2 m = x'.2.2 m := by
  cases o with
  | none => exact h.elim
  | some r' =>
    refine ⟨r', rfl, h.1, ?_, h.2.2⟩
    have := congrArg List.length h.2.1
    simpa using this.symm
theorem shape_le {I : List Nat} (h : Shape I) : (nonces I).length ≤ 3 ∧ phNo I < 32 := by
  have := h.2.2.1
  exact ⟨by simp only [nonces, List.length_map, List.length_dropLast]; omega, h.2.2.2.2.1⟩
theorem mem_set_cases {α : Type} {l : List α} {u : Nat} {x y : α} (h : y ∈ l.set u x) : y = x ∨ ∃ u', u' ≠ u ∧ l[u']? = some y := by
  obtain ⟨u', e⟩ := List.mem_iff_getElem?.1 h
  by_cases c : u = u'
  · subst c
    rw [List.getElem?_set_self'] at e
    cases e' : l[u]? <;> rw [e'] at e <;> simp at e
    exact .inl e.symm
  · rw [List.getElem?_set_ne c] at e; exact .inr ⟨u', fun z => c z.symm, e⟩
theorem mem_set_of {α : Type} {l : List α} {u u' : Nat} {x y : α} (h : l[u']? = some y) (c : u' ≠ u) : y ∈ l.set u x :=
  List.mem_iff_getElem?.2 ⟨u', by rw [List.getElem?_set_ne c.symm]; exact h⟩
theorem mem_set_new {α : Type} {l : List α} {u : Nat} {x y : α} (h : l[u]? = some y) : x ∈ l.set u x :=
  List.mem_iff_getElem?.2 ⟨u, by rw [List.getElem?_set_self', h]; rfl⟩

theorem step_key (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (b : Nat) (I : List Nat) (i : Id) (j : Nat) (y : List FP) :
    StepAt E k w n (.key b I i j y) := by
  intro s s' h f f' hf h0
  have nn : 0 ≤ (wrap (funK E k n) (stF E k w) s' (.key b I i j y)).E f' := E_nonneg _ h0
  simp only [wrap, E_map] at nn ⊢
  simp only [fun3W, Q2.kg.injEq, reduceCtorEq, false_and, if_false]
  cases e : s.1.1.at b I with
  | none => simp only [fun3, e, E_run_fail]; exact nn
  | some z =>
    obtain ⟨B, φ, u⟩ := z
    obtain ⟨W, φ', e', hB, hW, hu, hu', eb, eI, pr, br⟩ := h.at e
    cases hg : φ.g with
    | none => simp only [fun3, e, hg, E_run_fail]; exact nn
    | some x =>
      obtain ⟨r, hr, hjs⟩ := pr.js x hg
      obtain ⟨r', hr', l1, l2, -, -⟩ := rows_some (hr ▸ pr.rows)
      have hφ := List.mem_of_getElem? hu
      by_cases c : i ∈ B.H ∧ j < r.length
      · have c' : i ∈ W.H ∧ j < r'.length := by rw [br.H, l2]; exact c
        simp only [fun3, funW, e, e', hg, pr.g, hr, hr', Option.getD_some, c, c', and_self, not_true_eq_false, if_false]
        by_cases d : x.js = some j
        · simp only [d, if_true, true_and, run, E_pure]
          by_cases d2 : y = (x.at i).1
          · simp only [d2, decide_true, if_true, run, E_pure]
            refine hf _ _ _ { h with ret := ?_, codes := ?_ }
            · show _ ++ s'.1.1.ret = _ ++ s.1.1.ret
              rw [h.ret]
            · have := codes_key h.codes hφ hr (hjs ▸ d)
              rwa [eb, eI] at this
          · simp only [d2, decide_false, if_false, run, E_pure, Bool.false_eq_true]
            exact hf _ _ _ h
        · have sh := shape_le (h.codes.shape φ hφ)
          rw [eI] at sh l1
          have ix := (mem_ix (n := n) (h.bat hB).1 sh.2).2 i j (by omega)
          have v := (h.v3 φ hφ x i j r[j] hg d (by rw [hr]; exact List.getElem?_eq_getElem c.2)).1
          rw [eb, eI] at v
          simp only [d, if_false, false_and, run, E_bind, E_pure, stI_test n _ _ _ ix, v, reduceCtorEq, decide_false,
            Bool.false_eq_true]
          exact hf _ _ _ h
      · simp only [fun3, e, hg, hr, Option.getD_some, c, not_false_eq_true, if_true, E_run_fail]; exact nn

theorem step_encResp (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (b : Nat) (I : List Nat) (i : Id) (j : Nat) :
    StepAt E k w n (.encResp b I i j) := by
  intro s s' h f f' hf h0
  have nn : 0 ≤ (wrap (funK E k n) (stF E k w) s' (.encResp b I i j)).E f' := E_nonneg _ h0
  simp only [wrap, E_map] at nn ⊢
  simp only [fun3W, Q2.kg.injEq, reduceCtorEq, false_and, if_false]
  cases e : s.1.1.at b I with
  | none => simp only [fun3, e, E_run_fail]; exact nn
  | some z =>
    obtain ⟨B, φ, u⟩ := z
    obtain ⟨W, φ', e', hB, hW, hu, hu', eb, eI, pr, br⟩ := h.at e
    cases hg : φ.g with
    | none => simp only [fun3, e, hg, E_run_fail]; exact nn
    | some x =>
      obtain ⟨r, hr, hjs⟩ := pr.js x hg
      obtain ⟨r', hr', l1, l2, -, zz⟩ := rows_some (hr ▸ pr.rows)
      have hφ := List.mem_of_getElem? hu
      cases hj : r[j]? with
      | none => simp only [fun3, e, hg, hr, Option.getD_some, hj, E_run_fail]; exact nn
      | some ρ =>
        have jl : j < r.length := (List.getElem?_eq_some_iff.1 hj).1
        have hj' : r'[j]? = some r'[j] := List.getElem?_eq_getElem (by omega)
        generalize r'[j] = ρ' at hj'
        by_cases c : i ∈ B.H
        · have c' : i ∈ W.H := by rw [br.H]; exact c
          simp only [fun3, funW, e, e', hg, pr.g, hr, hr', Option.getD_some, hj, hj', c, c', not_true_eq_false, if_false]
          by_cases d : x.js = some j
          · simp only [d, if_true, run, E_pure]
            rw [plain_congr x.g i j (zz j ρ ρ' (hjs ▸ d) hj hj')]
            exact hf _ _ _ h
          · have sh := shape_le (h.codes.shape φ hφ)
            rw [eI] at sh l1
            have ix := (mem_ix (n := n) (h.bat hB).1 sh.2).2 i j (by omega)
            have v := (h.v3 φ hφ x i j ρ hg d (by rw [hr]; exact hj)).2
            rw [eb, eI] at v
            simp only [d, if_false, run, E_bind, stI_encResp n _ _ ix, Pool.valsAt]
            cases hv : look s.2.1.vals (b, phNo I, some (i, j)) with
            | some l =>
              rw [hv] at v
              simp only [v, Option.map_some, run, E_pure]
              exact hf _ _ _ h
            | none =>
              rw [hv] at v
              simp only [v, Option.map_none, run, E_pure, E_map, E_bind]
              have law := xor_law 61 (plain x.g i j ρ.2.2) (by rw [plain_len]; decide) (plain_lt _ _ _ _)
                fun c => f' (.bytes c, ((s'.1.1, s'.1.2.1, ((b, phNo I, some (i, j)), c) :: s'.1.2.2.1, s'.1.2.2.2), s'.2))
              rw [plain_len] at law
              refine Rat.le_trans (E_mono _ fun l => hf _ _ _ ?_) (le_of_eq' law)
              refine { h with v1 := fun b' p' a => ?_, v2 := fun b' p' x' a => ?_, v3 := fun ψ hψ x' i' j' r0 g1 g2 g3 => ?_ }
              · have := h.v1 b' p' a
                simp only [look, Prod.mk.injEq, reduceCtorEq, and_false, if_false]; exact this
              · have := h.v2 b' p' x' a
                have ne : ((b, phNo I, some (i, j)) : Ix2) ≠ (b', p', some x') := fun q =>
                  a ⟨φ, hφ, eb.trans (Prod.mk.inj q).1, eI ▸ (Prod.mk.inj (Prod.mk.inj q).2).1, by rw [hg]; exact nofun⟩
                simp only [look, ne, if_false]; exact this
              · have := h.v3 ψ hψ x' i' j' r0 g1 g2 g3
                by_cases q : ((b, phNo I, some (i, j)) : Ix2) = (ψ.b, phNo ψ.I, some (i', j'))
                · obtain ⟨u', hu2⟩ := List.mem_iff_getElem?.1 hψ
                  have q1 : b = ψ.b := congrArg (·.1) q
                  have q2 : phNo I = phNo ψ.I := congrArg (·.2.1) q
                  have q3 : (i, j) = (i', j') := Option.some.inj (congrArg (·.2.2) q)
                  have := codes_one h.codes hu hu2 (eb.trans q1) (by rw [eI]; exact q2)
                  subst this
                  rw [hu] at hu2; cases hu2; cases q3
                  rw [hg] at g1; cases g1
                  rw [hr, Option.getD_some, hj] at g3; cases g3
                  simp only [look, q, if_true, Option.map_some, and_true]
                  exact this.1
                · simp only [look, q, if_false]; exact this
        · simp only [fun3, e, hg, hr, Option.getD_some, hj, c, not_false_eq_true, if_true, E_run_fail]; exact nn

/-- The relation after a call chalIx. -/
theorem Rel.chalIx {s : S3 × (PSt × Tb)} {s' : SW × Lighter.StS} (h : Rel E k w n s s') {u : Nat} {φ φ' : P3} {r} (hu : s.1.1.phs[u]? = some φ)
    (hu' : s'.1.1.phs[u]? = some φ') (hg : φ.g = none) (hr : φ.rows = some r) (x : Gt) (hx : x.js = firstChalIx (bits r)) (t : PSt)
    (l50 : ∀ e ∈ t.ov, e.1.length = 52) (keep : ∀ y : Ix2, (∀ i j, x.js = some j → y ≠ (φ.b, phNo φ.I, some (i, j))) →
      look t.vals y = look s.2.1.vals y ∧ look t.opened y = look s.2.1.opened y) :
    Rel E k w n (({ s.1.1 with phs := s.1.1.phs.set u { φ with g := some x } }, s.1.2), (t, s.2.2))
      (({ s'.1.1 with phs := s'.1.1.phs.set u { φ' with g := some x } }, t.ov, s'.1.2.2), s'.2) := by
  have cs := codes_set h.codes hu (some x)
  have pr := h.phs u φ φ' hu hu'
  have none2 : ¬ ∃ ψ ∈ s.1.1.phs, ψ.b = φ.b ∧ phNo ψ.I = phNo φ.I ∧ ψ.g ≠ none := fun ⟨ψ, hψ, a, b, c⟩ => by
    obtain ⟨u', e⟩ := List.mem_iff_getElem?.1 hψ
    have := codes_one h.codes e hu a b
    subst this; rw [hu] at e; cases e; exact c hg
  refine { h with
    ov := rfl, len52 := l50, np := ?_, phs := fun v ψ ψ' a b => ?_, inb := fun ψ a => ?_, codes := cs.1, phases := ?_, non := fun b B hB a ha => ?_
    v1 := fun b p a => ?_, v2 := fun b p y a => ?_, v3 := fun ψ hψ x' i j r0 g1 g2 g3 => ?_ }
  · simp only [List.length_set]; exact h.np
  · by_cases c : u = v
    · subst c
      simp only [List.getElem?_set_self', hu, hu', Option.map_eq_map, Option.map_some, Function.const, Option.some.injEq] at a b
      subst a b
      exact ⟨pr.b, pr.I, pr.ts, rfl, pr.rows, fun y e => ⟨r, hr, by cases e; exact hx⟩⟩
    · simp only [List.getElem?_set_ne c] at a b; exact h.phs v ψ ψ' a b
  · rcases mem_set_cases a with rfl | ⟨u', _, e⟩
    · exact h.inb φ (List.mem_of_getElem? hu)
    · exact h.inb ψ (List.mem_of_getElem? e)
  · simp only [List.length_set]; exact h.phases
  · have := h.non b B hB a ha
    simp only [cs.2]; exact this
  · have := keep (b, p, none) fun _ _ _ q => nomatch congrArg (·.2.2) q
    rw [this.1, this.2]
    refine h.v1 b p fun ⟨ψ, hψ, c⟩ => a ?_
    obtain ⟨u', e⟩ := List.mem_iff_getElem?.1 hψ
    by_cases d : u' = u
    · subst d; rw [hu] at e; cases e; exact ⟨_, mem_set_new hu, c⟩
    · exact ⟨ψ, mem_set_of e d, c⟩
  · have := keep (b, p, some y) fun _ _ _ q => a ⟨_, mem_set_new hu, (congrArg (·.1) q).symm, (congrArg (·.2.1) q).symm, nofun⟩
    rw [this.1, this.2]
    refine h.v2 b p y fun ⟨ψ, hψ, c⟩ => a ?_
    obtain ⟨u', e⟩ := List.mem_iff_getElem?.1 hψ
    by_cases d : u' = u
    · subst d; rw [hu] at e; cases e; exact absurd hg c.2.2
    · exact ⟨ψ, mem_set_of e d, c⟩
  · rcases mem_set_cases hψ with rfl | ⟨u', d, e⟩
    · cases g1
      have := keep (φ.b, phNo φ.I, some (i, j)) fun _ _ a q => g2 (by cases q; exact a)
      have o := h.v2 φ.b (phNo φ.I) (i, j) none2
      show look t.opened _ = none ∧ look s'.1.2.2.1 _ = (look t.vals _).map _
      rw [this.1, this.2, o.1, o.2.1, o.2.2]; exact ⟨rfl, rfl⟩
    · have := keep (ψ.b, phNo ψ.I, some (i, j)) fun _ _ _ q =>
        d (codes_one h.codes e hu (congrArg (·.1) q) (congrArg (·.2.1) q))
      show look t.opened _ = none ∧ look s'.1.2.2.1 _ = (look t.vals _).map _
      rw [this.1, this.2]
      exact h.v3 ψ (List.mem_of_getElem? e) x' i j r0 g1 g2 g3

theorem step_chalIx (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (b : Nat) (I : List Nat) (g : ChalIxIn) :
    StepAt E k w n (.chalIx b I g) := by
  intro s s' h f f' hf h0
  have nn : 0 ≤ (wrap (funK E k n) (stF E k w) s' (.chalIx b I g)).E f' := E_nonneg _ h0
  simp only [wrap, E_map] at nn ⊢
  simp only [fun3W, Q2.kg.injEq, reduceCtorEq, false_and, if_false]
  cases e : s.1.1.at b I with
  | none => simp only [fun3, e, E_run_fail]; exact nn
  | some z =>
    obtain ⟨B, φ, u⟩ := z
    obtain ⟨W, φ', e', hB, hW, hu, hu', eb, eI, pr, br⟩ := h.at e
    cases hr : φ.rows with
    | none => simp only [fun3, e, hr, E_run_fail]; exact nn
    | some r =>
      obtain ⟨r', hr', l1, l2, fo, -⟩ := rows_some (hr ▸ pr.rows)
      have hφ := List.mem_of_getElem? hu
      by_cases c : φ.g = none ∧ g.Ok B.H
      · have fo' : firstChalIx (r'.map (·.2.1)) = firstChalIx (bits r) := fo.symm
        have fo2 : firstChalIx (r.map (·.2.1)) = firstChalIx (bits r) := rfl
        simp only [fun3, funW, e, e', hr, hr', pr.g, br.H, c, and_self, not_true_eq_false, if_false, fo', fo2, E_run_bind, run, E_bind, E_pure]
        cases hj : firstChalIx (bits r) with
        | none =>
          simp only [run, E_pure, Option.isSome_none, Bool.false_eq_true, if_false, drawKeys, List.reverse_nil, List.flatMap_nil,
            List.nil_append]
          refine E_mono _ fun a => hf _ _ _ ?_
          have := h.chalIx hu hu' c.1 hr ⟨g, none, []⟩ hj.symm s.2.1 h.len52 fun _ _ => ⟨rfl, rfl⟩
          rw [← h.ov] at this
          rw [hr, hr'] at this
          exact this
        | some j =>
          have sh := shape_le (h.codes.shape φ hφ)
          rw [eI] at sh l1
          have jl : j < 6 := List.mem_range.1 (List.mem_of_find?_eq_some hj)
          have none2 : ¬ ∃ ψ ∈ s.1.1.phs, ψ.b = b ∧ phNo ψ.I = phNo I ∧ ψ.g ≠ none := fun ⟨ψ, hψ, a1, a2, a3⟩ => by
            obtain ⟨u', e2⟩ := List.mem_iff_getElem?.1 hψ
            have := codes_one h.codes e2 hu (a1.trans eb.symm) (by rw [eI]; exact a2)
            rw [this, hu] at e2; cases e2; exact a3 c.1
          rw [show s.2 = (s.2.1, s.2.2) from rfl, run_openAll n b (phNo I) j B.H br.nodup (fun i => (mem_ix (h.bat hB).1 sh.2).2 i j jl) s.2.1 s.2.2
            fun i _ => ⟨(h.v2 b _ (i, j) none2).1, (h.v2 b _ (i, j) none2).2.1⟩]
          simp only [Option.isSome_some, if_true]
          refine E_mono_supp fun ks hk => E_mono _ fun a => hf _ _ _ ?_
          have := h.chalIx hu hu' c.1 hr ⟨g, some j, ks⟩ hj.symm (ks.foldl (put b (phNo I) j) s.2.1) (fun e he => by
            rw [put_ov] at he
            exact (List.mem_append.1 he).elim (put_len (keys_len hk) e) (h.len52 e))
            fun y hy => put_keep _ _ _ _ _ y fun x _ => by have := hy x.1 j rfl; rwa [eb, eI] at this
          rw [put_ov, ← h.ov, hr, hr'] at this
          exact this
      · simp only [fun3, e, hr, c, not_false_eq_true, if_true, E_run_fail]; exact nn

end E2E.PF2.Bk
