import Model.PF2.BlkAt
namespace E2E.PF2.Bk
open MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog
variable (E : Env) (k : FKey) (w : Nat → Int) (n : Nat)

theorem lazy_facts {τ : Tb} {x : Bytes} {r : Y × Tb} (h : (lazy (univ Y) τ x).Supp r) : look r.2 x = some r.1 ∧ Lighter.Ext τ r.2 := by
  cases e : look τ x with
  | some v => simp only [lazy, e] at h; rw [supp_pure h]; exact ⟨e, fun _ _ hz => hz⟩
  | none =>
    simp only [lazy, e] at h
    obtain ⟨v, _, rfl⟩ := supp_map h
    refine ⟨by simp [look], fun z y hz => ?_⟩
    have : x ≠ z := fun t => by rw [t, hz] at e; cases e
    simp only [look, this, if_false]; exact hz
theorem step_hash (x : Bytes) : StepAt E k w n (.hash x) := fun s s' h f f' hf _ => by
  simp only [wrap, E_map]
  simp only [fun3W, Q2.kg.injEq, reduceCtorEq, false_and, if_false]
  simp only [fun3, funW, askH, liftP, E_run_map, run, E_bind, stI_hash, h.ov]
  cases look s.2.1.ov x with
  | some y => simp only [run, E_pure]; exact hf _ _ _ h
  | none =>
    simp only [E_run_map, run_upH, run, E_bind, E_pure, h.tbl]
    exact E_mono_supp fun r hr => hf _ _ _ { h with tbl := rfl, listed := h.listed.ext (fun _ x => x) (lazy_facts hr).2 }
theorem encV_val {V : List (List Int)} (h : TieOk (.tie V)) (l m : Nat) : ((((encV V l m).val % 16 : Nat) : Int) - 8) = (V.getD l []).getD m 0 := by
  have r : -8 ≤ (V.getD l []).getD m 0 ∧ (V.getD l []).getD m 0 ≤ 7 := by
    simp only [List.getD_eq_getElem?_getD]
    cases a : V[l]? with
    | none => simp
    | some x =>
      cases b : x[m]? with
      | none => simp [b]
      | some y => simpa [b] using (h.2 x (List.mem_of_getElem? a)).2 y (List.mem_of_getElem? b)
  show ((((_ % 256 : Nat) % 16 : Nat) : Int) - 8) = _
  omega
theorem stF_key (σ : Lighter.StS) (h : σ.low.stage = 0) (g) : (stF E k w σ (.base .key)).E g =
    g (.base (.key k.sd (fun _ => 0) fun n => if n < 2816 then k.s n - w n else 0), { σ with low := { σ.low with stage := 1 } }) := by
  simp only [stF, Lighter.Layer.stepS, Lighter.Layer.step, E_map, E_pure, h, if_true]; rfl
theorem stF_conv (σ : Lighter.StS) (h : σ.low.stage = 1) {V} (hV : TieOk (.tie V)) (g) : (stF E k w σ (.base (.convert (encV V)))).E g =
    g (.base (.ints fun l => if l < 49 then Sig.sumTo 2816 (fun n => (V.getD l []).getD n 0 * k.s n) + w (2816 + l) else 0),
      { σ with low := { σ.low with stage := 2 } }) := by
  simp only [stF, Lighter.Layer.stepS, Lighter.Layer.step, E_map, E_pure, h, if_true, encV_val hV]; rfl
theorem step_kg (q : KQ) : StepAt E k w n (.kg q) := fun s s' h f f' hf h0 => by
  have nn : 0 ≤ (wrap (funK E k n) (stF E k w) s' (.kg q)).E f' := E_nonneg _ h0
  simp only [wrap, E_map] at nn ⊢
  cases q with
  | first =>
    cases e : s.1.2.1.w with
    | none =>
      obtain ⟨a, b, c⟩ := h.kr.none e
      simp only [fun3W, e, and_self, if_true, funW, a, Option.isSome_none, Bool.false_eq_true, if_false, run, E_bind, E_pure, stF_key E k w _ c]
      exact hf _ _ _ { h with kr := ⟨h.kr.e, h.kr.tied, nofun, fun x hx => ⟨(Option.some.inj hx).symm, rfl, fun _ => rfl⟩⟩ }
    | some x =>
      simp only [fun3W, e, reduceCtorEq, and_false, if_false, fun3, FKey.kr, Option.isSome_some, if_true, run, E_bind, E_zero_dist]; exact nn
  | shift x =>
    simp only [fun3W, Q2.kg.injEq, reduceCtorEq, false_and, if_false]
    by_cases c : s.1.2.1.w.isSome ∧ s.1.2.1.e.isNone
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 c.1
      have c' : s'.1.2.2.2.w.isSome ∧ s'.1.2.2.2.e.isNone := ⟨(h.kr.some y hy).2.1, by rw [h.kr.e]; exact c.2⟩
      simp only [fun3, FKey.kr, funW, c, c', and_self, if_true, run, E_bind, E_pure]
      refine hf _ _ _ { h with kr := ⟨rfl, h.kr.tied, h.kr.none, h.kr.some⟩, listed := fun μ hμ => ?_ }
      obtain ⟨_, a, _⟩ := h.listed μ hμ
      rw [a] at c; exact absurd c.2 (by simp)
    · simp only [fun3, FKey.kr, c, if_false, run, E_bind, E_zero_dist]; exact nn
  | tie V =>
    simp only [fun3W, Q2.kg.injEq, reduceCtorEq, false_and, if_false]
    cases e : s.1.2.1.w with
    | none => simp only [fun3, FKey.kr, e, run, E_bind, E_zero_dist]; exact nn
    | some x =>
      obtain ⟨rfl, a, b⟩ := h.kr.some x e
      by_cases c : s.1.2.1.tied ∨ ¬ TieOk (.tie V)
      · simp only [fun3, FKey.kr, e, c, if_true, run, E_bind, E_zero_dist]; exact nn
      · have c1 : s.1.2.1.tied = false := by cases t : s.1.2.1.tied; rfl; exact absurd (.inl t) c
        have c2 : TieOk (.tie V) := Classical.byContradiction fun t => c (.inr t)
        have c' : ¬ (s'.1.2.2.2.w.isNone ∨ s'.1.2.2.2.tied ∨ ¬ TieOk (.tie V)) := by
          rw [h.kr.tied, c1]; cases t : s'.1.2.2.2.w with
          | none => rw [t] at a; cases a
          | some _ => simp [c2]
        simp only [fun3, FKey.kr, e, c, if_false, funW, c', run, E_bind, E_pure, stF_conv E k x _ (b c1) c2]
        exact hf _ _ _ { h with kr := ⟨h.kr.e, rfl, nofun, fun y hy => ⟨(Option.some.inj hy).symm, a, nofun⟩⟩ }
theorem step_test (b : Nat) (I : List Nat) : StepAt E k w n (.test b I) := fun s s' h f f' hf h0 => by
  simp only [wrap, E_map]
  simp only [fun3W, Q2.kg.injEq, reduceCtorEq, false_and, if_false]
  simp only [fun3]
  cases e : s.1.1.at b I with
  | none => simp only [E_run_fail]; exact E_nonneg _ fun _ => h0 _
  | some x =>
    obtain ⟨B, φ, u⟩ := x
    obtain ⟨W, φ', e', -, -, -, -, -, -, r, -⟩ := h.at e
    have r := r.rows
    cases e1 : φ.rows with
    | none => simp only [e1, E_run_fail]; exact E_nonneg _ fun _ => h0 _
    | some l =>
      cases e2 : φ'.rows with
      | none => rw [e1, e2] at r; exact r.elim
      | some l' =>
        rw [e1, e2] at r
        simp only [e1, funW, e', e2, run, E_pure, E_map, r.2.1]; exact hf _ _ _ h

theorem rel_init : Rel E k w n ((({} : St3 HBat), {}, []), ({}, [])) (sW0, ⟨⟨[], [], 0, []⟩, 0, fun _ => none, []⟩) where
  ov := rfl
  len52 := fun _ h => nomatch h
  tbl := rfl
  kr := ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, nofun⟩
  listed := fun _ h => nomatch h
  ret := rfl
  nb := rfl
  bats := fun _ _ _ h => nomatch h
  cap := Nat.zero_le _
  np := rfl
  phs := fun _ _ _ h => nomatch h
  inb := fun _ h => nomatch h
  codes := ⟨fun _ h => (nomatch h), fun _ _ _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => nomatch h⟩
  low := rfl
  blocks := rfl
  phases := rfl
  non := fun _ _ h => nomatch h
  v1 := fun _ _ _ => ⟨rfl, rfl⟩
  v2 := fun _ _ _ _ => ⟨rfl, rfl, rfl⟩
  v3 := fun _ h => nomatch h

end E2E.PF2.Bk
