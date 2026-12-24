import Model.AW.EnB
/-! Launch and test. -/
namespace E2E.AW.En
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog PF2 PW
attribute [local irreducible] unifT tab batchDraw form FKey.kr wsOf pickSeed muProg
variable {N : Nat} {E : Env} {k : FKey} {n : Nat} {u : Us N} {lt : Lt N} {τ ρ : Tb} {s : SE} {r : StS}

theorem at_get {h : StH} {b I φ v} (e : h.at b I = some (φ, v)) : h.phs[v]? = some φ ∧ φ.b = b ∧ φ.I = I := by
  have p := List.find?_some e
  simp only [decide_eq_true_eq] at p
  exact ⟨List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some e), p⟩
theorem find_set {α : Type} (p : α → Bool) {y z : α} (h : p z = p y) : ∀ (l : List α) (o v : Nat), l[v]? = some y →
    ((l.set v z).zipIdx o).find? (fun x => p x.1) = ((l.zipIdx o).find? fun x => p x.1).map fun x => if x.2 = o + v then (z, o + v) else x
  | a :: l, o, 0, e => by
    cases e
    simp only [List.set_cons_zero, List.zipIdx_cons, List.find?_cons, h]
    split
    · simp
    · cases q : (l.zipIdx (o + 1)).find? fun x => p x.1 with
      | none => rfl
      | some x => have := List.le_snd_of_mem_zipIdx (List.mem_of_find?_eq_some q); rw [Option.map_some, if_neg (by omega)]
  | a :: l, o, v + 1, e => by
    simp only [List.set_cons_succ, List.zipIdx_cons, List.find?_cons]
    split
    · simp
    · rw [find_set p h l (o + 1) v e, Nat.add_assoc, Nat.add_comm 1]
theorem at_set {h : StH} {v φ} (e : h.phs[v]? = some φ) (y b I) : StH.at { h with phs := h.phs.set v { φ with y := y } } b I =
    (h.at b I).map fun x => if x.2 = v then ({ φ with y := y }, v) else x := by
  have := find_set (fun x : PhH => decide (x.b = b ∧ x.I = I)) (y := φ) (z := { φ with y := y }) rfl h.phs 0 v e
  simp only [Nat.zero_add] at this
  exact this
theorem at_add (h : StH) (φ : PhH) (l b I) : StH.at { h with phs := h.phs ++ [φ], msgs := l } b I =
    (h.at b I).or (if φ.b = b ∧ φ.I = I then some (φ, h.phs.length) else none) := by
  simp only [StH.at, List.zipIdx_append, List.find?_append, List.zipIdx_cons, List.zipIdx_nil, List.find?_cons, Nat.zero_add]
  by_cases c : φ.b = b ∧ φ.I = I <;> simp [c]
theorem look_add {X Z : Type} [DecidableEq X] (a : Table X Z) (e : X × Z) (x) : look (a ++ [e]) x = (look a x).or (if e.1 = x then some e.2 else none) := by
  induction a with
  | nil => rfl
  | cons d a ih => simp only [List.cons_append, look]; split <;> simp [ih]
/-- The guards of a job. -/
def Can (k : FKey) (u : Us N) (r : StS) (b : Nat) (i : Id) (c : Cx) (sh : Nat → Fq) : Prop :=
  cx k u r b = some c ∧ r.h.kr.e = some sh ∧ i ∈ c.B.H ∧ i ∉ r.C c.m
theorem job_left (b i w) (f : (AS × StS) × Tb → Rat) : ((funS E k n u lt (lift lt r) (.job b i w)).run lz τ).E f = 0 ∨ ∃ c sh, Can k u r b i c sh ∧
    ((funS E k n u lt (lift lt r) (.job b i w)).run lz τ).E f = ((work E k sh (lift lt r).h b (onT c.B (ltAt lt b)) c.W i w).run lz τ).E
      fun x => f ((.a x.1.1, { lift lt r with h := x.1.2 }), x.2) := by
  simp only [funS, funG, lift_get, show (lift lt r).rd = r.rd from rfl, show (lift lt r).h.kr = r.h.kr from rfl]
  cases hB : r.h.bats[b]? with
  | none => exact .inl (E_run_fail ..)
  | some B =>
  cases hx : r.rd b with
  | none => exact .inl (E_run_fail ..)
  | some x =>
  cases hs : r.h.kr.e with
  | none => exact .inl (E_run_fail ..)
  | some sh =>
  simp only [Option.map_some]
  split
  · next q => exact .inr ⟨⟨B, x.1, x.2.1, x.2.2, _⟩, sh, ⟨cx_some.2 ⟨hB, hx, rfl⟩, hs, q⟩, by simp only [E_run_map]; rfl⟩
  · exact .inl (E_run_fail ..)
theorem job_right {b i c sh} (h : Can k u r b i c sh) (w) (g : (AS × StS) × Tb → Rat) : ((funL E k n u r (.job b i w)).run lz ρ).E g =
    ((workL E k sh r.h b c.B c.W (r.C c.m) i w).run lz ρ).E fun x => g ((x.1.1, { r with h := x.1.2 }), x.2) := by
  obtain ⟨a, p, q⟩ := cx_some.1 h.1
  simp only [funL, funG, a, p, h.2.1, if_pos h.2.2, E_run_map, q]
theorem step_psi (b i I M) : StepAt E k n u lt (.job b i (.psi I M)) := fun τ s r ρ h f g c => by
  rcases job_left (τ := τ) (r := r) b i (.psi I M) f with e | ⟨x, sh, q, e⟩ <;> rw [e]
  · exact rv_nonneg c.nn _
  simp only [eta]; rw [rv_down, job_right q]
  simp only [workL, work, E_run_map, rv_ret, show (lift lt r).h.at = r.h.at from rfl]
  cases a : r.h.at b I with
  | some y =>
    have p := at_get a
    dsimp only; split
    · rw [form_onT _ _ _ _ _ rfl (p.2.2 ▸ (h.shape _ (List.mem_of_getElem? p.1)).2.2.2.2.1)]
      simp only [run, E_pure]; exact c.le _ _ _ _ _ h
    · simp only [E_run_fail]; exact Rat.le_refl
  | none =>
    dsimp only; split
    · rw [E_run_fail]; exact E_nonneg _ fun _ => c.nn _
    · next p =>
      rw [if_neg (show ¬ ¬ (_ ∧ _ ∧ (∀ φ ∈ r.h.phs, _) ∧ ∀ c ∈ _, _ → (b, c) ∈ r.h.ret) from p), 
        form_onT (w := .psi I M) _ _ _ _ _ rfl (Classical.not_not.1 p).1.2.2.2.2.1]
      simp only [run, E_pure]
      refine c.le _ _ _ _ _ ⟨h.off, h.on, h.bats, h.rd, h.ok, h.w, h.C, fun φ m => ?_, fun b' I' z => h.new b' I' ?_, fun b' I' φ v cs z y => ?_, h.shut, h.f1⟩
      · exact (List.mem_append.1 m).elim (h.shape φ) fun m => by rw [List.mem_singleton.1 m]; exact (Classical.not_not.1 p).1
      · dsimp only at z; rw [at_add] at z
        cases w : r.h.at b' I' with
        | none => rfl
        | some v => rw [w] at z; exact z
      · dsimp only at z; rw [at_add] at z
        cases w : r.h.at b' I' with
        | none => rw [w, Option.none_or] at z; split at z <;> cases z; cases y
        | some v => rw [w] at z; exact h.dat b' I' φ _ cs (w.trans z) y
theorem Rel.test (h : Rel E k u lt τ s r ρ) {b I φ v c sh o cs} (a : r.h.at b I = some (φ, v)) (e : cx k u r b = some c) (hs : r.h.kr.e = some sh)
    (p : Ran ρ o (c.pick E k sh φ.M I)) (q : (o.mapM id).map flatP = some cs) :
    Rel E k u lt τ { s with dat := s.dat ++ [((b, I), c.data k I cs)] } { r with h := { r.h with phs := r.h.phs.set v { φ with y := some cs } } } ρ := by
  have g := at_get a
  have d : ∀ x y, look s.dat x = some y → look (s.dat ++ [((b, I), c.data k I cs)]) x = some y := fun x y z => by rw [look_add, z]; rfl
  have t := h.tabs (τ' := τ) (s' := { s with dat := s.dat ++ [((b, I), c.data k I cs)] })
    (r' := { r with h := { r.h with phs := r.h.phs.set v { φ with y := some cs } } }) (fun _ _ => rfl) (fun _ _ => id) d h.rd
  have same : ∀ {b' I' x}, r.h.at b' I' = some x → x.2 = v → b' = b ∧ I' = I := fun {_ _ x} z l => by
    obtain ⟨ψ, w⟩ := x; cases l
    have := at_get z; cases g.1.symm.trans this.1; exact ⟨this.2.1.symm.trans g.2.1, this.2.2.symm.trans g.2.2⟩
  refine ⟨h.off, t.1, h.bats, h.rd, h.ok, h.w, h.C, fun ψ m => ?_, fun b' I' z => ?_, fun b' I' ψ w cs' z y => ?_, t.2, h.f1⟩
  · exact (List.mem_or_eq_of_mem_set m).elim (h.shape ψ) fun m => by rw [m]; exact h.shape φ (List.mem_of_getElem? g.1)
  · dsimp only at z ⊢; rw [at_set g.1] at z
    have ne : (b, I) ≠ (b', I') := fun w => by cases w; rw [a] at z; simp at z
    rw [look_add, if_neg ne, h.new b' I' ?_]; rfl
    cases w : r.h.at b' I' with
    | none => rfl
    | some x => rw [w, Option.map_some, if_neg fun y => ne (by obtain ⟨rfl, rfl⟩ := same w y; rfl)] at z; exact z
  · dsimp only at z ⊢; rw [at_set g.1] at z
    obtain ⟨x, z1, z2⟩ := Option.map_eq_some_iff.1 z
    split at z2
    · next l =>
      obtain ⟨rfl, rfl⟩ := same z1 l
      cases z2; cases y
      refine ⟨c, sh, o, e, ?_, hs, p, q⟩
      cases y0 : φ.y with
      | none => rw [look_add, h.new _ _ (by rw [a]; exact y0), if_pos rfl]; rfl
      | some cs0 =>
        obtain ⟨c0, sh0, o0, d1, d2, d3, d4, d5⟩ := h.dat _ _ φ v cs0 a y0
        cases e.symm.trans d1; cases hs.symm.trans d3; cases (plain_pick ..).uniq p d4; cases q.symm.trans d5
        exact d _ _ d2
    · subst z2
      obtain ⟨c0, sh0, o0, d1, d2, d3⟩ := h.dat b' I' ψ w cs' z1 y
      exact ⟨c0, sh0, o0, d1, d _ _ d2, d3⟩
theorem rows_low {V : Views} {B : HBat} (ok : V.Ok B) (st I cs) : (What.v st I (V.rows I cs)).low := fun x m => by
  refine ⟨?_, Nat.lt_trans (Al.side_lt ok I cs _ (List.mem_map_of_mem m)) (by decide)⟩
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 m
  exact PB.Alg.getD_lt (fun a q => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 q; omega) (by decide) _
theorem step_test (b i I cs) : StepAt E k n u lt (.job b i (.test I cs)) := fun τ s r ρ h f g c => by
  rcases job_left (τ := τ) (r := r) b i (.test I cs) f with e | ⟨x, sh, q, e⟩ <;> rw [e]
  · exact rv_nonneg c.nn _
  simp only [eta]; rw [rv_down, job_right q]
  simp only [workL, work, E_run_map, show (lift lt r).h.at = r.h.at from rfl]
  cases a : r.h.at b I with
  | none => simp only [E_run_fail]; exact Rat.le_refl
  | some y =>
    obtain ⟨φ, v⟩ := y
    have kn : x.W.kn = x.V.kn := by rw [(cx_some.1 q.1).2.2]; rfl
    have key := fun F G => off_le (plain_pick E k x sh φ.M I).off (f := F) (g := G) (τ := τ) (ρ := ρ)
    simp only [Cx.pick, E_run_bind, kn] at key ⊢
    refine key _ _ (fun z => E_le_const _ (by decide) fun _ _ => c.one _) h.off fun o τ' ρ' e1 e2 e3 e4 => ?_
    dsimp only; split
    · simp only [E_run_fail]; exact Rat.le_refl
    · next p =>
      have t := (h.ext e1 e3 e4).test a q.1 q.2.1 e2 (Classical.not_not.1 p)
      simp only [run, E_pure]
      rw [rv_down, job_right (r := { r with h := { r.h with phs := r.h.phs.set v { φ with y := some cs } } }) q, form_onT _ _ _ _ _ rfl
        (rows_low (h.vok q.1).2.1 _ _ _)]
      simp only [workL, at_set (at_get a).1, a, Option.map_some, if_true, Option.bind_some, run, E_pure, rv_ret]
      exact c.le _ _ _ _ _ t

end E2E.AW.En
