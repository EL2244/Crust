import Sylvanite.Proof.Math.Final.WorldIdeal
/-! The steps between the worlds in an average model. -/
open ENNReal
namespace Sylvanite.Final
open Model Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type}
namespace Scheme
variable {S : Scheme Q R Leak} {L : S.Last} {X : S.ClientSim} {M : Model Q R} {α : Type}
  {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok) {u : ℕ} {A : M.Adv Srv (Srv.Ans Leak) α}
include hM

omit hM in
theorem bind_guard {K β γ : Type} {p : PMF K} {D : K → Prop} [DecidablePred D] {f : K → PMF β}
    {g : K → PMF γ} {E : β → Prop} {E' : γ → Prop} (h : ∀ k, D k → Pr (f k) E ≤ Pr (g k) E') :
    Pr (p.bind f) E ≤ Pr (p.bind fun k => if D k then (g k).map some else PMF.pure none)
      (fun o => ∃ a, o = some a ∧ E' a) + Pr p fun k => ¬ D k := by
  classical
  rw [pr_bind_ex, pr_bind_ex, pr_eq_ex p, ← ex_add]
  refine ex_mono _ fun k _ => ?_
  by_cases d : D k
  · simpa [d, Pr_map] using h k d
  · simp only [d, not_false_eq_true, if_true]; exact (Pr_le_one _ _).trans le_add_self

omit hM in
theorem pr_map_some {β γ : Type} (p : PMF (Option γ)) (f : γ → β) (E : Option β → Prop) :
    Pr p (fun o => ∃ a, o = some a ∧ E (some (f a))) ≤ Pr (p.map (Option.map f)) E := by
  rw [Pr_map]; exact Pr_mono _ (by rintro _ - ⟨a, rfl, h⟩; exact h)

omit hM in
theorem outcome_fst (m w) : (S.outcome L X m w u A).map (Option.map Prod.fst) =
    (M.run (S.guarded L X u (S.ahead m w) A)).map (Option.map Prod.fst) := by
  rw [outcome, PMF.map_comp]; congr 1; funext o; cases o <;> rfl

/-- From late keys to a guarded world: if, for distinct drawn keys, `E` with owned keys is at most `E'` under `cfg`,
then `E` in the late world is at most `E'` in the guarded world plus `clashAdv`. -/
theorem late_le {m : Mode} {cfg : List S.Drawn → S.Cfg} (hA : Calls A Srv.wKey u)
    {E E' : α × S.World X → Prop}
    (h : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ) all, S.Distinct all →
      Pr (under e t H (S.world L X (S.own m all) A)) E ≤ Pr (under e t H (S.world L X (cfg all) A)) E') :
    Pr (M.run (S.world L X (S.late L m) A)) E ≤ Pr (M.run (S.guarded L X u cfg A))
      (fun o => ∃ a, o = some a ∧ E' a) + S.clashAdv L M u := by
  rw [← add_zero (_ + _)]
  refine hM.pr_le_add fun H hH τ e t => ?_
  rw [add_zero, at_run_hon]
  refine (congrArg (Pr · _) (at_late_own e t m hA)).trans_le (le_trans ?_
    (add_le_add (congrArg (Pr · _) (at_guard e t u _)).ge le_rfl))
  classical
  exact bind_guard fun all hd => h H hH τ e t all hd

theorem real_early (hL : ∀ H, ok H → S.LastLaws L H) (hA : Calls A Srv.wKey u) (w : Bool) :
    Close (S.clashAdv L M u) ((M.run (Prod.fst <$> S.world L X (S.late L .real) A)).map some)
      ((S.outcome L X .real w u A).map (Option.map Prod.fst)) := Close.of_le fun E => by
  rw [outcome_fst, run_map', Pr_map, Pr_map]
  refine (late_le hM hA (cfg := S.ahead .real w) (E' := fun o => E (some o.1))
    fun H hH τ e t all _ => ?_).trans (add_le_add (pr_map_some _ _ _) le_rfl)
  simpa using (at_own_real e t all A (hL H hH) w).pr_le fun a b h ha => h.1 ▸ ha

theorem lim_inf_early (hA : Calls A Srv.wKey u) :
    Close (S.clashAdv L M u + S.refusedAdv L X .inf false u A)
      ((M.run (Prod.fst <$> S.world L X (S.late L .lim) A)).map some)
      ((S.outcome L X .inf false u A).map (Option.map Prod.fst)) := Close.of_le fun E => by
  rw [outcome_fst, run_map', Pr_map, Pr_map]
  refine (late_le hM hA (cfg := S.ahead .inf false) (E' := fun o => E (some o.1) ∨ o.2.fn.refused)
    fun H hH τ e t all hd => ?_).trans ?_
  · simpa using ((at_own_lim e t all A hd).pr_le (E' := fun o => E (some o.1) ∨ o.2.fn.refused)
      fun a b h ha => h.symm.imp_left fun h => h ▸ ha).trans (add_le_add
      ((at_inf_lim e t all A (.inr rfl) (.inl rfl)).pr_le fun a b h ha =>
        h.elim .inr fun h => ha.imp (h.1 ▸ ·) (h.2 ▸ ·)) le_rfl)
  · rw [add_comm (S.clashAdv L M u), ← add_assoc]
    refine add_le_add (le_trans (Pr_mono _ ?_) ((Pr_or _ _ _).trans
      (add_le_add (pr_map_some _ _ E) le_rfl))) le_rfl
    rintro _ - ⟨a, rfl, h | h⟩
    exacts [.inl ⟨a, rfl, h⟩, .inr ⟨a, rfl, h⟩]

theorem refused_le {m m' : Mode} (hm : m = .inf ∨ m = .lim) (hm' : m' = .inf ∨ m' = .lim) :
    S.refusedAdv L X m false u A ≤ S.refusedAdv L X m' false u A := by
  rw [← add_zero (S.refusedAdv L X m' false u A)]
  refine hM.pr_le fun H _ τ e t =>
    (guarded_lift e t fun all _ => at_inf_lim e t all A hm hm').pr_le ?_
  rintro _ _ (h | _) ⟨a, e, ha⟩ <;> cases e
  exact ⟨_, rfl, h.elim id fun h => h.2 ▸ ha⟩

theorem refused_inf_lim : S.refusedAdv L X .inf false u A = S.refusedAdv L X .lim false u A :=
  le_antisymm (refused_le hM (.inl rfl) (.inr rfl)) (refused_le hM (.inr rfl) (.inl rfl))

theorem outcome_watch {m : Mode} (hm : m ≠ .out) (w w' : Bool) :
    S.outcome L X m w u A = S.outcome L X m w' u A := by
  rw [outcome, outcome, ← run_map', ← run_map']
  refine hM.run_eq fun H _ τ e t => ?_
  refine (run_map' (M := M.at H e t) ..).trans (Eq.trans (close_zero ?_)
    (run_map' (M := M.at H e t) ..).symm)
  refine (guarded_lift e t fun all _ => at_watch e t all A hm w w').close ?_
  rintro _ _ (h | _)
  exacts [by simp [h.1, h.2.2], rfl]

omit hM in
theorem refusedAdv_eq (m w) : S.refusedAdv L X m w u A =
    Pr (S.outcome L X m w u A) fun o => ∃ a, o = some a ∧ a.2 := by
  rw [outcome, Pr_map, refusedAdv]; congr 1; funext o; cases o <;> simp

theorem refused_watch {m : Mode} (hm : m ≠ .out) (w w' : Bool) :
    S.refusedAdv L X m w u A = S.refusedAdv L X m w' u A := by
  rw [refusedAdv_eq, refusedAdv_eq, outcome_watch hM hm w w']

theorem refused_lim_le : S.refusedAdv L X .lim true u A ≤
    S.refusedAdv L X .out true u A + S.fpAdv L X .lim u A := by
  rw [← add_zero (_ + _)]
  refine hM.pr_le_add fun H _ τ e t => ?_
  have := (guarded_lift (u := u) e t fun all _ => at_lim_out (L := L) (X := X) (H := H) e t all A).pr_le
    (E := fun o => (∃ a, o = some a ∧ a.2.fn.refused) ∧ ¬ ∃ a, o = some a ∧ a.2.fp)
    (E' := fun o => ∃ a, o = some a ∧ a.2.fn.refused) (by
      rintro _ _ (h | _) ⟨⟨a, e, ha⟩, n⟩ <;> cases e
      exact ⟨_, rfl, (h.resolve_left fun h => n ⟨_, rfl, h⟩).2 ▸ ha⟩)
  rw [add_zero] at this ⊢
  exact le_trans (Pr_mono _ fun a _ ha => (em _).symm.imp_left (⟨ha, ·⟩)) ((Pr_or _ _ _).trans (add_le_add this le_rfl))

/-! ### Names -/

/-- Both keys exist and have one name. -/
def SameName (a b : S.Drawn) : Prop := ∃ k k', a.2 = some k ∧ b.2 = some k' ∧ k.2.2 = k'.2.2

omit hM in
theorem iid_hit {K : Type} (d : PMF K) (P : K → Prop) (n : ℕ) :
    Pr (iid d n) (fun l => ∃ a ∈ l, P a) ≤ n * Pr d P := by
  induction n with
  | zero => simp [iid]
  | succ n ih =>
    classical
    rw [iid, pr_bind_ex, Nat.cast_succ, add_mul, one_mul, add_comm, pr_eq_ex d]
    refine ex_le_add _ fun k _ => ?_
    rw [Pr_map]
    by_cases h : P k
    · simp only [h, if_true]; exact (Pr_le_one _ _).trans le_self_add
    · simpa [h, pr_eq_ex d] using ih

omit hM in
theorem iid_clash (d : PMF S.Drawn) (n : ℕ) : Pr (iid d n) (fun l => ¬ S.Distinct l) ≤
    n.choose 2 * Ex d fun a => Pr d (SameName a) := by
  induction n with
  | zero => simp [iid, Distinct]
  | succ n ih =>
    rw [iid, pr_bind_ex, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_mul,
      mul_comm (n : ℝ≥0∞), ← ex_mul_const]
    refine ex_le_add _ fun k _ => ?_
    rw [Pr_map, mul_comm]
    refine le_trans (Pr_mono _ fun l _ h => ?_) ((Pr_or _ _ _).trans (add_le_add (iid_hit d _ n) ih))
    by_contra hn
    rw [not_or, not_not] at hn
    apply h
    unfold Distinct at hn ⊢
    cases e : k.2 with
    | none => rw [List.filterMap_cons_none (by simp [e])]; exact hn.2
    | some a =>
      rw [List.filterMap_cons_some (by rw [e]; rfl), List.nodup_cons]
      refine ⟨fun hm => hn.1 ?_, hn.2⟩
      obtain ⟨b, hb, h'⟩ := List.mem_filterMap.1 hm
      obtain ⟨k', hk', h'⟩ := Option.map_eq_some_iff.1 h'
      exact ⟨b, hb, a, k', e, hk', h'.symm⟩

theorem clashAdv_le {ε : ℝ≥0∞} (h : Pr (M.run (hon (do
    let a ← S.gen L; let b ← S.gen L; pure (a, b)))) (fun o => SameName o.1 o.2) ≤ ε) (u : ℕ) :
    S.clashAdv L M u ≤ u.choose 2 * ε := by
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← add_zero (_ * _)]
  refine hM.pr_le_mul fun H _ _ e t => ?_
  rw [at_run_hon, at_run_hon, add_zero, eval_tape]
  refine (iid_clash _ u).trans_eq ?_
  congr 1
  rw [eval_bind, pr_bind_ex]
  congr 1; funext a
  rw [eval_bind]
  exact (Pr_map ((S.gen L).eval H) (a, ·) fun o => SameName o.1 o.2).symm

end Scheme
end Sylvanite.Final
