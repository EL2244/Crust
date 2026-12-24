import Sylvanite.Witness.OmuFinal
import Sylvanite.Witness.OmuProber
import Sylvanite.Witness.Poprf
import Sylvanite.Proof.Math.Live.EndFinal
import Sylvanite.Proof.Math.Final.Average
import Sylvanite.Proof.Math.Final.LawsLast
/-! The reference experiments of the witnesses fail at most as often as honest runs do. -/
open ENNReal
namespace Sylvanite.Witness.Live
open Final Final.Model Final.Scheme Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {H : ∀ q, R q}

/-- The honest run on a fixed tag and fixed inputs. -/
noncomputable def once (t : Bytes) (xs : List Bytes) : Comp Q R Bool :=
  S.honest (fun _ _ => True) fun _ _ => pure (t, xs)

theorem once_eq {ok t xs} (h : ok t xs) : once S t xs = S.honest ok fun _ _ => pure (t, xs) := by
  simp only [once, honest, pure_bind, h, if_true]

noncomputable def keyed (f : S.SK → Bytes → Comp Q R Bool) : Comp Q R Bool := do
  let some (sk, pk) := (← S.keyGen (← coin S.seed)).2 | pure false
  f sk pk

theorem once_keyed (t xs) : once S t xs = keyed S fun sk pk => S.checked sk pk t xs := by
  simp only [once, honest, keyed, pure_bind, if_true]; rfl

theorem ex_list_sum {α ι} (p : PMF α) (l : List ι) (f : ι → α → ℝ≥0∞) :
    Ex p (fun a => (l.map (f · a)).sum) = (l.map fun i => Ex p (f i)).sum := by
  induction l with
  | nil => simpa using ex_const p 0
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ex_add, ih]

variable {S}

theorem keyed_le {ι} {l : List ι} (hl : l ≠ []) {f} {g : ι → S.SK → Bytes → Comp Q R Bool}
    (h : ∀ sk pk, Honest S H sk pk → Pr ((f sk pk).eval H) (· = false) ≤
      (l.map fun i => Pr ((g i sk pk).eval H) (· = false)).sum) :
    Pr ((keyed S f).eval H) (· = false) ≤ (l.map fun i => Pr ((keyed S (g i)).eval H) (· = false)).sum := by
  simp only [keyed, eval_bind, eval_coin, pr_bind_ex, ← ex_list_sum]
  refine ex_mono _ fun s hs => ex_mono _ ?_
  rintro ⟨a, _ | ⟨sk, pk⟩⟩ hk
  · obtain ⟨i, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    exact le_self_add
  · exact h sk pk ⟨s, hs, a, hk⟩

/-- What the reductions need under `H`. -/
structure Laws (S : Scheme Q R Leak) (H : ∀ q, R q) : Prop where
  validate : ∀ pk r, ∃ o, Gives H (S.validate pk r) o
  evaluate : ∀ sk t x, ∃ o, Gives H (S.evaluate sk t x) o
  verifies : S.Verifies H
  consistent : S.Consistent H

variable (h : Laws S H)
include h

noncomputable def Laws.val (sk : S.SK) (t x : Bytes) : Option Bytes := (h.evaluate sk t x).choose.2

theorem Laws.gives (sk t x) : Gives H (Prod.snd <$> S.evaluate sk t x) (h.val sk t x) := by
  rw [Gives, eval_map, (h.evaluate sk t x).choose_spec, PMF.pure_map]; rfl

theorem Laws.checked (sk pk t xs) : (S.checked sk pk t xs).eval H =
    ((S.session sk pk t xs).eval H).map fun r =>
      r.2.2.2.elim false fun ys => decide (xs.map (h.val sk t) = ys.map some) := by
  rw [Scheme.checked, eval_bind]
  congr 1; funext r
  rcases e : r.2.2.2 with _ | ys <;> simp only [Function.comp, e]
  · rfl
  · rw [eval_bind, gives_mapM (h.gives sk t), PMF.pure_bind]; rfl

theorem Laws.agree (sk t ps) : Gives H (every (Omu.agree S sk t ps))
    (ps.all fun io => decide (h.val sk t io.1 = some io.2)) :=
  eval_every fun io _ => by
    rw [Gives, eval_map, h.verifies, (h.evaluate sk t io.1).choose_spec, PMF.pure_map]; rfl

theorem sessions_le {sk pk l ck} (hv : Gives H (S.validate pk (some (S.ref sk))) (l, some ck)) (t xss) :
    Pr ((Omu.sessions S sk ck t xss).eval H)
        (fun o => o.elim false (·.all fun io => decide (h.val sk t io.1 = some io.2)) = false)
      ≤ (xss.map fun xs => Pr ((S.checked sk pk t xs).eval H) (· = false)).sum := by
  induction xss with
  | nil => exact (pr_eq_zero (by simp [Omu.sessions])).le
  | cons xs xss ih =>
    rw [List.map_cons, List.sum_cons, h.checked, Pr_map]
    simp only [Omu.sessions, session, request, eval_bind, hv, PMF.pure_bind, eval_map, pr_bind_ex,
      ex_map]
    refine ex_le_add _ ?_
    rintro ⟨_, _ | ⟨req, st⟩⟩ -
    · exact le_add_right (by simp)
    simp only [eval_bind, pr_bind_ex]
    refine ex_le_add _ ?_
    rintro ⟨_, _ | resp⟩ -
    · exact le_add_right (by simp)
    simp only [eval_bind, pr_bind_ex]
    refine ex_le_add _ ?_
    rintro ⟨⟨_, _ | ys⟩, _⟩ -
    · exact le_add_right (by simp)
    by_cases e : xs.map (h.val sk t) = ys.map some
    swap; · exact le_add_right ((Pr_le_one ..).trans (by simp [e]))
    have hl : ys.length = xs.length := by simpa using (congrArg List.length e).symm
    refine le_add_left (le_trans (le_of_eq ?_) ih)
    simp only [hl, if_true, eval_map, Pr_map]
    congr 1; funext o
    have : (xs.zip ys).all (fun io => decide (h.val sk t io.1 = some io.2)) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro io hio
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hio
      simp only [List.length_zip, lt_min_iff] at hi
      simpa [hi.1, hi.2] using congrArg (·[i]?) e
    cases o <;> simp [this]

theorem correct_le (t) {xss} (hx : xss ≠ []) : Pr ((Omu.correct S t xss).eval H) (· = false) ≤
    (xss.map fun xs => Pr ((once S t xs).eval H) (· = false)).sum := by
  simp only [once_keyed]
  refine keyed_le hx fun sk pk _ => ?_
  obtain ⟨⟨l, _ | ck⟩, hv⟩ := h.validate pk (some (S.ref sk))
  · obtain ⟨xs, l, rfl⟩ := List.exists_cons_of_ne_nil hx
    refine le_add_right ((Pr_le_one ..).trans ?_)
    simp [h.checked, session, request, hv, PMF.pure_map]
  refine le_trans (le_of_eq ?_) (sessions_le h hv t xss)
  rw [eval_bind, hv, PMF.pure_bind]
  simp only [eval_bind]
  refine Eq.trans ?_ (Pr_map _ _ (· = false))
  refine congrArg (Pr · (· = false)) (congrArg _ (funext fun o => ?_))
  cases o
  · rfl
  · exact h.agree ..

/-- A run that passes its check shows that Evaluate is defined at each input. -/
theorem pr_le_checked {sk pk t xs} {c : Comp Q R Bool}
    (hc : (∀ x ∈ xs, (h.val sk t x).isSome) → Gives H c true) :
    Pr (c.eval H) (· = false) ≤ Pr ((S.checked sk pk t xs).eval H) (· = false) := by
  by_cases e : ∀ x ∈ xs, (h.val sk t x).isSome
  · rw [hc e]; simp
  · rw [h.checked, Pr_map]
    refine (Pr_le_one ..).trans ((Pr_true _).symm.le.trans (Pr_mono _ fun r _ _ => ?_))
    rcases r.2.2.2 with _ | ys
    · rfl
    refine decide_eq_false fun c => e fun x hx => ?_
    obtain ⟨y, -, hy⟩ := List.mem_map.1 (c ▸ List.mem_map_of_mem hx)
    simp [← hy]

theorem defined_le (t) {x xs} (hx : x ∈ xs) :
    Pr ((Omu.defined S t x).eval H) (· = false) ≤ Pr ((once S t xs).eval H) (· = false) := by
  have := keyed_le (l := [()]) (g := fun _ sk pk => S.checked sk pk t xs) (H := H) (by simp)
    (f := fun sk pk => do
      let some y ← S.fn pk (S.ref sk) t x | pure false
      every (Omu.agree S sk t [(x, y)])) fun sk pk ⟨s, hs, l, hk⟩ => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine pr_le_checked h fun e => ?_
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (e x hx)
    rw [Gives, eval_bind, h.consistent s hs l sk pk hk, ← eval_map, h.gives, hy, PMF.pure_bind]
    simpa [hy] using h.agree sk t [(x, y)]
  exact this.trans_eq (by simp [once_keyed])

theorem usable_le (t xs) :
    Pr ((Prober.usable S t xs).eval H) (· = false) ≤ Pr ((once S t xs).eval H) (· = false) := by
  have := keyed_le (l := [()]) (g := fun _ sk pk => S.checked sk pk t xs) (H := H) (by simp)
    (f := fun sk pk => Prober.defined S t xs (some (sk, pk))) fun sk pk _ => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine pr_le_checked h fun e => ?_
    have := eval_every (H := H) (l := xs) (c := fun x => (·.2.isSome) <$> S.evaluate sk t x)
      (v := fun _ => true) fun x hx => by
        rw [Gives, eval_map, (h.evaluate sk t x).choose_spec, PMF.pure_map]
        exact congrArg _ (e x hx)
    exact this.trans (congrArg _ (by simp))
  refine le_trans (le_of_eq ?_) (this.trans_eq (by simp [once_keyed]))
  simp only [Prober.usable, Prober.fresh, keyed, bind_assoc, bind_map_left]
  refine congrArg (fun c => Pr (eval H c) _) ?_
  congr 1; funext s; congr 1; funext ⟨_, o⟩; cases o <;> rfl

theorem works_le (t x xs) : Pr ((keyed S fun sk pk => do
      let o := (← S.session sk pk t (x :: xs)).2.2.2.bind List.head?
      (fun y => decide (o.isSome ∧ o = y.2)) <$> S.evaluate sk t x).eval H) (· = false)
    ≤ Pr ((once S t (x :: xs)).eval H) (· = false) := by
  refine le_trans (keyed_le (l := [()]) (g := fun _ sk pk => S.checked sk pk t (x :: xs)) (by simp)
    fun sk pk _ => ?_) (by simp [once_keyed])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h.checked, eval_bind,
    eval_map, (h.evaluate sk t x).choose_spec, PMF.pure_map]
  rw [Pr_map]
  erw [Pr_map]
  refine Pr_mono _ fun r _ e => ?_
  rcases hr : r.2.2.2 with _ | _ | ⟨y, ys⟩
  · rfl
  · simp
  · refine decide_eq_false fun c => ?_
    have : h.val sk t x = some y := (List.cons.inj c).1
    simp [hr, Laws.val] at e this
    exact e this.symm

omit h

theorem true_ge {p : PMF Bool} {ε : ℝ≥0∞} (h : Pr p (· = false) ≤ ε) : 1 - ε ≤ p true := by
  rw [← pr_true_eq, tsub_le_iff_right, ← Pr_add_not p (· = true)]
  exact add_le_add le_rfl ((Pr_mono _ fun b _ e => by simpa using e).trans h)

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] (hl : ∀ H, Laws S H) {ε : ℝ≥0∞}
  {t : Bytes}
include hl

theorem correct_ge {xss} (hx : xss ≠ [])
    (he : ∀ xs ∈ xss, Pr (out (unif R) (once S t xs) []) (· = false) ≤ ε) :
    1 - xss.length * ε ≤ (rom Q R).run (hon (Omu.correct S t xss)) true := by
  refine true_ge ((Pointwise.rom.pr_le_sum (Finset.univ : Finset (Fin xss.length)) (a := fun _ => 1)
    (ε := 0) (d := fun i => hon (once S t xss[i.val])) (F := fun _ => (· = false))
    fun H _ τ e u => ?_).trans ?_)
  · simp only [at_run_hon, one_mul, add_zero]
    exact (correct_le (hl H) t hx).trans_eq (Fin.sum_univ_fun_getElem ..).symm
  · simp only [rom_hon, one_mul, add_zero]
    exact (Finset.sum_le_card_nsmul _ _ ε fun i _ => he _ (by simp)).trans (by simp)

theorem defined_ge {x xs} (hx : x ∈ xs) (he : Pr (out (unif R) (once S t xs) []) (· = false) ≤ ε) :
    1 - ε ≤ (rom Q R).run (hon (Omu.defined S t x)) true :=
  true_ge (rom_hon (R := R) _ ▸ (ro_le_of_eval _ fun H _ => defined_le (hl H) t hx).trans he)

theorem usable_ge {xs} (he : Pr (out (unif R) (once S t xs) []) (· = false) ≤ ε) :
    1 - ε ≤ (rom Q R).run (hon (Prober.usable S t xs)) true :=
  true_ge (rom_hon (R := R) _ ▸ (ro_le_of_eval _ fun H _ => usable_le (hl H) t xs).trans he)

theorem works_ge {x xs} (he : Pr (out (unif R) (once S t (x :: xs)) []) (· = false) ≤ ε) :
    1 - ε ≤ works S t x xs := by
  refine (true_ge ((ro_le_of_eval _ fun H _ => works_le (hl H) t x xs).trans he)).trans_eq ?_
  simp only [works, onKey, keyed, bind_assoc]
  congr 3; funext s; congr 1; funext ⟨_, o⟩; cases o <;> rfl

omit hl in
theorem laws {P : Params} {C : Consts P} {N} (T : Setting C N) (hL : T.Lens) (O) :
    Laws (scheme T.W (attempts T.W) T.Good T.β) O where
  validate pk r :=
    let ⟨o, h⟩ := (Setting.keyLaws T.plain_attempts (T.ok_ext O)).validate pk r
    ⟨o, (T.eval_subst_lower ..).trans h⟩
  evaluate sk t x :=
    let ⟨o, h⟩ := ((det_liftR ((T.det_wPrf sk.1.kid sk.1.coins.k t x).map _)).map _).eval_pure (T.ext O)
    ⟨o, (T.eval_subst_lower ..).trans h⟩
  verifies := Setting.scheme_verifies O
  consistent := Setting.scheme_consistent O T.plain_attempts hL

end Sylvanite.Witness.Live
