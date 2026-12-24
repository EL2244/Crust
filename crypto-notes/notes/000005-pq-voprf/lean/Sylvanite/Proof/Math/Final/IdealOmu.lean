import Sylvanite.Proof.Math.Final.IdealFn
/-! One-more unforgeability in the ideal world, and so from POPRF. -/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure

namespace Scheme
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} (S : Scheme Q R Leak)
  {M : Model Q R} {M' : Model Q' R'} (X : Simulator M M' Leak) {α : Type}

/-- Guesses of values of the random function. -/
abbrev Bets := List (Triple × Bytes)

open Classical in
/-- A test at a point that is not revealed is recorded and, if `blind`, answered with no. -/
noncomputable def test (blind : Bool) (b : Book) (f : Fn) (p : Triple) (y : Bytes) (B : Bets) :
    FnProg M' (Bool × Bets) :=
  if Revealed b f p then (fun v => (decide (v = y), B)) <$> readFn p
  else if blind then .pure (false, (p, y) :: B)
  else (fun v => (decide (v = y), (p, y) :: B)) <$> readFn p

noncomputable def callBet (blind : Bool) (b : Book) :
    ∀ q : Srv, (X.σ × Fn) × Bets → FnProg M' (q.Ans Leak × ((X.σ × Fn) × Bets))
  | .check i t x y, s => S.simStepO X b (.inr (.permit i t x.length)) s.1 >>= fun o =>
    test blind b o.2.2 (i, t, x) y s.2 >>= fun v =>
    (fun o' => ((o'.1, o.1.2 && v.1), o'.2, v.2)) <$>
      S.simStepO X b (.inr (.verdict i t x.length y.length (o.1.2 && v.1))) o.2
  | q, s => (fun o => (o.1, o.2, s.2)) <$> S.idealCallO X b q s.1

noncomputable def stepBet (blind : Bool) : ∀ q : (M.E ⊕ Q) ⊕ Srv, Book × (X.σ × Fn) × Bets →
    FnProg M' (SumR (SumR M.RE R) (Srv.Ans Leak) q × (Book × (X.σ × Fn) × Bets))
  | .inl q, s => (fun o => (o.1, s.1, o.2, s.2.2)) <$> S.simStepO X s.1 (.inl q) s.2.1
  | .inr q, s => (fun o => (o.1, S.note s.1 q o.1, o.2)) <$> S.callBet X blind s.1 q s.2

theorem callBet_of {q : Srv} (hq : q.wCheck = 0) (blind b s) :
    S.callBet X blind b q s = (fun o => (o.1, o.2, s.2)) <$> S.idealCallO X b q s.1 := by
  cases q <;> first | rfl | cases hq

theorem stepBet_false (A : M.Adv Srv (Srv.Ans Leak) α) (s : Book × (X.σ × Fn) × Bets) :
    A.sim (S.idealStepO X) (s.1, s.2.1) =
      (fun o => (o.1, o.2.1, o.2.2.1)) <$> A.sim (S.stepBet X false) s := by
  refine sim_map_state (fun s : Book × (X.σ × Fn) × Bets => (s.1, s.2.1)) ?_ A s
  rintro (q | q) s
  · simp only [idealStepO, stepBet, map_def, bind_assoc', pure_bind']
  · by_cases hq : q.wCheck = 0
    · simp only [idealStepO, stepBet, S.callBet_of X hq, map_def, bind_assoc', pure_bind']
    · cases q <;> first | exact absurd rfl hq | skip
      simp only [idealStepO, stepBet, callBet, idealCallO, map_def, bind_assoc', pure_bind']
      congr 1; funext o
      unfold test
      split_ifs with c d
      exacts [by simp only [map_def, bind_assoc', pure_bind'], d.elim,
        by simp only [map_def, bind_assoc', pure_bind']]

/-- Some guess is right. -/
def Hit (F : Triple → Bytes) (B : Bets) : Prop := ∃ e ∈ B, F e.1 = e.2

theorem run_fixed_readFn (F) (p : Triple) (m : M'.σ) :
    (readFn p : FnProg M' _).run (fixedFn M' F) m = PMF.pure (F p, m) := run_ask ..

theorem stepBet_bets {τ : Type} {g : ∀ q, τ → PMF (SumR _ _ q × τ)} (blind q s u o)
    (ho : o ∈ ((S.stepBet X blind q s).run g u).support) : s.2.2 ⊆ o.1.2.2.2 := by
  rcases q with q | q
  · simp only [stepBet, run_map] at ho
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact List.Subset.refl _
  · by_cases hq : q.wCheck = 0
    · simp only [stepBet, S.callBet_of X hq, run_map, PMF.map_comp] at ho
      obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact List.Subset.refl _
    · cases q <;> first | exact absurd rfl hq | skip
      simp only [stepBet, callBet, run_map, run_bind, PMF.mem_support_map_iff,
        PMF.mem_support_bind_iff] at ho
      obtain ⟨_, ⟨a, -, v, hv, c, -, rfl⟩, rfl⟩ := ho
      unfold test at hv
      split_ifs at hv <;> simp only [run_map, run_pure, PMF.mem_support_map_iff,
        PMF.mem_support_pure_iff] at hv
      · obtain ⟨_, -, rfl⟩ := hv; exact List.Subset.refl _
      · subst hv; exact List.subset_cons_self ..
      · obtain ⟨_, -, rfl⟩ := hv; exact List.subset_cons_self ..

theorem stepBet_lift (F) (A : M.Adv Srv (Srv.Ans Leak) α) (s m) :
    Lift (fun o o' => Hit F o'.1.2.2.2 ∨ o = o') 0 ((A.sim (S.stepBet X false) s).run (fixedFn M' F) m)
      ((A.sim (S.stepBet X true) s).run (fixedFn M' F) m) := by
  rw [run_sim, run_sim]
  refine Lift.map_iff ((run_until_bad Eq (fun _ => False) (fun x => Hit F x.1.2.2) (by simp) ?_ ?_
    A (rfl : (s, m) = (s, m))).mono (fun a b h => (h.resolve_left id).imp_right fun e => by
      rw [Prod.ext e.1 e.2]) le_rfl)
  · rintro q s ⟨e, he, h⟩ o ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact ⟨e, S.stepBet_bets X _ _ _ _ _ ho' he, h⟩
  · rintro q s _ rfl - -
    suffices h : Lift (fun o o' => Hit F o'.1.2.2.2 ∨ o = o') 0
        ((S.stepBet X false q s.1).run (fixedFn M' F) s.2)
        ((S.stepBet X true q s.1).run (fixedFn M' F) s.2) from
      Lift.map_iff (h.mono (fun a b h => .inr (h.imp_right fun e : a = b => e ▸ ⟨rfl, rfl⟩)) le_rfl)
    rcases q with q | q
    · exact Lift.refl _ fun _ _ => .inr rfl
    by_cases hq : q.wCheck = 0
    · simp only [stepBet, S.callBet_of X hq]; exact Lift.refl _ fun _ _ => .inr rfl
    cases q <;> first | exact absurd rfl hq | skip
    rename_i i t x y
    simp only [stepBet, callBet, run_map, run_bind, PMF.map_bind]
    refine (Lift.bind_same _ fun a _ => ?_)
    unfold test
    by_cases c : Revealed s.1.1 a.1.2.2 (i, t, x)
    · simp only [if_pos c]; exact Lift.refl _ fun _ _ => .inr rfl
    · simp only [if_neg c, Bool.false_eq_true, if_false, if_true, run_map, run_fixed_readFn, PMF.pure_map, run_pure, PMF.pure_bind]
      by_cases e : F (i, t, x) = y
      · refine Lift.of_forall fun _ _ b hb => .inl ?_
        simp only [PMF.mem_support_map_iff] at hb
        obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hb
        exact ⟨_, List.mem_cons_self, e⟩
      · rw [decide_eq_false e]; exact Lift.refl _ fun _ _ => .inr rfl

/-- The final tests pass only on the values of the function. -/
theorem checks_true (F) (i t) (l : List (Bytes × Bytes)) (s m o)
    (ho : o ∈ (((every (l.map fun io => Prod.snd <$> call (M := M) (RG := Srv.Ans Leak)
      (.check i t io.1 io.2))).sim (S.idealStepO X) s).run (fixedFn M' F) m).support)
    (h : o.1.1 = true) : ∀ io ∈ l, F (i, t, io.1) = io.2 := by
  induction l generalizing s m o with
  | nil => simp
  | cons io l ih =>
    simp only [List.map_cons, every_cons, sim_bind, sim_map, call, sim_ask, sim_pure, run_bind,
      run_map, run_pure, idealStepO, idealCallO, run_fixed_readFn, PMF.pure_bind,
      PMF.mem_support_map_iff, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
    obtain ⟨_, ⟨_, ⟨_, ⟨a, -, c, -, rfl⟩, rfl⟩, rfl⟩, r, hr, rfl⟩ := ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    intro io' h'
    rcases List.mem_cons.1 h' with rfl | h'
    · exact h.1.2
    · exact ih _ _ _ hr h.2 io' h'

/-- Reads the points of the guesses until one is right. -/
def anyHit : Bets → FnProg M' Bool
  | [] => .pure false
  | e :: B => readFn e.1 >>= fun v => if v = e.2 then .pure true else anyHit B

theorem anyHit_fixed (F) (B : Bets) (m : M'.σ) (h : Hit F B) :
    (anyHit B : FnProg M' _).run (fixedFn M' F) m = PMF.pure (true, m) := by
  induction B with
  | nil => simp [Hit] at h
  | cons e B ih =>
    rw [anyHit, run_bind, run_fixed_readFn, PMF.pure_bind]
    dsimp only
    split_ifs with c
    · rfl
    · obtain ⟨e', he, h⟩ := h
      rcases List.mem_cons.1 he with rfl | he
      exacts [absurd h c, ih ⟨e', he, h⟩]

open Classical in
/-- One more guess, at a point of the forgery that is not revealed. -/
noncomputable def idealJudge (f : Forgery) (s : Book × (X.σ × Fn) × Bets) : FnProg M' Bool :=
  if S.OneMore s.1 f then
    if h : ∃ io ∈ f.2.2, ¬ Revealed s.1 s.2.1.2 (f.1, f.2.1, io.1) then
      anyHit (((f.1, f.2.1, h.choose.1), h.choose.2) :: s.2.2)
    else .pure true
  else anyHit s.2.2

noncomputable def betting (A : M.Adv Srv (Srv.Ans Leak) Forgery) : FnProg M' Bool :=
  A.sim (S.stepBet X true) ({}, (X.init, {}), []) >>= fun o => S.idealJudge X o.1 o.2

theorem omu_le_betting (F) (A : M.Adv Srv (Srv.Ans Leak) Forgery) (m) :
    Pr ((S.idealO X (S.omu A)).run (fixedFn M' F) m) (·.1.1 = true) ≤
      Pr ((S.betting X A).run (fixedFn M' F) m) (·.1 = true) := by
  classical
  have e := S.sim_noted (S.idealStepO X) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩) A ({}, X.init, {})
  have e' := S.stepBet_false X A ({}, (X.init, {}), [])
  dsimp only at e e'
  rw [idealO, omu, sim_bind, e, e', betting, run_bind, run_bind, run_map, run_map, PMF.map_comp,
    PMF.bind_map, pr_bind_ex, pr_bind_ex]
  refine (S.stepBet_lift X F A _ m _ _ (fun _ => Privacy.Pr_le_one ..) ?_).trans_eq (add_zero _)
  have one : ∀ (B : Bets) m, Hit F B →
      Pr ((anyHit B : FnProg M' _).run (fixedFn M' F) m) (·.1 = true) = 1 := fun B m h => by
    rw [anyHit_fixed F B m h, Privacy.Pr_pure, if_pos rfl]
  have top : ∀ (o : (Forgery × Book × (X.σ × Fn) × Bets) × M'.σ), (Hit F o.1.2.2.2 ∨
      S.OneMore o.1.2.1 o.1.1 ∧ ∀ io ∈ o.1.1.2.2, F (o.1.1.1, o.1.1.2.1, io.1) = io.2) →
      Pr ((S.idealJudge X o.1.1 o.1.2).run (fixedFn M' F) o.2) (·.1 = true) = 1 := fun o h => by
    unfold idealJudge
    split_ifs with c1 c2
    · refine one _ _ (h.elim (fun ⟨e, he, h⟩ => ⟨e, List.mem_cons_of_mem _ he, h⟩) fun h =>
        ⟨_, List.mem_cons_self, h.2 _ c2.choose_spec.1⟩)
    · rw [run_pure, Privacy.Pr_pure, if_pos rfl]
    · exact one _ _ (h.resolve_right fun h => c1 h.1)
  rintro a b (h | rfl)
  · rw [top b (.inl h)]; exact Privacy.Pr_le_one ..
  · by_cases c : S.OneMore a.1.2.1 a.1.1 ∧ ∀ io ∈ a.1.1.2.2, F (a.1.1.1, a.1.1.2.1, io.1) = io.2
    · rw [top a (.inr c)]; exact Privacy.Pr_le_one ..
    · refine (pr_eq_zero fun o ho h => ?_).trans_le zero_le
      dsimp only [Function.comp] at ho
      split_ifs at ho with d
      · exact c ⟨d, S.checks_true X F _ _ _ _ _ _ ho h⟩
      · simp at ho; subst ho; cases h

/-! ### The guesses under lazy sampling -/

variable (pm : ℝ≥0∞)

open Classical in
noncomputable def pot (B : Bets) (L : Table) : ℝ≥0∞ :=
  (B.map fun e => (L.get e.1).elim pm fun v => if v = e.2 then 1 else 0).sum

variable {pm} (hp : ∀ y, S.out y ≤ pm)
include hp

theorem ex_pot_ro (B : Bets) (p : Triple) (L : Table) :
    Ex (ro (fun _ => S.out) p L) (fun o => pot pm B o.2) ≤ pot pm B L := by
  classical
  cases h : L.get p with
  | some r => rw [ro_of_some _ h, ex_pure]
  | none =>
    rw [ro_of_none _ h, ex_map]
    induction B with
    | nil => simp [pot, ex_const]
    | cons e B ih =>
      simp only [pot, List.map_cons, List.sum_cons] at ih ⊢
      rw [ex_add]
      refine add_le_add ?_ ih
      by_cases c : e.1 = p
      · subst c
        simp only [Log.get_cons_self, h, Option.elim]
        refine le_trans (le_of_eq ?_) (hp e.2)
        rw [Ex, tsum_eq_single e.2] <;> simp +contextual
      · simp only [Log.get_cons_ne c, ex_const, le_refl]

theorem ex_pot (B : Bets) (c : FnProg M' α) (u : M'.σ × Table) :
    Ex (c.run (S.lazyFn M') u) (fun o => pot pm B o.2.2) ≤ pot pm B u.2 := by
  have := run_potential (h := S.lazyFn M') (ε := 0) (fun u => pot pm B u.2) (fun _ => True)
    (by simp) (by
      rintro (q | p) s -
      · simp [prodH, ex_map, ex_const]
      · simpa [prodH, ex_map] using S.ex_pot_ro hp B p s.2) (Cost.zero c) u trivial
  simpa using this

theorem anyHit_le (B : Bets) (u : M'.σ × Table) :
    Pr ((anyHit B : FnProg M' _).run (S.lazyFn M') u) (·.1 = true) ≤ pot pm B u.2 := by
  classical
  induction B generalizing u with
  | nil => simp [anyHit]
  | cons e B ih =>
    rw [anyHit, run_bind, pr_bind_ex]
    refine le_trans (ex_mono _ fun o ho => ?_) (S.ex_pot hp (e :: B) (readFn e.1) u)
    rw [run_readFn] at ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    simp only [pot, List.map_cons, List.sum_cons, ro_get _ ho', Option.elim]
    split_ifs
    · exact (Privacy.Pr_le_one ..).trans le_self_add
    · exact (ih _).trans le_add_self

omit hp in
theorem pot_cons {b f L} (h : S.FnInv (fun _ => False) b f L) {p} (hr : ¬ Revealed b f p) (y B) :
    pot pm ((p, y) :: B) L = pot pm B L + pm := by
  have : L.get p = none := by_contra fun c => (h.1 p c).elim hr id
  simp only [pot, List.map_cons, List.sum_cons, this, Option.elim, add_comm]

omit hp in
theorem test_inv {b f p y B u o} (h : S.FnInv (fun _ => False) b f u.2)
    (ho : o ∈ ((test true b f p y B : FnProg M' _).run (S.lazyFn M') u).support) :
    S.FnInv (fun _ => False) b f o.2.2 := by
  unfold test at ho
  split_ifs at ho with c d
  · rw [run_map] at ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact h.read (.inl c) ho'
  · simp at ho; subst ho; exact h
  · exact absurd rfl d

omit hp in
theorem stepBet_inv (q s u o) (h : S.FnInv (fun _ => False) s.1 s.2.1.2 u.2)
    (ho : o ∈ ((S.stepBet X true q s).run (S.lazyFn M') u).support) :
    S.FnInv (fun _ => False) o.1.2.1 o.1.2.2.1.2 o.2.2 := by
  rcases q with q | q
  · simp only [stepBet, run_map] at ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact h.simStep X ho'
  · by_cases hq : q.wCheck = 0
    · simp only [stepBet, S.callBet_of X hq, run_map, PMF.map_comp] at ho
      obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact h.call X hq ho'
    · cases q <;> first | exact absurd rfl hq | skip
      simp only [stepBet, callBet, run_map, run_bind, PMF.mem_support_map_iff,
        PMF.mem_support_bind_iff] at ho
      obtain ⟨_, ⟨a, ha, v, hv, c, hc, rfl⟩, rfl⟩ := ho
      exact ((S.test_inv (h.simStep X ha) hv).simStep X hc).note ..

theorem stepBet_pot (q s u) (h : S.FnInv (fun _ => False) s.1 s.2.1.2 u.2) :
    Ex ((S.stepBet X true q s).run (S.lazyFn M') u) (fun o => pot pm o.1.2.2.2 o.2.2) ≤
      pot pm s.2.2 u.2 + wCall M Srv.wCheck q * pm := by
  rcases q with q | q
  · simp only [stepBet, run_map, ex_map]; exact le_add_right (S.ex_pot hp ..)
  · by_cases hq : q.wCheck = 0
    · simp only [stepBet, S.callBet_of X hq, run_map, ex_map]; exact le_add_right (S.ex_pot hp ..)
    · cases q <;> first | exact absurd rfl hq | skip
      rename_i i t x y
      simp only [stepBet, callBet, run_map, run_bind, ex_map, ex_bind]
      refine (ex_le_add _ (g := fun o => pot pm s.2.2 o.2.2) (c := pm) fun a ha => ?_).trans
        (add_le_add (S.ex_pot hp ..) (by simp [Srv.wCheck]))
      refine (ex_mono _ fun v _ => S.ex_pot hp v.1.2 _ v.2).trans ?_
      unfold test
      split_ifs with c d
      · rw [run_map, ex_map]; exact le_add_right (S.ex_pot hp ..)
      · rw [run_pure, ex_pure]; exact (S.pot_cons (h.simStep X ha) c ..).le
      · exact absurd rfl d

omit hp in
theorem exists_hidden {b f} (h : S.Paid b f) {g : Forgery} (hg : S.OneMore b g) :
    ∃ io ∈ g.2.2, ¬ Revealed b f (g.1, g.2.1, io.1) := by
  by_contra! c
  have hs : (g.2.2.map Prod.fst).map (g.1, g.2.1, ·) ⊆
      f.used.filter fun u => (u.1, u.2.1) = (g.1, g.2.1) := by
    intro p hp
    simp only [List.map_map, List.mem_map] at hp
    obtain ⟨io, hio, rfl⟩ := hp
    rcases c io hio with a | a | a
    exacts [absurd a hg.1, List.mem_filter.2 ⟨a, by simp⟩, absurd a (hg.2.2.2 io hio)]
  have := ((hg.2.2.1.map (f := (g.1, g.2.1, ·)) fun _ _ e => by simpa using e).subperm hs).length_le
  have h' : (f.used.filter fun u => (u.1, u.2.1) = (g.1, g.2.1)).length ≤
      b.cnt g.1 g.2.1 * S.nOut := by
    rw [← List.countP_eq_length_filter]; convert h g.1 g.2.1
  have := this.trans h'
  simp only [List.length_map, hg.2.1] at this
  omega

theorem betting_le {A : M.Adv Srv (Srv.Ans Leak) Forgery} {qV : ℕ} (hA : Calls A Srv.wCheck qV) (m) :
    Pr ((S.betting X A).run (S.lazyFn M') (m, [])) (·.1 = true) ≤ (qV + 1) * pm := by
  have h0 : S.FnInv (fun _ => False) {} {} [] := ⟨by simp, fun _ _ => by simp⟩
  have hI := sim_inv (fun (s : Book × (X.σ × Fn) × Bets) (u : M'.σ × Table) =>
    S.FnInv (fun _ => False) s.1 s.2.1.2 u.2) (fun q s u h o ho => S.stepBet_inv X q s u o h ho) A
    (s := ({}, (X.init, {}), [])) (t := (m, [])) h0
  rw [betting, run_bind, pr_bind_ex]
  refine (ex_le_add _ (g := fun o => pot pm o.1.2.2.2 o.2.2) (c := pm) fun o ho => ?_).trans ?_
  · unfold idealJudge
    split_ifs with c1 c2
    · exact (S.anyHit_le hp ..).trans (S.pot_cons (hI o ho) c2.choose_spec.2 ..).le
    · exact absurd (S.exists_hidden (hI o ho).2 c1) c2
    · exact le_add_right (S.anyHit_le hp ..)
  · rw [add_mul, one_mul, run_sim, ex_map]
    refine add_le_add ((run_potential (ε := pm) (h := compose (S.stepBet X true) (S.lazyFn M'))
      (fun x => pot pm x.1.2.2 x.2.2)
      (fun x => S.FnInv (fun _ => False) x.1.1 x.1.2.1.2 x.2.2) ?_ ?_ hA (_, m, []) h0).trans_eq
      (by simp [pot])) le_rfl
    · intro q s h o ho
      obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact S.stepBet_inv X q _ _ o h ho'
    · intro q s h
      exact (ex_map ..).trans_le (S.stepBet_pot X hp q _ _ h)

/-- **In the ideal world a forger must guess an output**, whatever the simulator. -/
theorem ideal_omu_le {A : M.Adv Srv (Srv.Ans Leak) Forgery} {qV : ℕ} (hA : Calls A Srv.wCheck qV) :
    S.ideal X (S.omu A) true ≤ (qV + 1) * pm := by
  rw [← pr_true_eq, ideal_eq]
  refine Privacy.Pr_bind_le _ _ _ fun m _ => ?_
  rw [Privacy.Pr_map]
  exact (S.lazyFn_le (E := fun o : Bool × _ => o.1 = true) (E' := (· = true)) m fun F _ =>
    S.omu_le_betting X F A m).trans (S.betting_le X hp hA m)

/-- **One-more unforgeability from pseudorandomness**, with all oracles. -/
theorem omu_le_poprf {A : M.Adv Srv (Srv.Ans Leak) Forgery} {qV : ℕ} (hA : Calls A Srv.wCheck qV) :
    S.omuAdv A ≤ S.poprfAdv X (S.omu A) + (qV + 1) * pm :=
  (le_add_adv _ _).trans ((add_comm ..).trans_le (add_le_add le_rfl (S.ideal_omu_le X hp hA)))

omit hp

/-! ### The calls of `omu A` -/

theorem omu_hashes {A : M.Adv Srv (Srv.Ans Leak) Forgery} {n : ℕ} (h : Hashes A n) :
    Hashes (S.omu A) n := by
  refine Cost.bind' (m := 0) (Hashes.wrap (w := fun _ => 0) (fun q s => (Hashes.call q).map _) h
    (Calls.zero A) _) (fun o => ?_) le_rfl
  dsimp only
  split_ifs
  · exact (cost_every (n := 0) (by
      simp only [List.mem_map]; rintro _ ⟨io, -, rfl⟩; exact (Hashes.call _).map _)).mono (by simp)
  · exact .pure ..

/-- Calls other than `check`. -/
theorem omu_calls {A : M.Adv Srv (Srv.Ans Leak) Forgery} {w : Srv → ℕ} {n : ℕ}
    (hw : ∀ i t x y, w (.check i t x y) = 0) (h : Calls A w n) : Calls (S.omu A) w n := by
  refine Cost.bind' (m := 0) (Calls.wrap (fun q s => (Calls.call w q).map _) h _) (fun o => ?_) le_rfl
  dsimp only
  split_ifs
  · exact (cost_every (n := 0) (by
      simp only [List.mem_map]; rintro _ ⟨io, -, rfl⟩
      exact ((Calls.call w _).map _).mono (hw ..).le)).mono (by simp)
  · exact .pure ..

theorem note_cnt (b : Book) (q : Srv) (r : q.Ans Leak) (i t) :
    (S.note b q r).cnt i t ≤ b.cnt i t + q.wEval := by
  cases q with
  | eval i' t' req =>
    simp only [note, Book.answer, Srv.wEval]; split_ifs <;> simp
    split_ifs <;> simp
  | corrupt i => simp only [note]; split_ifs <;> simp
  | _ => simp [note]

/-- A continuation whose cost depends on the counts in the book. -/
theorem cost_noted {β : Type} {w : Srv → ℕ} {A : M.Adv Srv (Srv.Ans Leak) α} {n m c k : ℕ}
    {f : α × Book → M.Adv Srv (Srv.Ans Leak) β} (h : Calls A w n) (hE : Calls A Srv.wEval m)
    (hf : ∀ o, (∀ i t, o.2.cnt i t ≤ c) → Calls (f o) w k) {b : Book}
    (hb : ∀ i t, b.cnt i t + m ≤ c) : Calls (wrap S.noted A b >>= f) w (n + k) := by
  rw [wrap_eq]
  unfold Calls at h hE ⊢
  induction h generalizing m b with
  | pure a n => exact (hf _ fun i t => (Nat.le_add_right ..).trans (hb i t)).mono (by omega)
  | query q g n _ ih =>
    obtain ⟨h1, h2⟩ := hE.of_query
    rcases q with q | q
    · exact Cost.query' (fun r => ih r (h2 r) fun i t => hb i t) (by simp)
    · refine Cost.query' (q := .inr q) (fun r => ih r (h2 r) fun i t => ?_) (add_assoc ..).ge
      have := hb i t; have := S.note_cnt b q r i t
      simp only [Sum.elim_inr] at h1 ⊢; omega
  | sample p g n _ ih => exact Cost.sample _ _ _ fun x => ih x (hE.of_sample x) hb

theorem omu_checks {A : M.Adv Srv (Srv.Ans Leak) Forgery} {qV qE : ℕ} (h : Calls A Srv.wCheck qV)
    (hE : Calls A Srv.wEval qE) : Calls (S.omu A) Srv.wCheck (qV + (qE * S.nOut + 1)) := by
  refine S.cost_noted (c := qE) h hE (fun o ho => ?_) (by simp)
  dsimp only
  split_ifs with c
  · refine (cost_every (n := 1) (by
      simp only [List.mem_map]; rintro _ ⟨io, -, rfl⟩; exact (Calls.call _ _).map _)).mono ?_
    rw [List.length_map, c.2.1, mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (ho ..)) _
  · exact .pure ..

end Scheme
end Sylvanite.Final
