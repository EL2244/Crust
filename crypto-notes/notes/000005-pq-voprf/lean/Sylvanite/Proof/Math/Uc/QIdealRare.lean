import Sylvanite.Proof.Math.Uc.QIdealDefs
import Sylvanite.Proof.Math.Final.IdealOmu
import Sylvanite.Spec.Lemmas.Eqns.Spec.Uc.QWrap
/-! Guessed tests and fresh inputs that meet earlier points are rare. -/
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {K : Kit S O}
  {M : Model Q R} {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] {X : Final.Simulator M (rom Q' R') Leak} {lim : ℕ∞} {α β : Type}

abbrev TLog (O : Type) := Log Triple fun _ => O
noncomputable abbrev roT (O : Type) [Fintype O] [Nonempty O] := ro (Q := Triple) (unif fun _ => O)

def tab (f : O → Bytes) (L : TLog O) : Table := L.map fun e => ⟨e.1, f e.2⟩

omit [Fintype O] [Nonempty O] in
theorem tab_get (f : O → Bytes) (L : TLog O) (p) : (tab f L).get p = (L.get p).map f := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨q, r⟩ := e
    by_cases h : p = q
    · subst h; simp [tab]
    · simp only [tab, List.map_cons, Log.get_cons_ne h] at ih ⊢; exact ih

theorem run_down_tab (ho : S.out = (PMF.uniformOfFintype O).map K.bytes) (c : FnProg (rom Q' R') β)
    (LQ : Log Q' R') (L : TLog O) :
    ((c.sim (down K) LQ).run (roT O) L).map (fun o => (o.1.1, o.1.2, tab K.bytes o.2)) =
      c.run (S.lazyFn (rom Q' R')) (LQ, tab K.bytes L) := by
  rw [run_sim, PMF.map_comp]
  refine run_map_state' (fun s : Log Q' R' × TLog O => (s.1, tab K.bytes s.2)) ?_ c (LQ, L)
  rintro ((e | q) | p) ⟨LQ, L⟩
  · exact e.elim
  · simp [compose, down, prodH, PMF.map_comp, Function.comp_def, rom]
  · simp only [compose, down, run_map, run_ask, PMF.map_comp, Function.comp_def]
    change (ro (unif fun _ => O) p L).map _ =
      (ro (fun _ => S.out) p (tab K.bytes L)).map fun o => (o.1, LQ, o.2)
    cases h : L.get p with
    | some r => rw [ro_of_some _ h, ro_of_some _ ((tab_get ..).trans (by rw [h]; rfl))]; simp [PMF.pure_map]
    | none =>
      rw [ro_of_none _ h, ro_of_none _ ((tab_get ..).trans (by rw [h]; rfl)), ho]
      simp only [PMF.map_comp, Function.comp_def]
      congr!

theorem used_mono {τ} {g : ∀ q, τ → PMF (SumR _ _ q × τ)} {b q} {s : X.σ × Final.Fn} {u o}
    (ho : o ∈ ((S.simStepO X b q s).run g u).support) : s.2.used ⊆ o.1.2.2.used := by
  rw [Scheme.simStepO, run_map, wrap_eq] at ho
  obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  refine sim_inv (fun (f : Final.Fn) (_ : τ) => s.2.used ⊆ f.used) ?_ _ (List.Subset.refl _) o ho'
  rintro (q | p) f u h o ho
  · simp only [wrapH, run_map, PMF.mem_support_map_iff] at ho
    obtain ⟨o, -, rfl⟩ := ho; exact h
  · simp only [wrapH, Scheme.limitedO] at ho
    split_ifs at ho <;> simp only [run_map, run_pure, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at ho
    · obtain ⟨o, -, rfl⟩ := ho; exact h
    · obtain ⟨o, -, rfl⟩ := ho; exact List.Subset.trans h (List.subset_cons_self ..)
    · subst ho; exact h

/-- The table holds only points that are revealed or were tested. -/
def Tidy (S : Scheme Q R Leak) (s : Book × X.σ × Final.Fn) (L : Table) : Prop :=
  S.FnInv (· ∈ s.1.tested) s.1 s.2.2 L

theorem note_tested (b : Book) (q : Srv) (r : q.Ans Leak) : b.tested ⊆ (S.note b q r).tested := by
  cases q <;> simp only [Scheme.note, Book.answer] <;> (try split_ifs) <;> simp

theorem tidy_step {q s u o} (h : Tidy (X := X) S s u.2)
    (ho : o ∈ ((S.idealStepO X q s).run (S.lazyFn (rom Q' R')) u).support) : Tidy S o.1.2 o.2.2 := by
  rcases q with q | q <;> simp only [Scheme.idealStepO, run_map, PMF.mem_support_map_iff] at ho <;>
    obtain ⟨o, ho, rfl⟩ := ho
  · exact h.simStep X ho
  by_cases hq : q.wCheck = 0
  · exact (h.call X hq ho).mono (List.Subset.refl _) (List.Subset.refl _) (fun _ _ => le_rfl)
      fun p a => .inr (note_tested _ _ _ a)
  · cases q <;> first | exact absurd rfl hq | skip
    rename_i i t x y
    simp only [Scheme.idealCallO, run_map, run_bind, PMF.mem_support_map_iff,
      PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, v, hv, c, hc, rfl⟩ := ho
    have h1 := (h.simStep X ha).mono (Z' := (· ∈ (i, t, x) :: s.1.tested)) (List.Subset.refl _)
      (List.Subset.refl _) (fun _ _ => le_rfl) fun p a => .inr (.tail _ a)
    exact (h1.read (.inr (.head _)) hv).simStep X hc

/-- The game with its bets and the flag. -/
noncomputable def stepC (q : (M.E ⊕ Q) ⊕ Srv) (s : (Book × (X.σ × Final.Fn) × Scheme.Bets) × Prop) :
    FnProg (rom Q' R') (SumR (SumR M.RE R) (Srv.Ans Leak) q × ((Book × (X.σ × Final.Fn) × Scheme.Bets) × Prop)) :=
  (fun o => (o.1, o.2, s.2 ∨ Guess s.1.1 o.2.2.1.2 q o.1)) <$> S.stepBet X false q s.1

noncomputable def stepF (q : (M.E ⊕ Q) ⊕ Srv) (s : (Book × X.σ × Final.Fn) × Prop) :
    FnProg (rom Q' R') (SumR (SumR M.RE R) (Srv.Ans Leak) q × ((Book × X.σ × Final.Fn) × Prop)) :=
  (fun o => (o.1, o.2, s.2 ∨ Guess s.1.1 o.2.2.2 q o.1)) <$> S.idealStepO X q s.1

theorem guess_hit (F : Triple → Bytes) {q s m o}
    (ho : o ∈ ((S.stepBet X false q s).run (fixedFn (rom Q' R') F) m).support)
    (g : Guess s.1 o.1.2.2.1.2 q o.1.1) : Scheme.Hit F o.1.2.2.2 := by
  rcases q with q | q
  · exact g.elim
  cases q <;> first | exact g.elim | skip
  rename_i i t x y
  simp only [Scheme.stepBet, Scheme.callBet, run_map, run_bind, PMF.mem_support_map_iff,
    PMF.mem_support_bind_iff] at ho
  obtain ⟨_, ⟨a, -, v, hv, c, hc, rfl⟩, rfl⟩ := ho
  have nr : ¬ Scheme.Revealed s.1 a.1.2.2 (i, t, x) := by
    rintro (e | e | e)
    exacts [g.2.1 e, g.2.2.2 (used_mono hc e), g.2.2.1 e]
  simp only [Scheme.test, if_neg nr, Bool.false_eq_true, if_false, run_map, Scheme.run_fixed_readFn,
    PMF.pure_map, PMF.mem_support_pure_iff] at hv
  subst hv
  have := g.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨_, List.mem_cons_self, this.2⟩

theorem flag_le_bets (F : Triple → Bytes) (A : M.Adv Srv (Srv.Ans Leak) β) (m) :
    Pr ((A.sim (stepF (S := S) (X := X)) (({}, X.init, {}), False)).run (fixedFn (rom Q' R') F) m)
        (·.1.2.2) ≤
      Pr ((A.sim (S.stepBet X true) ({}, (X.init, {}), []) >>= fun o => Scheme.anyHit o.2.2.2).run
        (fixedFn (rom Q' R') F) m) (·.1 = true) := by
  classical
  have e1 := sim_map_state (h := stepF (S := S) (X := X)) (h' := stepC (S := S) (X := X))
    (fun s => ((s.1.1, s.1.2.1), s.2)) (fun q s => by
      have := S.stepBet_false X (ask q) s.1
      rw [sim_ask, sim_ask] at this
      simp only [stepF, stepC, this, Functor.map_map]) A (({}, (X.init, {}), []), False)
  have e2 := sim_map_state (h := S.stepBet X false) (h' := stepC (S := S) (X := X)) Prod.fst
    (fun q s => by simp only [stepC, Functor.map_map]; exact (id_map _).symm) A (({}, (X.init, {}), []), False)
  have hI := sim_inv (h := stepC (S := S) (X := X)) (g := fixedFn (rom Q' R') F)
    (fun s _ => s.2 → Scheme.Hit F s.1.2.2) (fun q s t h o ho => by
      rw [stepC, run_map] at ho
      obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      rintro (g | g)
      · obtain ⟨e, he, c⟩ := h g
        exact ⟨e, S.stepBet_bets X _ _ _ _ _ ho' he, c⟩
      · exact guess_hit F ho' g) A (s := (({}, (X.init, {}), []), False)) (t := m) False.elim
  dsimp only at e1 e2
  rw [e1, run_map, Privacy.Pr_map]
  refine (Privacy.Pr_mono (F := fun o => Scheme.Hit F o.1.2.1.2.2) _ fun o ho g => hI o ho g).trans ?_
  have e3 := congrArg (fun c => Pr (c.run (fixedFn (rom Q' R') F) m) fun o => Scheme.Hit F o.1.2.2.2) e2
  simp only [run_map, Privacy.Pr_map] at e3
  rw [← e3, run_bind, pr_bind_ex, pr_eq_ex]
  refine (S.stepBet_lift X F A _ m _ _ (fun _ => by split_ifs <;> simp) ?_).trans_eq (add_zero _)
  intro a b h
  split_ifs with c
  · have : Scheme.Hit F b.1.2.2.2 := h.elim id fun e => e ▸ c
    rw [Scheme.anyHit_fixed F _ _ this, Privacy.Pr_pure, if_pos rfl]
  · exact zero_le

theorem bets_le {pm} (hp : ∀ y, S.out y ≤ pm) {A : M.Adv Srv (Srv.Ans Leak) β} {n}
    (hA : Calls A Srv.wCheck n) (m) :
    Pr ((A.sim (S.stepBet X true) ({}, (X.init, {}), []) >>= fun o => Scheme.anyHit o.2.2.2).run
      (S.lazyFn (rom Q' R')) (m, [])) (·.1 = true) ≤ n * pm := by
  have h0 : S.FnInv (fun _ => False) {} {} [] := ⟨by simp, fun _ _ => by simp⟩
  rw [run_bind, pr_bind_ex]
  refine (ex_mono _ fun o _ => S.anyHit_le hp ..).trans ?_
  rw [run_sim, ex_map]
  refine (run_potential (ε := pm) (h := compose (S.stepBet X true) (S.lazyFn (rom Q' R')))
    (fun x => Scheme.pot pm x.1.2.2 x.2.2)
    (fun x => S.FnInv (fun _ => False) x.1.1 x.1.2.1.2 x.2.2) ?_ ?_ hA (_, m, []) h0).trans_eq
    (by simp [Scheme.pot])
  · intro q s h o ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact S.stepBet_inv X q _ _ o h ho'
  · intro q s h
    exact (ex_map ..).trans_le (S.stepBet_pot X hp q _ _ h)

theorem unif_le (hi : Function.Injective K.bytes) (y) :
    (PMF.uniformOfFintype O).map K.bytes y ≤ (Fintype.card O : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply]
  by_cases h : ∃ o, y = K.bytes o
  · obtain ⟨o, rfl⟩ := h
    rw [tsum_eq_single o fun a ha => by simp [hi.ne ha.symm]]; simp
  · push Not at h; simp [h]

section
variable (ho : S.out = (PMF.uniformOfFintype O).map K.bytes)
include ho

theorem mem_stepP {q s L o} (h : o ∈ ((stepP K X q s).run (roT O) L).support) :
    ((o.1.1, o.1.2.1), o.1.2.2.1, tab K.bytes o.2) ∈
      ((S.idealStepO X q s.1).run (S.lazyFn (rom Q' R')) (s.2.1, tab K.bytes L)).support := by
  rw [stepP, run_map] at h
  obtain ⟨o, h', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rw [← run_down_tab ho]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨o, h', rfl⟩

theorem guess_prog (hi : Function.Injective K.bytes) {A : M.Adv Srv (Srv.Ans Leak) β} {n}
    (hA : Calls A Srv.wCheck n) :
    Pr ((A.sim (stepP K X) (({}, X.init, {}), [], False)).run (roT O) []) (fun o => o.1.2.2.2) ≤
      n / (Fintype.card O : ℝ≥0∞) := by
  have e : (fun o => o.2.2.2) <$> A.sim (stepP K X) (({}, X.init, {}), [], False) =
      (fun o => o.1.2.2) <$> (A.sim (stepF (S := S) (X := X)) (({}, X.init, {}), False)).sim (down K) [] := by
    rw [sim_sim, sim_map_state (h' := stepP K X) (fun s : PSt X => ((s.1, s.2.2), s.2.1)) ?_ A
      (({}, X.init, {}), [], False)]
    · simp only [Functor.map_map]
    · intro q s; simp only [stepP, stepF, sim_map, Functor.map_map]
  have e₁ := congrArg (fun c => Pr (c.run (roT O) []) (·.1)) e
  have e₂ := congrArg (Pr · (·.1.2.2))
    (run_down_tab ho (A.sim (stepF (S := S) (X := X)) (({}, X.init, {}), False)) [] [])
  simp only [run_map, Privacy.Pr_map] at e₁ e₂
  rw [e₁, e₂, div_eq_mul_inv]
  exact (S.lazyFn_le (E := fun o : β × _ × Prop => o.2.2) (E' := (· = true)) _ fun F _ =>
    flag_le_bets F A _).trans (bets_le (fun y => ho ▸ unif_le hi y) hA _)
end

theorem runP_erase (Z : Env M (fun _ => False) Leak α) (s : ZP (S := S) X) :
    (fun o => ((o.1, o.2.1), o.2.2.1)) <$> Z.sim (zP K X lim) s =
      (wrap (outer K lim) Z s.1).sim (stepP K X) s.2.1 := by
  rw [wrap_eq, sim_sim, sim_map_state (h' := zP K X lim) (fun s : ZP (S := S) X => (s.1, s.2.1))]
  · simp only [map_def, bind_assoc', pure_bind']
  · intro q s; simp only [zP, map_def, bind_assoc', pure_bind']

/-! ### The calls of one step -/

def wLow (a t h : ℕ) : Low → ℕ
  | .accept .. => a
  | .test .. => t
  | .hide _ => h
  | _ => 0

def wCore (n a t : ℕ) : SimQ → ℕ
  | .accept .. => a
  | .respond .. => n * t
  | .finish .. => n * t
  | _ => 0

theorem calls_mapM {G γ δ : Type} {RG : G → Type} {w : G → ℕ} {k : ℕ} {f : γ → M.Adv G RG δ}
    (hf : ∀ x, Calls (f x) w k) (l : List γ) : Calls (l.mapM f) w (l.length * k) := by
  induction l with
  | nil => exact .pure ..
  | cons x l ih =>
    rw [List.mapM_cons]
    exact Cost.bind' (hf x) (fun _ => Cost.bind' ih (fun _ => .pure _ 0) le_rfl)
      (by rw [List.length_cons]; nlinarith)

omit [Fintype O] [Nonempty O] in
theorem tests_calls (a t h) (e : Own S.St) (ys) : Calls (tests (M := M) e ys) (wLow a t h) (S.nOut * t) :=
  Cost.mono (Cost.map (calls_mapM (k := t) (fun _ => Calls.call ..) _) _)
    (Nat.mul_le_mul_right _ (List.length_take_le ..))

theorem core_calls (a t h) (q : SimQ) (hq : h = 0 ∨ ∀ j k u l, q ≠ .start j k u l) (s : Core S) :
    Calls (core (M := M) K q s) (wLow a t h) (wCore S.nOut a t q) := by
  have al : ∀ {γ} (c : M.Prog γ), Calls (alone c : M.Adv Low (Low.Ans Leak) γ) (wLow a t h) 0 :=
    fun c => .alone ..
  cases q with
  | key | corrupt | upkeep => exact Cost.map (Calls.call ..) _
  | permit | verdict => exact .pure ..
  | load => exact Cost.map (al _) _
  | accept =>
    simp only [core]; split
    exacts [(Cost.map (al _) _).mono zero_le, Cost.map (Calls.call ..) _]
  | respond =>
    simp only [core]; split
    · exact .pure ..
    refine Cost.bind' (n := 0) (Calls.call ..) (fun _ => ?_) (zero_add _).le
    split
    · refine Cost.bind' (al _) (fun o => Cost.bind' (m := 0) ?_ (fun _ => .pure ..) le_rfl) (zero_add _).le
      cases o.1.2
      exacts [.pure .., tests_calls ..]
    · exact .pure ..
  | start =>
    obtain rfl := hq.resolve_right fun e => e _ _ _ _ rfl
    simp only [core]
    split
    · exact .pure ..
    split
    · exact .pure ..
    split
    · exact Cost.map (al _) _
    refine Cost.bind' (Cost.coin _ 0) (fun xs => Cost.bind' (n := 0) (m := 0) ?_
      (fun _ => Cost.bind' (al _) (fun _ => .pure _ 0) le_rfl) le_rfl) le_rfl
    exact calls_mapM (k := 0) (w := wLow a t 0) (f := fun x => low (M := M) (Leak := Leak) (.hide (_, _, x)))
      (fun _ => Calls.call ..) xs
  | finish =>
    simp only [core]; split
    · exact .pure ..
    refine Cost.bind' (al _) (fun o => ?_) (zero_add _).le
    split
    · split
      · exact Cost.bind' (.pure _ 0) (fun _ => .pure ..) (zero_add _).le
      · exact Cost.bind' (m := 0) (tests_calls ..) (fun _ => .pure ..) le_rfl
    · exact .pure ..

def wSrv (a t v : ℕ) : Srv → ℕ
  | .eval .. => a
  | .check .. => t
  | .value .. => v
  | .session _ _ xs _ => xs.length * v
  | _ => 0

theorem run_calls (a t v) (q : SimQ) (s : Outer S) :
    Calls (Outer.run (M := M) K q s) (wSrv a t v) (wCore S.nOut a t q) :=
  Cost.map (Calls.wrap (by intro q s; cases q <;> first | exact .pure .. | exact Cost.map (Calls.call ..) _)
    (core_calls a t 0 q (.inl rfl) _) _) _

def wOuter (n a t v : ℕ) : Call (fun _ : Q => False) → ℕ
  | .eval .. => a + n * t
  | .value .. => v
  | .check .. => t
  | .cli (.finish ..) => n * t + n * v
  | _ => 0

theorem outer_calls (a t v) (q) (s : Outer S) :
    Calls (outer (M := M) K lim q s) (wSrv a t v) (wOuter S.nOut a t v q) := by
  rcases q with ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | _)
  · exact h.elim
  all_goals simp only [outer]
  · exact Cost.map (run_calls ..) _
  · split; exacts [.pure .., run_calls ..]
  · split; exacts [.pure .., run_calls ..]
  · split
    · exact .pure ..
    refine Cost.bind (run_calls ..) fun _ => ?_
    split; exacts [.pure .., Cost.map (run_calls ..) _]
  · split; exacts [.pure .., Cost.map (Calls.call ..) _]
  · split; exacts [.pure .., Cost.map (Calls.call ..) _]
  · exact Cost.map (run_calls ..) _
  · split; exacts [.pure .., Cost.map (run_calls ..) _]
  · split
    · exact .pure ..
    split
    · exact .pure ..
    refine Cost.bind (run_calls ..) fun _ => ?_
    split
    · refine Cost.bind' (m := 0) (calls_mapM (k := v) (w := wSrv a t v)
        (fun _ => Cost.map (Calls.call _ (Srv.value ..)) _) _)
        (fun _ => .pure ..) (Nat.mul_le_mul_right _ (List.length_take_le ..))
    · exact .pure ..

variable {Z : Env M (fun _ => False) Leak α} {qH u qU qE qV qL qS qF : ℕ}

theorem guess_le (ho : S.out = (PMF.uniformOfFintype O).map K.bytes) (hi : Function.Injective K.bytes)
    (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (out (unif _) (runP K X lim Z) []) (fun o => o.2.2.1.2.2) ≤
      (qV + (qE + qF) * S.nOut : ℕ) / (Fintype.card O : ℝ≥0∞) := by
  have hA : Calls (wrap (outer K lim) Z {}) Srv.wCheck (qV + (qE + qF) * S.nOut) := by
    refine Calls.mono_weight (w := wSrv 0 1 0) (Calls.wrap (outer_calls 0 1 0) ?_ _)
      (by intro q; cases q <;> simp [Srv.wCheck, wSrv])
    refine ((hZ.value.add ((hZ.eval.add hZ.finish).smul S.nOut)).mono_weight ?_).mono (by ring_nf; rfl)
    rintro (⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | _)) <;> simp [wOuter, Cli.wFinish]
  refine le_trans (le_of_eq ?_) (guess_prog (X := X) ho hi hA)
  rw [← runP_erase (s := ({}, (({}, X.init, {}), [], False), False)), run_map, Privacy.Pr_map, out,
    Privacy.Pr_map]
  rfl

/-! ### Fresh inputs -/

theorem nonces_length {n xs} (h : xs ∈ (nonces K n).support) : xs.length = n := by
  induction n generalizing xs with
  | zero => simpa [nonces] using h
  | succ n ih =>
    simp only [nonces, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨_, -, _, h, rfl⟩ := h
    simp [ih h]

theorem nonces_le (hi : Function.Injective K.bytes) (n : ℕ) (P : List Bytes) :
    Pr (nonces K n) (fun xs => ¬ xs.Nodup ∨ ∃ x ∈ xs, x ∈ P) ≤
      (n * (n + P.length) : ℕ) * (Fintype.card O : ℝ≥0∞)⁻¹ := by
  classical
  have one : ∀ P : List Bytes, Pr (PMF.uniformOfFintype O) (fun y => K.bytes y ∈ P) ≤
      P.length * (Fintype.card O : ℝ≥0∞)⁻¹ := fun P => by
    induction P with
    | nil => simp
    | cons a P ih =>
      simp only [List.mem_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      refine (Privacy.Pr_or ..).trans ((add_comm ..).trans_le (add_le_add ih ?_))
      have := unif_le hi a
      rw [← Privacy.Pr_map _ K.bytes (· = a)]
      rwa [Pr, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton]
  induction n generalizing P with
  | zero => simp [nonces]
  | succ n ih =>
    rw [nonces, pr_bind_ex]
    refine (ex_le_add _ (g := fun y => if K.bytes y ∈ P then 1 else 0)
      (c := (n * (n + (P.length + 1)) : ℕ) * (Fintype.card O : ℝ≥0∞)⁻¹) fun y _ => ?_).trans ?_
    · split_ifs with e
      · exact (Privacy.Pr_le_one ..).trans le_self_add
      · rw [zero_add, Privacy.Pr_map]
        refine le_trans (Privacy.Pr_mono _ fun xs _ h => ?_) (ih (K.bytes y :: P))
        simp only [List.nodup_cons, List.mem_cons] at h ⊢
        rcases h with h | ⟨x, rfl | h, hx⟩
        · by_cases c : K.bytes y ∈ xs
          exacts [.inr ⟨_, c, .inl rfl⟩, .inl fun d => h ⟨c, d⟩]
        exacts [absurd hx e, .inr ⟨x, h, .inr hx⟩]
    · refine (add_le_add (le_trans (le_of_eq (by rw [pr_eq_ex]; congr!)) (one P)) le_rfl).trans ?_
      rw [← add_mul, ← Nat.cast_add]
      gcongr; nlinarith

omit [Fintype O] [Nonempty O] in
theorem leaves_low {A : M.Adv Low (Low.Ans Leak) β} (h : Calls A (wLow 0 0 1) 0) (s) :
    (wrap lowReal A s).Leaves fun o => o.2.2 = s.2 := by
  rw [wrap_eq]
  induction A generalizing s with
  | pure a => exact .pure rfl
  | sample p k ih => exact .sample fun b => ih b (Cost.of_sample h b) s
  | query q k ih =>
    obtain ⟨h0, hk⟩ := Cost.of_query h
    have hk := fun r => (hk r).mono (Nat.zero_sub _).le
    rcases q with q | q
    · exact .query fun r => ih r (hk r) s
    cases q
    case hide => cases h0
    case respond => exact ih _ (hk _) s
    case accept => exact .query fun r => ih (r.1, r.2.isSome) (hk _) (r.2.getD [], s.2)
    case test => exact .query fun r => ih r.2 (hk _) s
    all_goals exact .query fun r => ih r (hk _) s

omit [Fintype O] [Nonempty O] in
theorem wrap_hides (g : Bytes → Triple) (xs : List Bytes) (s) :
    ∃ u, wrap lowReal (xs.mapM fun x => low (M := M) (Leak := Leak) (.hide (g x))) s =
      .pure (u, s.1, (xs.map g).reverse ++ s.2) := by
  induction xs generalizing s with
  | nil => exact ⟨_, rfl⟩
  | cons x xs ih =>
    obtain ⟨u, e⟩ := ih (s.1, g x :: s.2)
    refine ⟨() :: u, ?_⟩
    rw [List.mapM_cons, wrap_bind, low, wrap_call]
    simp only [lowReal, pure_bind, wrap_bind]
    erw [e]; simp

theorem leaves_bind {G γ : Type} {RG : G → Type} {c : Comp G RG β} {k : β → Comp G RG γ} {p q}
    (hc : c.Leaves p) (h : ∀ b, p b → (k b).Leaves q) : (c >>= k).Leaves q := by
  induction hc with
  | pure a => exact h _ a
  | query _ ih => exact .query ih
  | sample _ ih => exact .sample ih

/-- The program announces nothing, or fresh inputs under one key and tag. -/
def Announces (K : Kit S O) {G γ : Type} {RG : G → Type} (c : Comp G RG γ) (π : γ → List Triple)
    (old : List Triple) (st : Prop) : Prop :=
  c.Leaves (π · = old) ∨ st ∧ ∃ i t k, c = coin (nonces K S.nOut) >>= k ∧
    ∀ xs, (k xs).Leaves (π · = (xs.map (i, t, ·)).reverse ++ old)

theorem Announces.map {G γ δ : Type} {RG : G → Type} {c : Comp G RG γ} {π old st} {π' : δ → List Triple}
    {f : γ → δ} (h : Announces K c π old st) (e : ∀ a, π' (f a) = π a) : Announces K (f <$> c) π' old st :=
  h.imp (·.map' fun a ha => (e a).trans ha) fun ⟨s, i, t, k, ek, hk⟩ =>
    ⟨s, i, t, fun xs => f <$> k xs, by rw [ek, map_bind], fun xs => (hk xs).map' fun a ha => (e a).trans ha⟩

theorem leaves_run {q : SimQ} (hq : ∀ j k u l, q ≠ .start j k u l) (s : Outer S) :
    (Outer.run (M := M) K q s).Leaves fun o => o.2.low.2 = s.low.2 :=
  (leaves_low ((core_calls 0 0 1 q (.inr hq) _).mono (by cases q <;> simp [wCore])) _).map' fun _ h => h

theorem run_start (j k t l) (s : Outer S) :
    Announces K (Outer.run (M := M) K (.start j k t l) s) (·.2.low.2) s.low.2 True := by
  refine Announces.map (π := (·.2.2)) ?_ fun _ => rfl
  simp only [core]
  split
  · exact .inl (.pure rfl)
  split
  · exact .inl (.pure rfl)
  split
  · exact .inl (leaves_low (Cost.map (Calls.alone ..) _) _)
  rename_i i _ _
  refine .inr ⟨trivial, i, t, fun xs => _, by
    rw [wrap_bind, wrap_coin, map_def, bind_assoc'], fun xs => ?_⟩
  obtain ⟨u, e⟩ := wrap_hides (M := M) (Leak := Leak) (i, t, ·) xs s.low
  simp only [pure_bind']
  rw [wrap_bind, e, pure_bind']
  exact leaves_low (Cost.bind (Calls.alone ..) fun _ => .pure _ 0) (s.low.1, _)

theorem foldl_touch (g : Bytes → Triple) (l : List Bytes) (s : Outer S) :
    (l.foldl (fun s x => s.touch (g x)) s).low = s.low := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => exact ih _

def wStart : ZQ M → ℕ
  | .inr (.cli (.start ..)) => 1
  | _ => 0

theorem step_announces (q : ZQ M) (s : Outer S) :
    Announces K (wrapH (outer (M := M) K lim) q s) (·.2.low.2) s.low.2 (wStart q = 1) := by
  rcases q with q | ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | _)
  · exact .inl (.map _ fun _ => rfl)
  · exact h.elim
  all_goals simp only [wrapH, outer]
  · exact .inl ((leaves_run (by simp) _).map' fun _ h => h)
  · split; exacts [.inl (.pure rfl), .inl (by
      simpa using leaves_run (q := .corrupt _) (by simp) { s with f.corrupt := _ :: s.f.corrupt })]
  · split; exacts [.inl (.pure rfl), .inl (by simpa using leaves_run (q := .upkeep _) (by simp) s)]
  · left; split
    · exact .pure rfl
    refine leaves_bind (leaves_run (by simp) _) fun o ho => ?_
    split; exacts [.pure ho, (leaves_run (by simp) _).map' fun _ h => h.trans ho]
  · left; split; exacts [.pure rfl, .map _ fun _ => rfl]
  · left; split; exacts [.pure rfl, .map _ fun _ => rfl]
  · exact .inl ((leaves_run (by simp) _).map' fun _ h => h)
  · split
    · exact .inl (.pure rfl)
    · refine Or.imp_right (fun h => ⟨rfl, h.2⟩) (?_ : Announces K _ _ _ True)
      exact (run_start ..).map fun _ => rfl
  · left; split
    · exact .pure rfl
    split
    · exact .pure rfl
    refine leaves_bind (leaves_run (by simp) _) fun o ho => ?_
    split
    · exact .bind _ fun _ => .pure ((congrArg Prod.snd (foldl_touch ..)).trans ho)
    · exact .pure ho

theorem run_grow {G σ : Type} {RG : G → Type} {h : ∀ q, σ → PMF (RG q × σ)} {w : G → ℕ} (μ : σ → ℕ)
    (step : ∀ q s, ∀ o ∈ (h q s).support, μ o.2 ≤ μ s + w q) {c : Comp G RG β} {n} (hc : c.Cost w n) (s) :
    ∀ o ∈ (c.run h s).support, μ o.2 ≤ μ s + n := by
  induction hc generalizing s with
  | pure a n => simp
  | query q k n _ ih =>
    intro o ho
    obtain ⟨a, ha, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    have := step q s a ha; have := ih _ _ o ho; omega
  | sample p k n _ ih =>
    intro o ho
    obtain ⟨a, -, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact ih _ _ o ho

def size (n : ℕ) (b : Book) (i : ℕ) (t : Bytes) : ℕ := b.given.length + b.tested.length + b.cnt i t * n

theorem size_note (b : Book) (q : Srv) (r : q.Ans Leak) (i t) :
    size S.nOut (S.note b q r) i t ≤ size S.nOut b i t + wSrv S.nOut 1 1 q := by
  have := Nat.mul_le_mul_right S.nOut (S.note_cnt b q r i t)
  cases q <;> simp only [size, wSrv, Srv.wEval, add_mul] at this ⊢ <;>
    simp only [Scheme.note, Book.answer] at this ⊢ <;> (try split_ifs at this ⊢) <;> simp at this ⊢ <;> omega

theorem size_stepP {q s L o} (h : o ∈ ((stepP K X q s).run (roT O) L).support) (i t) :
    size S.nOut o.1.2.1.1 i t ≤ size S.nOut s.1.1 i t + wCall M (wSrv S.nOut 1 1) q := by
  have : (stepP K X q s).Leaves fun o =>
      size S.nOut o.2.1.1 i t ≤ size S.nOut s.1.1 i t + wCall M (wSrv S.nOut 1 1) q := by
    rcases q with q | q <;> simp only [stepP, Scheme.idealStepO, sim_map, Functor.map_map]
    exacts [.map _ fun _ => le_rfl, .map _ fun _ => size_note ..]
  exact this.run _ _ o h

theorem meet_le (ho : S.out = (PMF.uniformOfFintype O).map K.bytes) (hi : Function.Injective K.bytes)
    (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (out (unif _) (runP K X lim Z) []) (fun o => o.2.2.2 ∧ o.2.1.Bad = false) ≤
      (qS * S.nOut * (qS * S.nOut + (2 * qE + 2 * qF) * S.nOut + qV) : ℕ) / (Fintype.card O : ℝ≥0∞) := by
  set n := S.nOut with hn
  set B := qS * n + (2 * qE + 2 * qF) * n + qV with hB
  have hw : Z.Cost wStart qS := Cost.mono_weight (by
    rintro (q | ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | _)) <;> simp [wStart, Cli.wStart]) hZ.start
  have hv : Z.Cost (fun q => n * wStart q + wCall M (wOuter n n 1 1) q) B := by
    refine ((hw.smul n).add (Cost.mono_weight ?_
      (hZ.value.add ((hZ.eval.add hZ.finish).smul (2 * n))))).mono (by rw [hB]; ring_nf; rfl)
    rintro (q | ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | _)) <;> simp [wOuter, Cli.wFinish] <;> omega
  rw [out, runP, run_sim, Privacy.Pr_map, Privacy.Pr_map]
  refine (Privacy.Pr_mono _ fun o _ e => e.1).trans (le_trans (run_hazard
    (h := compose (zP K X lim) (roT O)) (ε := (n * B : ℕ) * (Fintype.card O : ℝ≥0∞)⁻¹)
    (fun m s => Tidy S s.1.2.1.1 (tab K.bytes s.2) ∧ s.1.1.low.2.Nodup ∧
      ∀ i t, s.1.1.low.2.length + size n s.1.2.1.1.1 i t + m ≤ B)
    (fun s => s.1.2.2) ?_ ?_ hw hv _ ⟨⟨by simp [tab], fun _ _ => by simp⟩, by simp, by simp [size]⟩ id)
    (le_of_eq (by rw [div_eq_mul_inv, ← mul_assoc, ← Nat.cast_mul, mul_assoc])))
  · intro q m s h _ o hm
    simp only [compose, zP, run_map, PMF.map_comp, run_sim, PMF.mem_support_map_iff] at hm
    obtain ⟨o, hm, rfl⟩ := hm
    by_cases hb : Meet s.1.2.1.1.1 s.1.2.1.1.2.2 s.1.1.low.2 o.1.2.low.2
    · exact .inl (.inr hb)
    refine .inr ⟨?_, by_contra fun c => hb (.inl c), fun i t => ?_⟩
    · refine run_inv _ (fun x : PSt X × TLog O => Tidy S x.1.1 (tab K.bytes x.2)) ?_ _ _ h.1 o hm
      intro q s h o hm
      obtain ⟨o, hm', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
      exact tidy_step (u := (s.1.2.1, _)) h (mem_stepP ho hm')
    · have h1 := run_grow (w := wCall M (wSrv n 1 1)) (n := wCall M (wOuter n n 1 1) q)
        (fun x : PSt X × TLog O => size n x.1.1.1 i t) (fun q s o hm => by
          obtain ⟨o, hm', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
          exact size_stepP hm' i t) (c := wrapH (outer K lim) q s.1.1) (by
          rcases q with q | q
          exacts [Cost.map (Calls.alone ..) _, outer_calls ..]) _ o hm
      have h2 : o.1.2.low.2.length ≤ s.1.1.low.2.length + n * wStart q := by
        rcases step_announces (K := K) (lim := lim) q s.1.1 with l | ⟨e, i, t, k, ek, hk⟩
        · rw [show o.1.2.low.2 = _ from l.run _ _ o hm]; omega
        · rw [ek, coin_bind, run_sample] at hm
          obtain ⟨xs, hx, hm⟩ := (PMF.mem_support_bind_iff _ _ _).1 hm
          rw [show o.1.2.low.2 = _ from (hk xs).run _ _ o hm, e]; simp [nonces_length hx, add_comm, hn]
      have := h.2.2 i t
      dsimp only [Function.comp] at h1 this ⊢
      omega
  · intro q m s h hb
    simp only [compose, zP, run_map, run_sim, Privacy.Pr_map]
    rcases step_announces (K := K) (lim := lim) q s.1.1 with l | ⟨e, i, t, k, ek, hk⟩
    · refine (pr_eq_zero fun o hm c => ?_).trans_le zero_le
      rw [show o.1.2.low.2 = _ from l.run _ _ o hm] at c
      rcases c with c | c | ⟨p, a, c, -⟩
      exacts [hb c, c h.2.1, c a]
    · let P := (s.1.1.low.2 ++ s.1.2.1.1.1.given ++ s.1.2.1.1.1.tested ++
        s.1.2.1.1.2.2.used.filter fun u => (u.1, u.2.1) = (i, t)).map (·.2.2)
      rw [ek, coin_bind, run_sample, e, Nat.cast_one, one_mul, pr_bind_ex]
      refine le_trans (ex_mono _ (g := fun xs => if ¬ xs.Nodup ∨ ∃ x ∈ xs, x ∈ P then 1 else 0)
        fun xs _ => ?_) ?_
      · split_ifs with c
        · exact Privacy.Pr_le_one ..
        refine (pr_eq_zero fun o hm d => c ?_).le
        rw [show o.1.2.low.2 = _ from (hk xs).run _ _ o hm] at d
        rcases d with d | d | ⟨p, a, d, -, d'⟩
        · exact absurd d hb
        · by_contra c'
          simp only [not_or, not_not, not_exists, not_and] at c'
          refine d (List.nodup_append.2 ⟨List.nodup_reverse.2 (c'.1.map fun _ _ e => by simpa using e),
            h.2.1, fun a ha b hb' e => ?_⟩)
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
          exact c'.2 x hx (List.mem_map.2 ⟨b, by simp [hb'], by rw [← e]⟩)
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ((List.mem_append.1 a).resolve_right d))
          exact .inr ⟨x, hx, List.mem_map.2 ⟨(i, t, x), by rcases d' with d' | d' | d' <;> simp [d'], rfl⟩⟩
      · refine le_trans (le_of_eq (by rw [pr_eq_ex]; congr!)) ((nonces_le hi _ P).trans ?_)
        have h1 := h.2.2 i t
        have h2 := h.1.2 i t
        rw [List.countP_eq_length_filter] at h2
        have : n + P.length ≤ B := by
          simp only [P, List.length_map, List.length_append, e, size] at h1 ⊢
          rw [← hn] at h2; omega
        gcongr

end Sylvanite.Final.Uc.Wrap
