import Sylvanite.Proof.Math.Final.WorldSteps
/-! The ideal game with the named simulator is the world with late keys and the limit. -/
open ENNReal
namespace Sylvanite.Final
open Model Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type}

/-- A handler that passes the effect on is a handler of the exposed adversary. -/
theorem Model.sim_expose {M : Model Q R} {G σ α : Type} {RG : G → Type}
    (g : ∀ q : (M.E ⊕ Q) ⊕ G, σ → M.Prog (SumR (SumR M.RE R) RG q × σ))
    (h : ∀ q : Q ⊕ G, σ → Comp Q R (SumR R RG q × σ))
    (he : ∀ x s, g (.inl (.inl x)) s = (·, s) <$> ask (Q := M.E ⊕ Q) (R := SumR M.RE R) (.inl x))
    (hq : ∀ q s, g (.inl (.inr q)) s = hon (h (.inl q) s))
    (hg : ∀ q s, g (.inr q) s = hon (h (.inr q) s)) (A : M.Adv G RG α) (s : σ) :
    A.sim g s = serve h (expose A) s := by
  rw [serve_eq_drive, drive, expose, sim_subst]
  congr 1; funext q s
  rcases q with (x | q) | q
  · exact (he x s).trans (drive_alone _ _ s).symm
  · exact (hq q s).trans (drive_call (fun q s => hon (h q s)) (.inl q) s).symm
  · exact (hg q s).trans (drive_call (fun q s => hon (h q s)) (.inr q) s).symm

namespace Scheme
variable (S : Scheme Q R Leak) (L : S.Last) (X : S.ClientSim) {H : ∀ q, R q}
  {M : Model Q R} {α : Type}

/-- A step of the simulator on a call. -/
noncomputable def simH (q : SimQ) (s : S.Played X × Fn) : Comp Q R (q.Ans Leak × (S.Played X × Fn)) :=
  (fun o => (o.1, o.2, s.2)) <$> S.simCall L X q s.1

theorem simStep_call (b q s) :
    S.simStep (S.simulator (M := M) L X) b (.inr q) s = hon (S.simH L X q s) := by
  simp [simStep, simulator, simH]

/-- `idealCall` as an honest program. -/
noncomputable def idealH : ∀ q : Srv, S.Played X × Fn → Comp Q R (q.Ans Leak × (S.Played X × Fn))
  | .key src, s => S.simH L X (.key src) s
  | .corrupt i, s => S.simH L X (.corrupt i) s
  | .upkeep i, s => S.simH L X (.upkeep i) s
  | .start i t xs, s => S.simH L X (.start i t (xs.map List.length)) s
  | .finish j resp, s => S.simH L X (.finish j resp) s
  | .eval i t req, s => do
    let o ← S.simH L X (.accept i t req) s
    if !o.1.2 then pure ((o.1.1, none), o.2) else
    (fun a => ((o.1.1, some a.1), a.2)) <$> S.simH L X (.respond i t req) o.2
  | .value i t x, s => do
    let o ← S.simH L X (.permit i t x.length) s
    if !o.1.2 then pure ((o.1.1, none), o.2) else
    (fun a => ((o.1.1, some a.1), o.2.1, a.2)) <$> Comp.coin (S.rand (i, t, x) o.2.2)
  | .check i t x y, s => do
    let o ← S.simH L X (.permit i t x.length) s
    let a ← Comp.coin (S.rand (i, t, x) o.2.2)
    let v := o.1.2 && decide (a.1 = y)
    (fun r => ((r.1, v), r.2)) <$> S.simH L X (.verdict i t x.length y.length v) (o.2.1, a.2)
  | .session i t xs shown, s => do
    let o ← S.simH L X (.session i t (xs.map List.length)) s
    if !(o.1.2.2.2 && shown) then pure ((o.1.1, o.1.2.1, o.1.2.2.1, none), o.2) else
    (fun a => ((o.1.1, o.1.2.1, o.1.2.2.1, some a.1), o.2.1, a.2)) <$>
      Comp.coin (S.rands i t xs o.2.2)

theorem idealCall_eq (b q s) :
    S.idealCall (S.simulator (M := M) L X) b q s = hon (S.idealH L X q s) := by
  cases q <;> simp only [idealCall, idealH, simStep_call, hon_bind, hon_map, hon_coin,
    apply_ite (hon (M := M)), pure_def, hon_pure] <;> rfl

open Classical in
noncomputable def hashH (b : Book) (q : Q) (s : S.Played X × Fn) : Comp Q R (R q × (S.Played X × Fn)) := do
  let r ← ask q
  let some (nm, t, x) := L.parse q | pure (r, s)
  let some (sk, i) := S.find s.1.srv.keys s.1.names nm | pure (r, s)
  if (← L.point sk t x) = some q then
    (fun o => (o.1.elim r (L.patch q r), s.1, o.2)) <$> S.limited b (i, t, x) s.2
  else pure (r, s)

theorem simStep_hash (b q s) :
    S.simStep (S.simulator (M := M) L X) b (.inl (.inr q)) s = hon (S.hashH L X b q s) := by
  simp only [simStep, simulator, simHash, hashH, serve_map, serve_bind, serve_alone, hon_bind,
    map_bind, bind_map_left]
  congr 1; funext r
  rcases L.parse q with _ | ⟨nm, t, x⟩
  · rfl
  dsimp only
  rcases S.find s.1.srv.keys s.1.names nm with _ | ⟨sk, i⟩
  · rfl
  simp only [serve_bind, serve_alone, hon_bind, map_bind, bind_map_left]
  congr 1; funext o
  split_ifs
  · simp
  · rfl

noncomputable def idealW : ∀ q : Q ⊕ Srv, Book × S.Played X × Fn →
    Comp Q R (SumR R (Srv.Ans Leak) q × (Book × S.Played X × Fn))
  | .inl q, s => (fun o => (o.1, s.1, o.2)) <$> S.hashH L X s.1 q s.2
  | .inr q, s => (fun o => (o.1, S.note s.1 q o.1, o.2)) <$> S.idealH L X q s.2

theorem ideal_serve (A : M.Adv Srv (Srv.Ans Leak) α) (s) :
    A.sim (S.idealStep (S.simulator L X)) s = serve (S.idealW L X) (expose A) s :=
  sim_expose _ _ (fun x s => by simp [idealStep, simStep, simulator]; rfl)
    (fun q s => by simp only [idealStep, simStep_hash, idealW]; exact (hon_map ..).symm)
    (fun q s => by simp only [idealStep, idealCall_eq, idealW]; exact (hon_map ..).symm) A s

/-! ### The two handlers are related -/

variable {S L X}

set_option allowUnsafeReducibility true in
attribute [local reducible] simulated fresh

structure Mirrors (s : S.Played X × Fn) (w : S.World X) : Prop where
  keys : s.1.srv.keys = w.keys.map (·.map fun k => (k.1, k.2.1))
  names : s.1.names = w.keys.map (·.map (·.2.2))
  labels : s.1.srv.labels = w.labels
  sessions : s.1.srv.sessions.map (·.map Prod.snd) = w.sessions
  fn : s.2 = w.fn

theorem Mirrors.onKey {s w} (h : Mirrors (S := S) (X := X) s w) {β} (i) (d : β) (c) :
    (S.muted X).onKey s.1.srv i d c = (w.keys.getD i none).elim (.pure (d, s.1.srv))
      fun k => (·, s.1.srv) <$> c k.1 k.2.1 := by
  unfold Scheme.onKey
  rw [h.keys, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases w.keys[i]? with _ | _ | k <;> rfl

theorem muted_request (k : S.Key) (t lens) :
    Lift (fun o o' => o.1 = o'.1 ∧ o.2.map (fun a => (a.1, a.2.2)) = o'.2) 0
      (((S.muted X).request k.1 k.2.1 t (blanks lens)).eval H) ((S.requestW X k t lens).eval H) := by
  simp only [request, requestW, eval_bind]
  refine Lift.bind_same _ ?_
  rintro ⟨l, _ | ck⟩ -
  · exact Lift.pure ⟨rfl, rfl⟩
  have : (blanks lens).map List.length = lens := by simp [blanks, Function.comp_def]
  simp only [this, eval_map, PMF.map_comp]
  refine Lift.of_map _ _ _ ?_
  rintro ⟨l', _ | o⟩ - <;> exact ⟨rfl, rfl⟩

theorem muted_finalize (st : (S.muted X).St) (r) :
    Lift (fun o o' => o.1.1 = o'.1.1 ∧ o.1.2.isSome = o'.1.2.isSome ∧ o.2.2 = o'.2) 0
      (((S.muted X).finalize st r).eval H) ((X.finish st.2 r).eval H) := by
  obtain ⟨a, st⟩ := st
  simp only [eval_bind]
  rw [← PMF.bind_pure ((X.finish st r).eval H)]
  conv => enter [3]; rw [PMF.bind_pure]
  refine Lift.bind_same _ ?_
  rintro ⟨⟨l, _ | d⟩, st'⟩ -
  · exact Lift.pure ⟨rfl, rfl, rfl⟩
  · simp only [eval_bind]
    exact Lift.bind_left fun _ _ => Lift.pure ⟨rfl, rfl, rfl⟩

theorem eval_valsW {c : S.Cfg} (hm : c.mode ≠ .real) (K i t xs f) :
    (S.valsW L c K i t xs f).eval H = S.rands i t xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [valsW, rands, eval_bind, eval_valW hm, eval_map, ih]

theorem call_mirrors {s w} (h : Mirrors s w) (q) :
    Lift (fun o o' => o.1 = o'.1 ∧ Mirrors o.2 o'.2) 0 ((S.idealH L X q s).eval H)
      ((S.callW L X (S.late L .lim) q w).eval H) := by
  have hm : (S.late L .lim).mode ≠ .real := by simp [late]
  have up : ∀ (f : Fn) cl, Mirrors (s.1, f) { w with fn := f, claims := cl } := fun f cl =>
    ⟨h.keys, h.names, h.labels, h.sessions, rfl⟩
  cases q with
  | key src =>
    have go : ∀ srv : (S.muted X).Servers, srv.keys = s.1.srv.keys → srv.sessions = s.1.srv.sessions →
        srv.labels = src.toList ++ w.labels → Lift (fun o o' => o.1 = o'.1 ∧ Mirrors o.2 o'.2) 0
        (S.seed.bind fun seed => ((S.keyGen seed).eval H).bind fun k =>
          ((S.nameOf L (k.2.map fun k => (k.2, S.ref k.1))).eval H).map fun n =>
            (([k.1], k.2.map fun k => (k.2, S.ref k.1)), (⟨{ srv with keys := srv.keys ++ [k.2] },
              s.1.resp, s.1.names ++ [n]⟩ : S.Played X), s.2))
        (((S.gen L).eval H).map fun k => (([k.1], k.2.map fun k => (k.2.1, S.ref k.1)),
          { w with keys := w.keys ++ [k.2], labels := src.toList ++ w.labels })) := by
      intro srv h₁ h₂ h₃
      simp only [gen, eval_bind, eval_coin, PMF.bind_bind, PMF.map_bind]
      refine Lift.bind_same _ fun seed _ => Lift.bind_same _ ?_
      rintro ⟨l, _ | k⟩ -
      · simp only [nameOf, Option.map_none, Option.elim, pure_def, eval_pure, PMF.pure_map]
        exact Lift.pure ⟨rfl, by simp [h₁, h.keys], by simp [h.names], h₃, h₂ ▸ h.sessions, h.fn⟩
      · simp only [nameOf, Option.map_some, Option.elim, eval_map, PMF.map_comp]
        exact Lift.of_map _ _ _ fun n _ =>
          ⟨rfl, by simp [h₁, h.keys], by simp [h.names], h₃, h₂ ▸ h.sessions, h.fn⟩
    simp only [idealH, simH, simCall, relay, servers, callW, late]
    rcases src with _ | ⟨j, lb⟩
    · have := go s.1.srv rfl rfl h.labels
      simp [newSeed] at this ⊢
      exact this
    by_cases hl : (j, lb) ∈ w.labels
    · simp only [newSeed, h.labels, hl, if_true, Option.any_some, decide_true]
      exact Lift.pure ⟨rfl, by simp [h.keys], by simp [h.names], h.labels, h.sessions, h.fn⟩
    · simp only [newSeed, h.labels, hl, if_false, Option.any_some, decide_false, Bool.false_eq_true,
        eval_map, eval_bind, eval_coin, PMF.bind_bind, PMF.map_bind]
      refine Lift.bind_left fun m _ => ?_
      have := go { s.1.srv with masters := m.2, labels := (j, lb) :: w.labels } rfl rfl rfl
      simp [PMF.bind_map, PMF.map_comp, Function.comp_def] at this ⊢
      exact this
  | corrupt i =>
    simp only [idealH, simH, simCall, relay, servers, callW, onW, h.onKey]
    cases w.keys.getD i none <;> exact Lift.pure ⟨rfl, h⟩
  | upkeep i =>
    simp only [idealH, simH, simCall, relay, servers, callW, onW, h.onKey]
    cases w.keys.getD i none
    · exact Lift.pure ⟨rfl, h⟩
    · simp only [Option.elim, eval_map, PMF.map_comp]
      exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, h⟩
  | eval i t r =>
    have h' : ∀ x, Mirrors ({ s.1 with resp := x }, s.2) w := fun x =>
      ⟨h.keys, h.names, h.labels, h.sessions, h.fn⟩
    simp only [idealH, simH, simCall, relay, servers, callW, onW, h.onKey]
    cases w.keys.getD i none
    · exact Lift.pure ⟨rfl, h' _⟩
    · simp only [Option.elim, eval_map, eval_bind, PMF.map_comp, PMF.bind_map]
      refine Lift.bind_same _ ?_
      rintro ⟨l, _ | resp⟩ - <;> exact Lift.pure ⟨rfl, h' _⟩
  | value i t x =>
    simp only [idealH, simH, simCall, callW, onW, h.onKey]
    cases w.keys.getD i none
    · exact Lift.pure ⟨rfl, h⟩
    · simp only [Option.elim, eval_map, eval_bind, PMF.map_comp, PMF.bind_map]
      refine Lift.bind_same _ ?_
      rintro ⟨l, _ | _⟩ -
      · exact Lift.pure ⟨rfl, h⟩
      · simp only [Function.comp_def, Bool.not_true, Bool.false_eq_true, if_false, eval_map,
          eval_coin, eval_valW hm, h.fn]
        exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, up _ _⟩
  | check i t x y =>
    simp only [idealH, simH, simCall, callW, onW, h.onKey, eval_bind, eval_valW hm]
    cases e : w.keys.getD i none
    · simp only [Option.elim, eval_map, eval_pure, PMF.pure_map, PMF.pure_bind, eval_coin, h.fn,
        h.onKey, e]
      exact Lift.bind_same _ fun a _ => Lift.pure ⟨by simp, up _ _⟩
    · simp only [Option.elim, eval_map, eval_bind, eval_coin, PMF.map_comp, PMF.bind_map,
        Function.comp_def, h.fn, h.onKey, e]
      rw [PMF.bind_comm]
      exact Lift.bind_same _ fun a _ => Lift.bind_same _ fun o _ =>
        Lift.of_map _ _ _ fun _ _ => ⟨rfl, up _ _⟩
  | session i t xs shown =>
    simp only [idealH, simH, simCall, relay, servers, callW, onW, h.onKey]
    cases w.keys.getD i none
    · exact Lift.pure ⟨rfl, h⟩
    simp only [Option.elim, eval_map, eval_bind, PMF.map_comp, PMF.bind_map, session, PMF.bind_bind]
    rw [← add_zero 0]
    refine (muted_request _ t _).bind ?_
    rintro ⟨l, _ | ⟨req, st⟩⟩ - ⟨_, _⟩ - ⟨rfl, rfl⟩
    · simp only [pure_def, eval_pure, PMF.pure_bind]; exact Lift.pure ⟨rfl, h⟩
    simp only [Option.map_some, eval_bind, PMF.bind_bind]
    refine Lift.bind_same _ ?_
    rintro ⟨l₂, _ | resp⟩ -
    · simp only [pure_def, eval_pure, PMF.pure_bind]; exact Lift.pure ⟨rfl, h⟩
    simp only [eval_bind, PMF.bind_bind]
    refine Lift.bind_same _ ?_
    rintro ⟨⟨l₃, _ | d⟩, _⟩ -
    · simp only [pure_def, eval_pure, PMF.pure_bind]; exact Lift.pure ⟨rfl, h⟩
    simp only [eval_bind, PMF.bind_bind]
    refine Lift.bind_left fun _ _ => ?_
    simp only [pure_def, eval_pure, PMF.pure_bind, Function.comp_def, if_true, Option.isSome_some]
    split_ifs
    · exact Lift.pure ⟨rfl, h⟩
    · simp only [eval_map, eval_coin, eval_valsW hm, h.fn]
      exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, up _ _⟩
  | start i t xs =>
    simp only [idealH, simH, simCall, relay, servers, callW, onW, h.onKey]
    cases w.keys.getD i none
    · exact Lift.pure ⟨rfl, h.keys, h.names, h.labels, by simp [← h.sessions], h.fn⟩
    simp only [Option.elim, eval_map, eval_bind, PMF.map_comp, PMF.bind_map, PMF.map_bind,
      Function.comp_def, pure_def, eval_pure, PMF.pure_map]
    refine Lift.map_iff ((muted_request _ t _).mono ?_ le_rfl)
    rintro ⟨l, _ | o⟩ ⟨_, _⟩ ⟨rfl, rfl⟩ <;>
      exact ⟨rfl, h.keys, h.names, h.labels, by simp [← h.sessions], h.fn⟩
  | finish j r =>
    simp only [idealH, simH, simCall, relay, servers, callW, ← h.sessions, List.getElem?_map]
    rcases s.1.srv.sessions[j]? with _ | _ | st
    · exact Lift.pure ⟨rfl, h⟩
    · exact Lift.pure ⟨rfl, h⟩
    simp only [Option.map_some, eval_map, PMF.map_comp]
    refine Lift.map_iff ((muted_finalize st r).mono ?_ le_rfl)
    rintro o o' ⟨e₁, e₂, e₃⟩
    exact ⟨by simp [e₁, e₂], h.keys, h.names, h.labels, by simp [List.map_set, e₃], h.fn⟩

theorem hash_mirrors {s w} (h : Mirrors s w) (q) :
    Lift (fun o o' => o.1 = o'.1 ∧ Mirrors o.2 o'.2 ∧ o'.2.book = w.book) 0
      ((S.hashH L X w.book q s).eval H) ((S.hashW L X (S.late L .lim) q w).eval H) := by
  have up : ∀ f : Fn, Mirrors (s.1, f) { w with fn := f } := fun f =>
    ⟨h.keys, h.names, h.labels, h.sessions, rfl⟩
  rw [eval_hashW]
  simp only [hashH, eval_bind, eval_ask, PMF.pure_bind, h.keys, h.names, late, id]
  rcases L.parse q with _ | ⟨nm, t, x⟩
  · exact Lift.pure ⟨rfl, h, rfl⟩
  simp only [Option.bind_some]
  rw [← look]
  rcases e : look w.keys nm with _ | ⟨sk, i⟩
  · exact Lift.pure ⟨rfl, h, rfl⟩
  simp only [Option.map_some, Option.elim, eval_bind]
  refine Lift.bind_same _ ?_
  rintro (_ | q') -
  · simp only [reduceCtorEq, if_false]; exact Lift.pure ⟨rfl, h, rfl⟩
  by_cases hq : q' = q
  · subst hq
    have hit : Taken L H .lim false q' q' := by simp [Taken]
    obtain ⟨pk, hk⟩ := look_some e
    simp only [if_true, limited, h.fn, eval_map]
    have live : ¬ (w.keys.getD i none).isNone := by simp only [hk]; simp
    split_ifs with h₁ h₂
    · have hp : S.pay w (i, t, x) = (true, w.fn) := (if_neg live).trans (if_pos h₁)
      rw [tailW_rand hit (by simp [hp]), hp, flagW_false, eval_map, eval_coin, PMF.map_comp]
      exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, up _, rfl⟩
    · have hp : S.pay w (i, t, x) = (true, _) :=
        (if_neg live).trans ((if_neg h₁).trans (if_pos h₂))
      rw [tailW_rand hit (by simp [hp]), hp, flagW_false, eval_map, eval_coin, PMF.map_comp]
      exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, up _, rfl⟩
    · have hp : S.pay w (i, t, x) = (false, _) :=
        (if_neg live).trans ((if_neg h₁).trans (if_neg h₂))
      rw [tailW_stop hit (by simp [hp]), hp, flagW_false, pure_def, eval_pure, PMF.pure_map]
      exact Lift.pure ⟨rfl, up _, rfl⟩
  · dsimp only
    rw [if_neg (by simpa using hq), tailW_miss (m := .lim) (by simpa [Taken] using hq), flagW_false]
    exact Lift.pure ⟨rfl, h, rfl⟩

theorem ideal_world {ok} (hM : M.Pointwise ok) (A : M.Adv Srv (Srv.Ans Leak) α) :
    S.ideal (S.simulator L X) A = M.run (Prod.fst <$> S.world L X (S.late L .lim) A) := by
  rw [ideal, ideal_serve, world]
  refine hM.run_eq fun H _ τ e t => ?_
  refine (congrArg _ (congrArg _ (at_serve H e t _ _ _))).symm.trans
    (Eq.trans ?_ (congrArg _ (congrArg _ (at_serve H e t _ _ _))))
  refine serve_fst_eq (M := M) e t (fun s w => s.1 = w.book ∧ Mirrors s.2 w) ?_ _
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rintro (q | q) ⟨b, s⟩ w ⟨rfl, h⟩ <;> simp only [idealW, stepW, eval_map]
  · refine Lift.congr (eval_map ..) rfl ?_
    exact Lift.map_left ((hash_mirrors h q).mono (fun a b x => ⟨x.1, x.2.2.symm, x.2.1⟩) le_rfl)
  · refine Lift.congr (eval_map ..) rfl ?_
    exact Lift.map_iff ((call_mirrors h q).mono (fun a b x => ⟨x.1, by rw [x.1],
      x.2.keys, x.2.names, x.2.labels, x.2.sessions, x.2.fn⟩) le_rfl)

end Scheme
end Sylvanite.Final
