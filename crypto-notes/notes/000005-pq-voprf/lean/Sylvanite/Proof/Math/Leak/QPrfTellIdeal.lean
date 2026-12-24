import Sylvanite.Spec.Leak.RedTell
import Sylvanite.Proof.Math.Quantum.PrfOuter
import Sylvanite.Proof.Math.Quantum.PrfPwIdeal
/-! Completing the leakage in the adversary or in the simulator gives the same ideal world. -/
open ENNReal
namespace Sylvanite.Final.Retell
open Model Scheme
open Quantum hiding hon
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak Leak' α β : Type}
  (ρ : Retell Q R Leak Leak') {M : Model Q R} {M' : Model Q' R'}

def frontAll : ∀ q : SI M, Keys Leak → Comp (SI M) (SA Leak M) (SA Leak' M q × Keys Leak)
  | .inl (.inl e), s => (·, s) <$> ask (Q := SI M) (R := SA Leak M) (.inl (.inl e))
  | .inl (.inr q), s => raise (ρ.front (.inl q) s)
  | .inr q, s => raise (ρ.front (.inr q) s)

/-- `sim` for any simulator. -/
def simulator (Y : Simulator M M' Leak) : Simulator M M' Leak' where
  σ := Keys Leak × Y.σ
  init := ([], Y.init)
  step q s := (fun o => (o.1.1, o.1.2, o.2)) <$> (ρ.frontAll q s.1).sim Y.step s.2

def frontT (x : Tk × SI M) (s : Keys Leak) : Tkd Leak M (SA Leak' M x.2 × Keys Leak) :=
  tagged x.1 (ρ.frontAll x.2 s)

variable {S : Scheme Q R Leak} {S' : Scheme Q R Leak'}

theorem back_told (hn : S'.nOut = S.nOut) (Y : Simulator M M' Leak) (F x) (s : Keys Leak × Y.σ × Fn) :
    S'.back (ρ.simulator Y) F x ((s.1, s.2.1), s.2.2) =
      (fun o => (o.1, (o.2.1, o.2.2.1), o.2.2.2)) <$>
        ((fun o => (o.1.1, o.1.2, o.2)) <$> (ρ.frontT x s.1).sim (S.back Y F) s.2) := by
  have e : S'.limitedO (M' := M') = S.limitedO := by
    funext b p f; simp only [limitedO, hn]
  simp only [back, simStepO, simulator, frontT, tagged, sim_subst, under, sim_ask, wrap_eq, fix,
    sim_map, sim_sim, subst_map, subst_sim, e]
  simp only [map_def, bind_assoc', pure_bind']

theorem abs_told (hr : S'.reqId = S.reqId) (F) (q : (M.E ⊕ Q) ⊕ Srv) (s : Keys Leak × Book) :
    (fun o => (o.1.1, o.1.2, o.2)) <$> (S'.absStep F q s.2).sim ρ.frontT s.1 =
      (fun o => (o.1, o.2.swap)) <$> ((fun o => (o.1.1, o.1.2, o.2)) <$>
        (wrapH ρ.step q s.1).sim (S.absStep F) s.2) := by
  rcases q with (e | q) | q
  · rfl
  · rfl
  cases q <;> simp only [wrapH, step, absStep, absCall, srv, call, sim_bind, sim_map, sim_ask,
    sim_hon, under, frontT, frontAll, front, tagged, raise, Scheme.inner, subst_map, subst_bind, subst_ask,
    note, hr] <;> simp only [map_def, bind_assoc', pure_bind', Prod.swap]
  case eval =>
    congr 1; funext o
    cases h : o.2 <;> simp [hr, frontT, frontAll, front, tagged, raise, Scheme.inner, under, map_def]
  case value => congr 1; funext γ; congr 1; funext o; cases h : o.2 <;> simp
  all_goals rfl

variable (hn : S'.nOut = S.nOut) (ho : S'.out = S.out) (hr : S'.reqId = S.reqId)
include hn ho hr

theorem ideal_tell (Y : Simulator M M' Leak) (A : M.Adv Srv (Srv.Ans Leak') α) :
    S'.ideal (ρ.simulator Y) A = S.ideal Y (ρ.tell [] A) := by
  have h : ∀ F, Prod.fst <$> fix F (S'.idealO (ρ.simulator Y) A) =
      Prod.fst <$> fix F (S.idealO Y (ρ.tell [] A)) := fun F => by
    rw [fix_idealO, fix_idealO]
    have e1 := sim_map_state (h := S'.back (ρ.simulator Y) F)
      (fun s : Keys Leak × Y.σ × Fn => ((s.1, s.2.1), s.2.2)) (ρ.back_told hn Y F)
      (Prod.fst <$> A.sim (S'.absStep F) {}) ([], Y.init, {})
    have b : Prod.fst <$> (Prod.fst <$> A.sim (S'.absStep F) {}).sim ρ.frontT [] =
        Prod.fst <$> (ρ.tell [] A).sim (S.absStep F) {} := by
      rw [tell, wrap_eq, sim_map, sim_map, sim_sim, sim_sim]
      have := sim_map_state (Prod.swap (α := Keys Leak) (β := Book))
        (h := fun x s => (fun o => (o.1.1, o.1.2, o.2)) <$> (S'.absStep F x s.1).sim ρ.frontT s.2)
        (fun x s => ρ.abs_told hr F x s) A ([], {})
      erw [this]
      simp only [Functor.map_map]
    refine (congrArg _ e1).trans ?_
    rw [← b]
    generalize (Prod.fst <$> A.sim (S'.absStep F) {} : Tkd Leak' M α) = c
    rw [sim_map, sim_sim]
    simp only [Functor.map_map]
  rw [ideal_eq, ideal_eq, show S'.lazyFn M' = S.lazyFn M' by unfold lazyFn; rw [ho]]
  congr 1; funext m
  have e : ∀ F (E : α → Prop), Pr ((S'.idealO (ρ.simulator Y) A).run (fixedFn M' F) m) (E ·.1.1) =
      Pr ((S.idealO Y (ρ.tell [] A)).run (fixedFn M' F) m) (E ·.1.1) := fun F E => by
    have := congrArg (fun c => Pr (c.run M'.step m) (E ·.1)) (h F)
    simpa only [run_map, Privacy.Pr_map, run_fix] using this
  refine close_zero fun E => ?_
  simp only [Privacy.Pr_map, add_zero]
  exact ⟨S.lazyFn_le (E := fun o : α × _ => E o.1) (E' := fun o : α × _ => E o.1) m fun F _ => (e F E).le,
    S.lazyFn_le (E := fun o : α × _ => E o.1) (E' := fun o : α × _ => E o.1) m fun F _ => (e F E).ge⟩

theorem hard {A : M.Adv Srv (Srv.Ans Leak') α} {E p} (h : S'.Hard A E p) :
    S.Hard (ρ.tell [] A) E p := fun M' Y => ρ.ideal_tell hn ho hr Y A ▸ h M' (ρ.simulator Y)

omit hn ho hr

theorem cor_front (q s) (hq : wCor q = 0) : (ρ.front q s).Cost wCor 0 := by
  have hs : ∀ {γ} (c : Comp Q R γ), (hashed c : Front R Leak γ).Cost wCor 0 := fun c =>
    Cost.subst (w := fun _ => 0) (w' := wCor) (fun q => Cost.ask (Sum.inl q)) (Cost.zero c)
  rcases q with q | q
  · exact (Cost.ask _).map _
  cases q
  case corrupt => cases hq
  case permit => exact Cost.bind (m := 0) (hs _) fun _ => (Cost.ask _).map _
  all_goals exact (Cost.ask _).map _

theorem steady {N : Reg Q} {X : QSim R R' N Leak} (h : X.Steady) : (ρ.sim X).Steady := fun q s hq => by
  have w : wCor q = 0 := by
    rcases q with q | q
    · rfl
    cases q <;> first | rfl | exact (hq _ rfl).elim
  have : ∀ {γ} {c : Front R Leak γ} {n}, c.Cost wCor n → n = 0 → ∀ t,
      (c.sim X.call t).Ends fun o => X.corrupt o.2 = X.corrupt t := fun hc => by
    induction hc with
    | pure => exact fun _ _ => .pure _ rfl
    | sample p k n _ ih => exact fun e t => .sample _ _ fun b => ih b e t
    | query x k n _ ih =>
      intro e t
      refine (h x t ?_).bind fun o ho => ho ▸ ih _ (by omega) _
      rintro i rfl; simp [wCor] at e
  exact (this (ρ.cor_front q s.1 w) rfl s.2).bind fun o ho => .pure _ ho

section
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q']
  [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)] {N : Reg Q} {X : QSim R R' N Leak}

theorem exec_front (h : X.Steady) (q a s ψ) :
    X.exec (X.corrupt s) ((ρ.front q a).sim X.call s) ψ = (fun o => ((o.1, o.2.1), o.2.2)) <$>
      (raise (M := qrom R N) (ρ.front q a)).sim X.stp (s, ψ) := by
  by_cases hq : wCor q = 0
  · have := QSim.exec_sim h (ρ.cor_front q a hq) .pure s ψ
    rwa [bind_pure'] at this
  obtain ⟨i, rfl⟩ : ∃ i, q = .inr (.corrupt i) := by
    rcases q with q | q
    · exact (hq rfl).elim
    cases q <;> first | exact ⟨_, rfl⟩ | exact (hq rfl).elim
  simp only [front, raise, Scheme.inner, map_def, subst_bind, subst_ask, sim_bind, sim_ask, QSim.exec_bind,
    QSim.stp_call, bind_assoc', pure_bind']
  rfl

include hn ho hr in
theorem ideal_sim (hX : X.Steady) (A : (qrom R N).Adv Srv (Srv.Ans Leak') α) :
    S'.ideal (ρ.sim X).simulator A = S.ideal X.simulator (ρ.tell [] A) := by
  rw [← ρ.ideal_tell hn ho hr]
  refine S'.ideal_iso (X := ρ.simulator X.simulator) (fun s => ((s.1, s.2.1), s.2.2)) rfl ?_ A
  rintro (((I | q) | q) | q) ⟨a, s, ψ⟩
  · refine (congrArg (· >>= _) (X.exec_map ..)).trans ?_
    refine Eq.trans ?_ (congrArg (fun c => _ <$> _ <$> c) ((sim_map X.stp ..).trans
      (congrArg (_ <$> ·) (sim_ask X.stp ..)))).symm
    refine (bind_assoc' ..).trans (Eq.symm ?_)
    iterate 3 refine (bind_assoc' ..).trans ?_
    refine congrArg (_ >>= ·) (funext fun o => ?_)
    exact (bind_assoc' ..).trans rfl
  · refine (congrArg (· >>= _) (X.exec_map ..)).trans ?_
    refine Eq.trans ?_ (congrArg (fun c => _ <$> _ <$> c) ((sim_map X.stp ..).trans
      (congrArg (_ <$> ·) (sim_ask X.stp ..)))).symm
    refine (bind_assoc' ..).trans (Eq.symm ?_)
    iterate 3 refine (bind_assoc' ..).trans ?_
    rfl
  all_goals
    refine (congrArg (· >>= _) ((QSim.exec_bind (X₀ := X) ..).trans
      (congrArg (· >>= _) (ρ.exec_front hX _ a s ψ)))).trans ?_
    iterate 2 refine (bind_assoc' ..).trans ?_
    refine Eq.symm ((bind_assoc' ..).trans ?_)
    rfl
end

theorem wrap_newKeys (u s) : wrap ρ.step (newKeys (M := M) u) s =
    (fun m => (m.map ρ.given, s ++ m)) <$> newKeys u := by
  induction u with
  | zero => simp [newKeys]
  | succ u ih =>
    simp only [newKeys, srv, wrap_bind, ih, bind_map_left, wrap_map, wrap_call, step, map_bind,
      Functor.map_map, List.map_append, List.append_assoc, List.map_cons, List.map_nil]

theorem tell_newKeys (u) (A₁ : Keys Leak' → M.Adv Srv (Srv.Ans Leak') α) :
    ρ.tell [] (newKeys u >>= A₁) = newKeys u >>= ρ.after A₁ := by
  simp only [tell, wrap_bind, wrap_newKeys, bind_map_left, map_bind, List.nil_append]
  rfl

theorem tell_corrupts (s) (l : List ℕ) (rest : _ → M.Adv Srv (Srv.Ans Leak') α) :
    ρ.tell s (l.mapM (fun j => srv (.corrupt j)) >>= rest) =
      l.mapM (fun j => srv (.corrupt j)) >>= fun secs => ρ.tell s (rest secs) := by
  have : wrap ρ.step (l.mapM fun j => srv (M := M) (.corrupt j)) s =
      (·, s) <$> l.mapM fun j => srv (.corrupt j) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      have c : wrap ρ.step (srv (M := M) (.corrupt j)) s = (·, s) <$> srv (.corrupt j) := wrap_call ..
      simp only [List.mapM_cons, wrap_bind, c, ih, bind_map_left, map_bind]
      rfl
  simp only [tell, wrap_bind, this, bind_map_left, map_bind]

theorem calls_tell {A : M.Adv Srv (Srv.Ans Leak') α} {w n} (h : Calls A w n) (s) :
    Calls (ρ.tell s A) w n := by
  refine (Calls.wrap (fun q s => ?_) h s).map _
  cases q
  case value => exact ((Calls.alone _ w).bind fun _ => (Calls.call w _).map _).mono (by simp)
  case check => exact ((Calls.alone _ w).bind fun _ => (Calls.call w _).map _).mono (by simp)
  all_goals exact (Calls.call w _).map _

theorem cost_looked {w c} (h : ∀ r t n, (ρ.look r t n).Cost w c) (s i t n) :
    (ρ.looked s i t n).Cost w c := by
  unfold looked; cases (s.getD i ([], none)).2
  exacts [.pure .., (h ..).map _]

theorem hashes_tell {c qH qF qV} (hc : ∀ r t n, (ρ.look r t n).QBound c)
    {A : M.Adv Srv (Srv.Ans Leak') α} (h : Model.Hashes A qH) (hF : Calls A Srv.wValue qF)
    (hV : Calls A Srv.wCheck qV) (s) : Model.Hashes (ρ.tell s A) (qH + c * (qF + qV)) := by
  refine (Model.Hashes.wrap (fun q s => ?_) h ((hF.add hV).smul c) s).map _
  have l := fun i t n => Model.Hashes.hon (M := M) (RG := Srv.Ans Leak) (ρ.cost_looked hc s i t n)
  cases q
  case value =>
    exact ((l ..).bind (m := 0) fun _ => (Model.Hashes.call _).map _).mono
      (by simp [Srv.wValue, Srv.wCheck])
  case check =>
    exact ((l ..).bind (m := 0) fun _ => (Model.Hashes.call _).map _).mono
      (by simp [Srv.wValue, Srv.wCheck])
  all_goals exact ((Model.Hashes.call _).map _).mono (Nat.zero_le _)

theorem liftT_tell {τ} {M₁ : Model Q R} {f : ∀ x : M.E ⊕ Q, τ → M₁.Prog (SumR M.RE R x × τ)} {w}
    (h : ∀ r t n, (ρ.look r t n).Cost w 0)
    (hf : ∀ {β} (c : Comp Q R β), c.Cost w 0 → ∀ t, (hon c : M.Prog β).sim f t = (·, t) <$> hon c)
    (s) (A : M.Adv Srv (Srv.Ans Leak') α) (t) :
    Prod.fst <$> (ρ.tell s A).sim (liftT f) t = ρ.tell s (Prod.fst <$> A.sim (liftT f) t) := by
  have sv : ∀ q t, (srv q : M.Adv Srv (Srv.Ans Leak) _).sim (liftT f) t = (·, t) <$> srv q :=
    liftT_call
  have step : ∀ q s t, (ρ.step (M := M) q s).sim (liftT f) t = (·, t) <$> ρ.step (M := M₁) q s :=
    fun q s t => by
      cases q <;> simp only [Retell.step, sim_map, sim_bind, sv, liftT_alone,
        hf _ (ρ.cost_looked h ..), alone_map, bind_map_left, Functor.map_map, _root_.map_bind]
  simp only [tell, sim_map, liftT_wrap step, Functor.map_map, wrap_map]

end Sylvanite.Final.Retell
