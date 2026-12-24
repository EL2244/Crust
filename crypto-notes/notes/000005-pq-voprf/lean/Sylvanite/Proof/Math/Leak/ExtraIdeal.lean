import Sylvanite.Spec.Leak.ExtraClaims
import Sylvanite.Proof.Math.Leak.ExtraServers
import Sylvanite.Proof.Math.Final.IdealFn
/-! The ideal world with completed leakage is the ideal world of the told adversary. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Tell
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak Leak' : Type} {M : Model Q R} {M' : Model Q' R'}
  {H : ∀ q, R q} {E : View → Comp Q R (Leak → Leak')} {e : View → Leak → Leak'} {α : Type}
  {S : Scheme Q R Leak}

variable (E M) in
def first : ∀ q : Srv, Srvs → M.Adv Srv (Srv.Ans Leak) (q.Ans Leak' × Srvs)
  | .eval i t req, s => do
    let f ← alone (hon (E (.request (Srvs.key s i).1 t req)))
    (fun r => ((fill [f] r.1, r.2), s)) <$> call (RG := Srv.Ans Leak) (.eval i t req)
  | q, s => srv.tell E M q s

theorem first_eval (i t req s) : first M E (.eval i t req) s =
    alone (hon (E (.request (Srvs.key s i).1 t req))) >>= fun f =>
    (fun r => ((fill [f] r.1, r.2), s)) <$> call (RG := Srv.Ans Leak) (.eval i t req) := rfl

theorem first_other (q) (s : Srvs) (h : q.wEval = 0) : first M E q s = call (RG := Srv.Ans Leak) q >>= fun r =>
    alone (hon ((srv.views q r s).mapM E)) >>= fun fs =>
      (Comp.pure (srv.attach q fs r, srv.next q r s) : M.Adv _ _ (q.Ans Leak' × Srvs)) := by
  cases q <;> first | rfl | cases h

theorem toldFirst_eq (A : M.Adv Srv (Srv.Ans Leak') α) :
    toldFirst E A = Prod.fst <$> wrap (first M E) A ([], []) := by
  unfold toldFirst; congr 2

/-! ### The real world -/

theorem first_fixed (hM : M.Fixed H) (hE : ∀ v, Gives H (E v) (e v)) {σ}
    (g : ∀ q, σ → M.Prog (Srv.Ans Leak q × σ)) (q s t) :
    (through (first M E) g q s).run M.step t = (through (srv.tell E M) g q s).run M.step t := by
  cases q with
  | eval i t' r =>
    refine Eq.trans ?_ (srv.run_through hM hE g _ s t).symm
    have : _ = _ := hE (.request (Srvs.key s.1 i).1 t' r)
    simp only [through, first_eval, drive_bind, drive_alone, drive_map, drive_call, run_map, run_bind, hM.hon, this,
      PMF.pure_map, PMF.pure_bind, PMF.map_comp]
    rfl
  | _ => rfl

theorem first_real_fixed (hM : M.Fixed H) (hE : ∀ v, Gives H (E v) (e v)) (A : M.Adv Srv (Srv.Ans Leak') α) :
    S.real (srv.told E A) = S.real (toldFirst E A) := by
  simp only [real, serve_eq_drive, toldFirst_eq, srv.told_eq, drive_map, drive_wrap, run_map', PMF.map_comp]
  congr 1
  simp only [run_def, run_drive]
  congr 1; funext m
  congr 3; funext q s
  cases q with
  | inl q => rfl
  | inr q => exact congrArg (PMF.map _) (first_fixed hM hE _ q s.1 s.2).symm

theorem real_toldFirst {ok : (∀ q, R q) → Prop} (hM : M.Pointwise ok)
    (hE : ∀ H, ok H → ∃ e : View → Leak → Leak', ∀ v, Gives H (E v) (e v))
    (A : M.Adv Srv (Srv.Ans Leak') α) : (S.addLeak E).real A = S.real (toldFirst E A) :=
  (real_told hM hE A).trans <| hM.run_eq fun H h _ x t => (hE H h).elim fun _ hE => by
    have := first_real_fixed (S := S) (M := M.at H x t) (.at x t) hE A
    have e1 : toldFirst (M := M) E A = toldFirst (M := M.at H x t) E A := by
      rw [toldFirst_eq, toldFirst_eq, Extra.at_wrap (H := H) x t]
      congr 2
    unfold real at this
    rw [Extra.at_serve (H := H) x t, Extra.at_serve (H := H) x t, Extra.at_told (H := H) x t, e1]
    exact this

/-! ### The ideal world -/

theorem run_sim_state {G G' σ τ μ : Type} {RG : G → Type} {RG' : G' → Type}
    {h : ∀ q, τ → Comp G' RG' (RG q × τ)} {h' : ∀ q, σ → Comp G' RG' (RG q × σ)} (φ : σ → τ)
    (g : ∀ q, μ → PMF (RG' q × μ))
    (e : ∀ q s m, (h q (φ s)).run g m = ((h' q s).run g m).map fun o => ((o.1.1, φ o.1.2), o.2))
    (c : Comp G RG α) (s m) :
    (c.sim h (φ s)).run g m = ((c.sim h' s).run g m).map fun o => ((o.1.1, φ o.1.2), o.2) := by
  induction c generalizing s m with
  | pure a => simp [PMF.pure_map]
  | query q k ih => simp only [sim_query, run_bind, e, PMF.map_bind, PMF.bind_map, Function.comp_def, ih]
  | sample p k ih => simp only [sim_sample, run_sample, PMF.map_bind, ih]

variable (Y : Simulator M M' Leak)

theorem sim_hon (c : Comp Q R α) (b y f) :
    (alone (hon c) : M.Adv Srv (Srv.Ans Leak) α).sim (S.idealStepO Y) (b, y, f) =
      (fun o => (o.1.1, b, o.1.2, o.2)) <$>
        wrap (S.limitedO b) (c.sim (fun q => Y.step (.inl (.inr q))) y) f := by
  induction c generalizing y f with
  | pure a => rfl
  | query q k ih =>
    rw [← ask_bind, hon_bind, alone_bind, sim_bind, sim_bind, wrap_bind, hon_ask, alone_ask, sim_ask, sim_ask]
    simp only [idealStepO, simStepO, map_def, bind_assoc', pure_bind']
    congr 1; funext o
    simpa only [map_def] using ih o.1.1 o.1.2 o.2
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun x => ih x y f)

theorem run_readsFn (F : Triple → Bytes) (i t xs m) :
    (readsFn i t xs : FnProg M' _).run (fixedFn M' F) m = PMF.pure (xs.map fun x => F (i, t, x), m) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [readsFn, readFn, call, fixedFn, ih, PMF.pure_map]

theorem run_readFn' (F : Triple → Bytes) (p m) :
    (readFn p : FnProg M' _).run (fixedFn M' F) m = PMF.pure (F p, m) := run_ask ..

abbrev regroup (s : Srvs × Book × Y.σ × Fn) : Book × (Y.addLeak E).σ × Fn := (s.2.1, (s.2.2.1, s.1), s.2.2.2)

set_option linter.unusedSimpArgs false in
theorem ideal_step (light : ∀ v, v.weight = 0 → ∃ f, E v = pure f) (F : Triple → Bytes) (q s m) :
    ((S.addLeak E).idealStepO (Y.addLeak E) q (regroup Y s)).run (fixedFn M' F) m =
      (((fun o => (o.1.1, o.1.2, o.2)) <$> (wrapH (first M E) q s.1).sim (S.idealStepO Y) s.2).run
        (fixedFn M' F) m).map fun o => ((o.1.1, regroup Y o.1.2), o.2) := by
  obtain ⟨τ, b, y, f⟩ := s
  have lim : (S.addLeak E).limitedO (M' := M') = S.limitedO := rfl
  rcases q with q | q
  · simp only [idealStepO, simStepO, wrapH, Simulator.addLeak, lim, alone_ask, sim_map, sim_ask, wrap_map, run_map,
      PMF.map_comp]
    rfl
  have sc : ∀ (q : Srv) s, (call q : M.Adv Srv (Srv.Ans Leak) _).sim (S.idealStepO Y) s =
    S.idealStepO Y (.inr q) s := fun q s => sim_ask ..
  have one : ∀ v, [v].mapM E = (fun f => [f]) <$> E v := fun v => by
    simp only [List.mapM_cons, List.mapM_nil, map_def, bind_assoc', pure_bind']; rfl
  cases q with
  | check i t x z =>
    obtain ⟨g, hg⟩ := light (.value t.length x.length) rfl
    have hg' : [View.value t.length x.length].mapM E = Comp.pure [g] := by rw [one, hg]; rfl
    rw [wrapH, first_other _ _ rfl]
    simp only [idealStepO, idealCallO, simStepO, wrapH, Simulator.addLeak, Simulator.complete, lim, sc, sim_bind, sim_map, sim_hon, wrap_bind, wrap_map, run_bind, run_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, PMF.bind_bind, Function.comp_def, sim_pure, run_pure, run_readFn', run_readsFn, PMF.pure_bind, PMF.pure_map, hg', wrap_pure]
    rfl
  | eval i t r =>
    rw [wrapH, first_eval]
    simp only [idealStepO, idealCallO, simStepO, wrapH, Simulator.addLeak, Simulator.complete, lim, sc, sim_bind, sim_map, sim_hon, wrap_bind, wrap_map, run_bind, run_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, PMF.bind_bind, Function.comp_def, sim_pure, run_pure, run_readFn', run_readsFn, PMF.pure_bind, PMF.pure_map, one]
    congr 1; funext a; congr 1; funext a₁
    split_ifs <;> simp only [run_map, run_pure, PMF.map_comp, PMF.pure_map] <;> rfl
  | session i t xs v =>
    rw [wrapH, first_other _ _ rfl]
    simp only [idealStepO, idealCallO, simStepO, wrapH, Simulator.addLeak, Simulator.complete, lim, sc, sim_bind, sim_map, sim_hon, wrap_bind, wrap_map, run_bind, run_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, PMF.bind_bind, Function.comp_def, sim_pure, run_pure, run_readFn', run_readsFn, PMF.pure_bind, PMF.pure_map]
    congr 1; funext a
    split_ifs <;> simp only [run_map, run_pure, run_readsFn, PMF.pure_map, PMF.pure_bind, sim_hon, PMF.bind_map] <;> rfl
  | value i t x =>
    rw [wrapH, first_other _ _ rfl]
    simp only [idealStepO, idealCallO, simStepO, wrapH, Simulator.addLeak, Simulator.complete, lim, sc, sim_bind, sim_map, sim_hon, wrap_bind, wrap_map, run_bind, run_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, PMF.bind_bind, Function.comp_def, sim_pure, run_pure, run_readFn', run_readsFn, PMF.pure_bind, PMF.pure_map]
    congr 1; funext a
    split_ifs <;> simp only [run_map, run_pure, run_readFn', PMF.pure_map, PMF.pure_bind, sim_hon, PMF.bind_map] <;> rfl
  | corrupt i =>
    rw [wrapH, first_other _ _ rfl]
    simp only [idealStepO, idealCallO, simStepO, wrapH, Simulator.addLeak, Simulator.complete, lim, sc, sim_bind, sim_map, sim_hon, wrap_bind, wrap_map, run_bind, run_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, PMF.bind_bind, Function.comp_def, sim_pure, run_pure, run_readFn', run_readsFn, PMF.pure_bind, PMF.pure_map]
    simp only [PMF.map]; congr 1; funext a
    refine Eq.symm (Eq.trans (congrArg (PMF.bind · _)
      (show _ = PMF.pure ((([], a.1.1.2), a.1.2), a.2) from rfl)) ?_)
    rw [PMF.pure_bind]; rfl
  | _ =>
    rw [wrapH, first_other _ _ rfl]
    simp only [idealStepO, idealCallO, simStepO, wrapH, Simulator.addLeak, Simulator.complete, lim, sc, sim_bind, sim_map, sim_hon, wrap_bind, wrap_map, run_bind, run_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, PMF.bind_bind, Function.comp_def, sim_pure, run_pure, run_readFn', run_readsFn, PMF.pure_bind, PMF.pure_map]
    rfl

theorem ideal_toldFirst (light : ∀ v, v.weight = 0 → ∃ f, E v = pure f) (A : M.Adv Srv (Srv.Ans Leak') Bool) :
    (S.addLeak E).ideal (Y.addLeak E) A true = S.ideal Y (toldFirst E A) true := by
  have key : ∀ F m, (((S.addLeak E).idealO (Y.addLeak E) A).run (fixedFn M' F) m).map (·.1.1) =
      ((S.idealO Y (toldFirst E A)).run (fixedFn M' F) m).map (·.1.1) := fun F m => by
    have := run_sim_state (regroup (E := E) Y) _ (ideal_step (S := S) Y light F) A (([], []), {}, Y.init, {}) m
    rw [idealO, idealO, toldFirst_eq, sim_map, wrap_eq, sim_sim, run_map, run_map, PMF.map_comp, PMF.map_comp]
    exact (congrArg (PMF.map _) this).trans (PMF.map_comp ..)
  rw [ideal_eq, ideal_eq, PMF.bind_apply, PMF.bind_apply]
  congr 1; funext m; congr 1
  have pr : ∀ {β} (p : PMF β) (u : β → Bool), p.map u true = Pr p (u · = true) := fun p u => by
    rw [← Privacy.Pr_map p u (· = true), Privacy.Pr_eq_tsum, tsum_eq_single true] <;> simp +contextual
  have k2 : ∀ F, Pr (((S.addLeak E).idealO (Y.addLeak E) A).run (fixedFn M' F) m) (·.1.1 = true) =
      Pr ((S.idealO Y (toldFirst E A)).run (fixedFn M' F) m) (·.1.1 = true) := fun F => by
    rw [← pr, ← pr, key]
  rw [pr, pr]
  exact le_antisymm
    (S.lazyFn_le (E := fun o : Bool × _ => o.1 = true) (E' := fun o : Bool × _ => o.1 = true) m fun F _ => (k2 F).le)
    (S.lazyFn_le (E := fun o : Bool × _ => o.1 = true) (E' := fun o : Bool × _ => o.1 = true) m fun F _ => (k2 F).ge)

/-! ### Counts -/

theorem within_first {M : Model Bytes (Bridge.RB Bytes Block)}
    {E : View → Comp Bytes (Bridge.RB Bytes Block) (Leak → Leak')} {c : ℕ}
    (hc : ∀ v, (E v).QBound (c * v.weight)) {A : M.Adv Srv (Srv.Ans Leak') α} {n} (h : AtServers A n) :
    AtServers (toldFirst E A) (n.told c) := by
  have calls {w k} (h : Calls A w k) : Calls (toldFirst E A) w k := by
    rw [toldFirst_eq]
    refine (Calls.wrap (w := w) (fun q s => ?_) h _).map _
    cases q with
    | eval => exact ((Calls.alone _ w).bind fun _ => (Calls.call w _).map _).mono (by simp)
    | _ => exact (Calls.call w _).bind (m := 0 + 0) fun _ => (Calls.alone _ w).bind fun _ => Calls.pure ..
  refine ⟨?_, calls h.key, calls h.upkeep, calls h.eval, calls h.value, calls h.check, calls h.session,
    calls h.close, calls h.load, calls h.start, calls h.finish⟩
  rw [toldFirst_eq]
  refine (Hashes.wrap (w := fun q => c * q.heavy) (fun q s => ?_) h.hash
    (((((((h.upkeep.smul 8).add h.eval).add (h.session.smul 9)).add (h.load.smul 8)).mono_weight
      (v := Srv.heavy) fun q => by simp [Srv.heavy]).smul c)) _).map _
  have gen : ∀ q, Model.Hashes (srv.tell E M q s) (c * q.heavy) := fun q =>
    ((Hashes.call q).bind (m := c * q.heavy + 0) fun r =>
      ((Hashes.hon (cost_views hc _)).mono (Nat.mul_le_mul_left _ (srv_heavy q r s))).bind
        fun _ => Hashes.pure ..).mono (by omega)
  cases q with
  | eval => exact ((Hashes.hon (hc _)).bind fun _ => (Hashes.call _).map _).mono (by
      simp [View.weight, Srv.heavy, Srv.wUpkeep, Srv.wEval, Srv.wSession])
  | _ => exact gen _

end Sylvanite.Final
