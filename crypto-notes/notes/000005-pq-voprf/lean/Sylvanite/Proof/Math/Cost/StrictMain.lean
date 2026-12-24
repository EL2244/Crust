import Sylvanite.Proof.Math.Cost.StrictHop
/-! The strict forger in the real game and in the reduction's game. -/
open ENNReal
namespace Sylvanite.Cost
open Suite Privacy Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {X : S.OwnExt} {ext : S.Ext} {c₀ : ℕ} {ε : ℕ → ℝ≥0∞}
  (V : Staged X ext c₀ ε) {α : Type} {A : S.OmuAdv} {qH qE qV : ℕ}

/-! ### Queries -/

theorem opened_qbound (kid Λ tag req) : (V.opened kid Λ tag req).QBound (c₀ + 1) := by
  refine (Cost.ask _).bind' (m := c₀) (fun r => ?_) (by omega)
  split
  · exact .bind' (m := 0) (Cost.subst (fun q => Cost.ask _) (V.cost ..)) (fun _ => .pure _ _) le_rfl
  · exact .pure _ _

theorem star_cost {w v : S.OQ → ℕ} {a n : ℕ} (hw : ∀ q, w (.hash q) = a)
    (h₁ : ∀ q, w (.hash q) ≤ v (.hash q))
    (h₂ : ∀ t r, a * (c₀ + 1) + w (.eval t r) ≤ v (.eval t r))
    (h₃ : ∀ t x o, w (.check t x o) ≤ v (.check t x o)) {pk π} (h : (A pk π).Cost v n) :
    (V.star A pk π).Cost w (a + n) := by
  refine .bind' (Cost.ask _) (fun kid => (Cost.sim (fun q Λ => ?_) h _).map _) (by rw [hw])
  cases q with
  | hash q => exact ((Cost.ask _).map _).mono (h₁ q)
  | check t x o => exact ((Cost.ask _).map _).mono (h₃ ..)
  | eval t r =>
    refine .bind' (m := w (.eval t r)) (Cost.subst (w := fun _ => a * 1)
      (fun q => (Cost.ask (w := w) (.hash q)).mono (by simp [hw]))
      ((opened_qbound V ..).smul a)) (fun b => ?_) (h₂ t r)
    split
    exacts [(Cost.ask _).map _, .pure _ _]

theorem star_bounded (h : A.Bounded qH qE qV) :
    (V.star A).Bounded (qH + qE * (c₀ + 1) + 1) qE qV := fun pk π =>
  ⟨(star_cost V (a := 1) (fun _ => rfl) (by simp [OQ.wH]) (by simp [OQ.wH, OQ.wE]) (by simp [OQ.wH])
      ((h pk π).1.add ((h pk π).2.1.smul (c₀ + 1)))).mono (by rw [mul_comm]; omega),
    (star_cost V (a := 0) (fun _ => rfl) (by simp) (by simp) (by simp) (h pk π).2.1).mono (by simp),
    (star_cost V (a := 0) (fun _ => rfl) (by simp) (by simp) (by simp) (h pk π).2.2).mono (by simp)⟩

/-! ### The real game -/

noncomputable def realServer (X : S.OwnExt) (sk : S.ServerKey) : Server X (S.H.Tag → ℕ) where
  kid := sk.kid
  K := sk.full
  cont _ st req n := (fun r => (some r, Function.update n st.tag (n st.tag + 1))) <$>
    S.respond sk.kid st.tag req.ct (decrypt sk.coins.S req.ct)
  chk t x o := (fun r => decide (r = some o)) <$> S.direct sk t x
  chk_quiet _ _ _ := (cost_prf (fun _ => rfl) ..).map _
  cont_kept _ L _ _ _ _ _ := quiet_cl ((cost_respond (fun _ => rfl) ..).map _) L

theorem omuOracle_plain (sk : S.ServerKey) (q) (t : (S.H.Tag → ℕ) × S.cl.L) :
    S.omuOracle sk q t.1 = (fun o => (o.1, o.2.1)) <$> (realServer X sk).plain q t := by
  cases q with
  | hash q => simp [omuOracle, Server.plain]
  | check t x o => simp [omuOracle, Server.plain, realServer]; rfl
  | eval t req =>
    simp only [omuOracle, Server.plain, Server.gate, evaluate, realServer, bind_assoc,
      _root_.map_bind, Functor.map_map]
    congr 1; funext r
    cases S.H.toH r with
    | none => rfl
    | some h =>
      simp only [bind_assoc, _root_.map_bind]
      congr 1; funext b
      cases b <;> simp <;> rfl

theorem filter_real (sk : S.ServerKey) (q) (t : (S.H.Tag → ℕ) × S.cl.L) :
    (V.filter sk.kid q t.2).sim (S.omuOracle sk) t.1 =
      (fun o => ((o.1, o.2.2), o.2.1)) <$> (realServer X sk).strict V q t := by
  have e := omuOracle_plain (X := X) sk
  cases q with
  | hash q => simp [Staged.filter, askO, omuOracle, Server.strict, Server.plain]
  | check t' x o => simp [Staged.filter, askO, e _ t, Server.strict, Server.plain]
  | eval t' req =>
    simp only [Staged.filter, Server.strict, sim_bind, _root_.map_bind]
    erw [Seeding.sim_viaO]
    simp only [bind_map_left]
    congr 1; funext b
    cases b
    · rfl
    · simp [askO, e _ t, Server.plain]

open Classical in
theorem omuPlay_close (h : A.Bounded qH qE qV) (sk : S.ServerKey) (L : S.Logs) (hL : L.2.1 = [])
    (hk : L.1.get (.kid sk.pk sk.π) = some sk.kid) :
    Close (qE * ε qH) (outS (S.omuPlay A sk) L) (outS (S.omuPlay (V.star A) sk) L) := by
  let fin : S.Forgery × (S.H.Tag → ℕ) × S.cl.L → S.M Bool := fun o =>
    if S.OneMore o.2.1 o.1 then
      allC (o.1.2.map fun io => (fun r => decide (r = some io.2)) <$> S.direct sk o.1.1 io.1)
    else pure false
  have c := plain_close V (realServer X sk) fin (h sk.pk sk.π).2.1 (h sk.pk sk.π).1
    (fun _ => 0, []) L (by rw [hL]; exact Kept.nil) (T := qH) (by simp)
  convert c using 1
  · rw [omuPlay, sim_map_state Prod.fst (omuOracle_plain (X := X) sk) _ (fun _ => 0, []),
      bind_map_left]
  · rw [omuPlay, Staged.star, sim_bind, bind_assoc, outS_bind]
    erw [sim_ask]
    simp only [omuOracle, run_map]
    erw [run_hash_cached hk]
    simp only [PMF.pure_map, PMF.pure_bind, sim_map, sim_sim, Functor.map_map, bind_map_left]
    erw [sim_map_state (τ := (S.H.Tag → ℕ) × S.cl.L) Prod.swap
      (h' := (realServer X sk).strict V) _ _ (fun _ => 0, []), bind_map_left]
    · rfl
    · intro q t
      simp [filter_real]; rfl

theorem keyGen_logs {sk : S.ServerKey} {L} (h : (some sk, L) ∈ (S.keyGen.run S.rom S.noLogs).support) :
    L.2.1 = [] ∧ L.1.get (.kid sk.pk sk.π) = some sk.kid := by
  refine ⟨quiet_cl cost_keyGen_cl _ _ h, ?_⟩
  obtain ⟨L₀, -, h⟩ := mem_run_retry (fun _ => True) (fun _ _ _ _ => trivial) trivial h
  simp only [keyAttempt, run_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨a, -, b, -, h⟩ := h
  split at h
  · simp only [run_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨c, -, h⟩ := h
    split_ifs at h
    · simp only [run_bind, PMF.mem_support_bind_iff] at h
      obtain ⟨m, -, π, -, h⟩ := h
      split at h
      · simp only [run_bind, PMF.mem_support_bind_iff, pure_def, run_pure,
          PMF.mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨k, hk, rfl, rfl⟩ := h
        obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 (run_hash_rom _ π.2 ▸ hk)
        exact ro_get _ hx
      · simp at h
    · simp at h
  · simp at h

theorem star_real (h : A.Bounded qH qE qV) : S.omuAdv A ≤ S.omuAdv (V.star A) + qE * ε qH := by
  simp only [omuAdv, run_bind, pr_bind_ex]
  refine ex_le_add _ fun o ho => ?_
  obtain ⟨_ | sk, L⟩ := o
  · exact le_self_add
  · have := (omuPlay_close V h sk L (keyGen_logs ho).1 (keyGen_logs ho).2 (· = true)).1
    simpa only [outS, Pr_map, Option.elim] using this

/-! ### The reduction's game -/

/-- The value of `symbol` under `G`. -/
noncomputable def symv (G : S.SymQ → S.P.F) (h : Fin S.P.e → S.P.F) (μ γ : S.P.F) : S.P.F :=
  if μ = 0 then S.P.chi γ else S.P.chi μ * G (h, γ / μ)

theorem at_hon (c : S.M α) (G) : (OwnM.hon c).at G = c := by
  rw [OwnM.at, OwnM.hon, subst_subst]; exact subst_ask_id c

theorem forFin_pure {Q R} {n} (a : Fin n → α) :
    forFin (Q := Q) (R := R) (fun i => .pure (a i)) = .pure a := by
  induction n with
  | zero => rw [Subsingleton.elim a Fin.elim0]; rfl
  | succ n ih => simp [forFin_succ, ih]; exact Fin.cons_self_tail a

theorem at_symbols (G) (h) (μ γ : S.P.Slot → S.P.F) :
    (OwnM.sym (forFin fun j => S.symbol h (μ j) (γ j))).at G = .pure fun j => symv G h (μ j) (γ j) := by
  rw [OwnM.at, OwnM.sym, subst_subst, subst_forFin, ← forFin_pure]
  congr 1; funext j
  unfold symbol symv; split <;> rfl

theorem eval_symbols (G) (h) (μ γ : S.P.Slot → S.P.F) :
    (forFin fun j => S.symbol h (μ j) (γ j)).eval G = PMF.pure fun j => symv G h (μ j) (γ j) :=
  eval_forFin_det _ fun j => by unfold symbol symv; split <;> rfl

theorem at_bind {β} (c : S.OwnM α) (f : α → S.OwnM β) (G) :
    (c >>= f).at G = c.at G >>= fun a => (f a).at G := subst_bind ..

theorem checkM_at (G kid t x o) : (S.checkM kid t x o).at G = (do
    let some h := S.H.toH (← hash (.ht kid t)) | pure false
    let v := S.H.toX (← hash (.h1 kid t x))
    if v = 0 ∨ G (h, v) = 0 then pure false else
    (fun r => decide (r = o)) <$> hash (.h2 kid t x (G (h, v))) : S.M Bool) := by
  simp only [checkM, at_bind, at_hon]
  congr 1; funext r
  cases S.H.toH r with
  | none => rfl
  | some h =>
    simp only [at_bind, at_hon]
    congr 1; funext r'
    change OwnM.at (if _ then _ else _) G = _
    split
    exacts [rfl, at_hon ..]

theorem checkM_quiet (G kid t x o) : ((S.checkM kid t x o).at G).Cost wCl 0 := by
  rw [checkM_at]
  refine (cost_hash (fun _ => rfl) _).bind (m := 0) fun r => ?_
  dsimp only; split
  · refine (cost_hash (fun _ => rfl) _).bind (m := 0) fun r => ?_
    split
    exacts [.pure _ _, (cost_hash (fun _ => rfl) _).map _]
  · exact .pure _ _

theorem eval_checkSym (G kid t x o L) :
    (S.checkSym kid t x o L).eval G = ((S.checkM kid t x o).at G).run S.rom L := by
  simp only [checkM_at, checkSym, onLogs, eval_bind, eval_coin, run_map, run_bind, PMF.bind_map]
  congr 1; funext r
  simp only [Function.comp]
  cases S.H.toH r.1 with
  | none => rfl
  | some h =>
    simp only [eval_bind, eval_coin, run_bind, PMF.bind_map, eval_ask, PMF.pure_bind]
    congr 1; funext r'
    simp only [Function.comp]
    split
    · rfl
    · simp

theorem eval_checkAll (G kid t) (l : List (S.H.Input × S.H.Out)) (L) :
    (S.checkAll kid t l L).eval G =
      outS (OwnM.at (allC (l.map fun io => S.checkM kid t io.1 io.2)) G) L := by
  induction l generalizing L with
  | nil => simp [checkAll, allC, outS, OwnM.at, PMF.pure_map]
  | cons io l ih =>
    simp only [checkAll, List.map_cons, allC, at_bind, eval_bind, eval_checkSym, outS_bind,
      eval_map, ih]
    congr 1; funext o
    simp only [outS, PMF.map_comp, OwnM.at, pure_def, subst_pure, run_pure, PMF.pure_map]
    rfl

theorem respondSym_quiet (kid t ct c) : (S.respondSym kid t ct c).Cost wCl 0 := by
  unfold respondSym; dsimp only; split
  exacts [.pure _ _, (cost_hash (fun _ => rfl) _).bind (m := 0) fun _ => .pure _ _]

/-- The reply and the new state for the witness `w`. -/
noncomputable def reply (k : S.Pub) (G : S.SymQ → S.P.F) (st : ClSt S.H) (req : S.Request)
    (s : (S.H.Tag → ℕ) × S.Cache) (w : S.P.ClWit) :
    S.M (Option S.Response × (S.H.Tag → ℕ) × S.Cache) :=
  let μγ := (s.2 st.tag req.ct).getD (w.mu, w.gamma k.full req.ct)
  (fun r => (some r, Function.update s.1 st.tag (s.1 st.tag + 1),
      fun t c => if t = st.tag ∧ c = req.ct then some μγ else s.2 t c)) <$>
    S.respondSym k.kid st.tag req.ct fun j => symv G st.h (μγ.1 j) (μγ.2 j)

noncomputable def symServer (k : S.Pub) (G : S.SymQ → S.P.F) :
    Server X ((S.H.Tag → ℕ) × S.Cache) where
  kid := k.kid
  K := k.full
  cont Λ st req s := liftCl (X.run Λ st k.full req.π) >>= reply k G st req s
  chk t x o := (S.checkM k.kid t x o).at G
  chk_quiet := checkM_quiet G k.kid
  cont_kept Λ L st req s hk hv := by
    rw [run_bind, run_liftCl_rom, run_ro_of_evalLog _ (V.ext_eq _ _ _ _ _ hk hv), PMF.pure_map,
      PMF.pure_bind]
    exact quiet_cl ((respondSym_quiet ..).map _) L

theorem oracle_plain (k : S.Pub) (G) (q) (t : ((S.H.Tag → ℕ) × S.Cache) × S.cl.L) :
    (X.oracle k q (t.1.1, t.1.2, t.2)).at G =
      (fun o => (o.1, o.2.1.1, o.2.1.2, o.2.2)) <$> (symServer V k G).plain q t := by
  cases q with
  | hash q => simp only [OwnExt.oracle, map_def, at_bind, at_hon, Server.plain, bind_assoc]; rfl
  | check t x o =>
    simp only [OwnExt.oracle, map_def, at_bind, Server.plain, bind_assoc, symServer]; rfl
  | eval t req =>
    simp only [OwnExt.oracle, OwnExt.eval, map_def, at_bind, at_hon, Server.plain,
      Server.gate, bind_assoc, symServer]
    congr 1; funext r
    cases S.H.toH r with
    | none => rfl
    | some h =>
      simp only [at_bind, at_hon, bind_assoc]
      congr 1; funext b
      cases b
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, at_bind, at_hon,
          at_symbols, bind_assoc, reply, map_def]
        rfl

/-- The state of the strict server. -/
def toStrict (s : S.cl.L × S.ExtState) : (((S.H.Tag → ℕ) × S.Cache) × S.cl.L) × S.Logs :=
  (((s.2.cnt, s.2.seen), s.1), s.2.logs)

theorem filter_sym (k : S.Pub) (G) (q) (s : S.cl.L × S.ExtState) (h : Kept X s.1 s.2.logs.2.1) :
    (compose (V.filter k.kid) (fun q s => (S.extOracle ext k q s).eval G) q s).map
      (fun o => (o.1, toStrict o.2)) = compose ((symServer V k G).strict V) S.rom q (toStrict s) := by
  obtain ⟨Λ, cnt, seen, L⟩ := s
  cases q with
  | hash q =>
    simp [compose, Staged.filter, askO, extOracle, Server.strict, Server.plain, toStrict,
      PMF.map_comp, Function.comp_def]
  | check t x o =>
    simp [compose, Staged.filter, askO, extOracle, Server.strict, Server.plain, toStrict,
      PMF.map_comp, Function.comp_def, eval_checkSym, symServer]
  | eval t req =>
    simp only [compose, Staged.filter, Server.strict, run_bind, toStrict]
    rw [run_inner _ S.rom _ (fun L => (⟨cnt, seen, L⟩ : S.ExtState))
      (fun q L => by simp [askO, extOracle])]
    simp only [PMF.bind_map, PMF.map_bind]
    refine bind_congr_support _ fun o ho => ?_
    have hO := opened_spec V h _ ho
    obtain ⟨b, L₁⟩ := o
    cases b
    · simp [PMF.pure_map]
    obtain ⟨r, hh, b, hg, e, hb⟩ := opened_cached V hO k.full
    simp only [Function.comp, if_true, askO, run_map, run_ask, Server.plain]
    rw [run_gate (symServer V k G) hg, e]
    simp only [extOracle, onLogs, eval_bind, eval_coin, run_map]
    erw [run_hash_cached hg, run_ro_of_evalLog _ hb]
    simp only [PMF.pure_map, PMF.pure_bind, e, eval_bind, eval_coin, run_liftCl_rom,
      run_ro_of_evalLog _ hb]
    cases b
    · simp [PMF.pure_map]
    · simp only [symServer, Bool.not_true, Bool.false_eq_true, if_false, if_true, eval_bind,
        eval_symbols, PMF.pure_bind, eval_coin, run_bind, run_liftCl_rom,
        run_ro_of_evalLog _ (V.ext_eq _ _ _ _ _ hO.1 hb), PMF.pure_map, reply, run_map,
        PMF.map_bind, PMF.map_comp, pure_def, eval_pure]
      rfl

open Classical in
theorem extPlay_close (h : A.Bounded qH qE qV) (k : S.Pub) (G) (L : S.Logs) (hL : L.2.1 = [])
    (hk : L.1.get (.kid k.pk k.π) = some k.kid) :
    Close (qE * ε qH) ((S.extPlay (V.star A) ext k L).eval G) (outS ((X.play A k).at G) L) := by
  let fin : S.Forgery × ((S.H.Tag → ℕ) × S.Cache) × S.cl.L → S.M Bool := fun o =>
    if S.OneMore o.2.1.1 o.1 then OwnM.at (allC (o.1.2.map fun io => S.checkM k.kid o.1.1 io.1 io.2)) G
    else pure false
  have c := (plain_close V (symServer V k G) fin (h k.pk k.π).2.1 (h k.pk k.π).1
    ((fun _ => 0, fun _ _ => none), []) L (by rw [hL]; exact Kept.nil) (T := qH) (by simp)).symm
  convert c using 1
  · have r := run_map_state toStrict (fun s => Kept X s.1 s.2.logs.2.1)
      (fun q s hs o ho => ?_) (filter_sym V k G) (A k.pk k.π)
      ([], ⟨fun _ => 0, fun _ _ => none, L⟩) (by rw [hL]; exact Kept.nil)
    · rw [extPlay, eval_bind, eval_sim, Staged.star, run_bind, outS_bind, run_sim _ S.rom]
      erw [run_ask, ← r]
      simp only [extOracle, eval_map, eval_coin]
      erw [(run_ask _ _ _).symm.trans (run_hash_cached hk)]
      simp only [PMF.pure_map, PMF.pure_bind, run_map, run_sim, PMF.bind_map, Function.comp_def]
      congr 1; funext o
      simp only [fin, toStrict]
      split
      · exact eval_checkAll ..
      · simp [outS, PMF.pure_map]
    · have : (o.1, toStrict o.2) ∈ (compose ((symServer V k G).strict V) S.rom q (toStrict s)).support := by
        rw [← filter_sym V k G q s hs]; exact (PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩
      obtain ⟨x, hx, e⟩ := (PMF.mem_support_map_iff ..).1 this
      have := (strict_kept V _ q _ _ hs x hx).1
      simp only [toStrict, Prod.mk.injEq] at e
      rwa [e.2.1, e.2.2] at this
  · rw [OwnExt.play, at_bind, OwnM.at, subst_sim]
    erw [sim_map_state (fun t : ((S.H.Tag → ℕ) × S.Cache) × S.cl.L => (t.1.1, t.1.2, t.2))
      (oracle_plain V k G) _ ((fun _ => 0, fun _ _ => none), []), bind_map_left]
    congr 2; funext o
    simp only [fin]; split <;> rfl

/-- **The strict forger.** -/
theorem Staged.strictHyp : StrictHyp X V.star ext (c₀ + 1) fun qH qE => qE * ε qH where
  bounded := star_bounded V
  real := star_real V
  play h pk π M G L hL := by
    rw [serveT, outS_bind, eval_bind, onLogs, eval_coin]
    refine Close.bind_left fun o ho => ?_
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 (run_hash_rom _ L ▸ ho)
    exact extPlay_close V h ⟨pk, π, x.1, M⟩ G _ hL (ro_get _ hx)

end Sylvanite.Cost
