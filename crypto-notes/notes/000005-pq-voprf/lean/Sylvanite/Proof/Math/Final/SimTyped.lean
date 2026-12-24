import Sylvanite.Proof.Math.Final.SimDefs
import Sylvanite.Proof.Math.Protocol.Dummy
/-! All-dummy clients with real proofs against ideal clients, over typed oracles. -/
open PMF ENNReal
namespace Sylvanite.Suite
open Privacy Client
open Sylvanite.Comp hiding pure bind
variable {S : Suite} {α : Type} {X : S.cl.Sim} {Good : S.P.PkWit → Prop}
  {G : S.H.Seed → Option S.P.MatA} {cp cv : ℕ}

/-- The key's function with deviation `δ`, also where it is not defined. -/
noncomputable def totOut (Good : S.P.PkWit → Prop) (st : S.SimState) (x : S.H.Input) (δ : S.P.F) :
    S.M S.H.Out := do
  let v := S.H.toX (← hash (.h1 st.ck.kid st.tag x))
  hash (.h2 st.ck.kid st.tag x (δ * S.P.chi (S.P.tagKey (S.keyOf Good st.ck.K) st.h + v)))

theorem totOut_cost {w : S.Q → ℕ} {a} (h1 : ∀ k t x, w (.inl (.h1 k t x)) ≤ a)
    (h2 : ∀ k t x F, w (.inl (.h2 k t x F)) ≤ a) (st x δ) :
    (totOut (S := S) Good st x δ).Cost w (a + a) :=
  ((hash_cost w _).mono (h1 ..)).bind fun _ => (hash_cost w _).mono (h2 ..)

/-- `dummyGen` with outputs at every input. -/
@[reducible] noncomputable def totalGen (Good : S.P.PkWit → Prop) : S.Gen S.Outs where
  St := S.SimState
  blind ck t xs := hash (.ht ck.kid t) >>= fun r => (S.H.toH r).elim (pure (0, none)) fun h =>
    Prod.map id (Option.map fun o => (o.1, ⟨ck, t, h, o.1.ct, o.2, xs⟩)) <$>
      liftCl (retryN (S.dummyAttempt ck t h) S.P.blindTries)
  fin st r := S.simAccept st.ck.kid st.tag st.ct st.z r >>= fun ok =>
    if ok then some <$> forFin fun i => some <$> totOut Good st (st.inputs i) (S.delta st.z r i)
    else pure none
  quietB _ _ _ := .bind0 (quiet_hash _ rfl) fun r => by
    cases S.H.toH r
    exacts [.pure _ _, (quiet_cl _).map _]
  quietF _ _ := .bind0 (quiet_simAccept ..) fun _ => by
    split_ifs
    exacts [Comp.Cost.map ((cost_forFin (m := 0) fun i => Comp.Cost.map
      (totOut_cost (a := 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) ..) _).mono (by simp)) _, .pure _ _]

/-! ### Costs -/

section cost
variable {w : S.Q → ℕ} {a : ℕ} (ha : ∀ q, w (.inl q) ≤ a)
include ha

theorem simAccept_le (kid t ct z r) : (S.simAccept kid t ct z r).Cost w a := by
  unfold simAccept
  split_ifs
  exacts [.pure _ _, .pure _ _,
    .bind0 (.coin _ 0) fun _ => (hash_le ha _).bind (m := 0) fun _ => .pure _ _]

theorem totalFin_le (st r) : ((totalGen (S := S) Good).fin st r).Cost w (a + S.P.nMain * (a + a)) :=
  (simAccept_le ha ..).bind fun _ => by
    split_ifs
    exacts [Comp.Cost.map (forFin_cost fun _ => Comp.Cost.map
      (totOut_cost (fun _ _ _ => ha _) (fun _ _ _ _ => ha _) ..) _) _, .pure _ _]

theorem total_cost {n m} (hw : ∀ q, w q ≤ 1)
    (hv : ∀ pk A π, (liftPk (S.pk.verify pk A π)).Cost w n)
    (hb : ∀ ck t h, (liftCl (retryN (S.dummyAttempt ck t h) S.P.blindTries)).Cost w m) (q s) :
    ((totalGen Good).oracle (S.checkKeyG G) q s).Cost w
      (q.wH + (n + 2 * a + m) * q.wS + (1 + 2 * S.P.nMain) * a * q.wF) := by
  cases q with
  | hash q => exact ((Cost.ask q).mono (by simpa [CQ.wH, CQ.wS, CQ.wF] using hw q)).map _
  | start pk π tag xs =>
    refine (checkKeyG_cost ha G pk π (hv pk · π)).bind' (m := a + m) ?_
      (by simp only [CQ.wH, CQ.wS, CQ.wF]; omega)
    rintro (_ | ck)
    · exact .pure _ _
    · refine Cost.map ((hash_le ha _).bind fun r => ?_) _
      cases S.H.toH r
      exacts [.pure _ _, (hb ..).map _]
  | finish i resp =>
    simp only [Gen.oracle]
    split
    · exact ((totalFin_le ha _ _).map _).mono
        (by simp only [CQ.wH, CQ.wS, CQ.wF]; ring_nf; omega)
    · exact .pure _ _
end cost

theorem total_cl (hC : S.cl.Costs cp cv) (q s) :
    ((totalGen Good).oracle (S.checkKeyG G) q s).Cost (Client.wCl S)
      (q.wH + S.P.blindTries * cp * q.wS) :=
  (total_cost (a := 0) wCl_inl w_le_one.2.1 (fun _ _ _ => liftPk_zero (fun _ => rfl) _)
    (fun _ _ _ => liftCl_cost (a := 1) (fun _ => le_rfl)
      (retryN_qbound (Dummy.qb_attempt hC ..) _)) q s).mono (by simp)

theorem total_wP (q s) : ((totalGen Good).oracle (S.checkKeyG G) q s).Cost (wP S)
    (q.wH + 2 * q.wS + (1 + 2 * S.P.nMain) * q.wF) :=
  (total_cost (a := 1) (m := 0) (fun _ => le_rfl) w_le_one.1
    (fun _ _ _ => liftPk_zero (fun _ => rfl) _)
    (fun _ _ _ => Cost.subst (w := fun _ => 0) (fun q => Cost.ask (w := wP S) (.inr (.inl q)))
      (Cost.zero _)) q s).mono
    (by simp)

/-! ### Real proofs against simulated proofs -/

/-- One run of the dummy attempts is within `ε` of the simulated attempts, when the client-proof
table stays below `T` entries. -/
structure DummySession (X : S.cl.Sim) (cp T : ℕ) (ε : ℝ≥0∞) : Prop where
  close : ∀ (ck : S.ClientKey) tag h, (∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2) →
    ∀ (L : S.cl.L) T₁, L.length + S.P.blindTries * cp + T₁ ≤ T →
    ∀ D : ℕ × Option (S.Request × (S.P.Slot → S.P.F)) → Comp S.cl.Q S.cl.R Bool,
      (∀ o, (D o).QBound T₁) →
    Close ε (((retryN (S.dummyAttempt ck tag h) S.P.blindTries >>= D).run S.cl.ro L).map Prod.fst)
      ((retryP (S.simAttempt X ck tag h) S.P.blindTries L).bind fun o =>
        ((D o.1).run S.cl.ro o.2).map Prod.fst)
  len : ∀ ck tag h L, ∀ o ∈ (retryP (S.simAttempt X ck tag h) S.P.blindTries L).support,
    o.2.length ≤ L.length + S.P.blindTries * cp

theorem dummy_session {δ ε₂} (hC : S.cl.Costs cp cv) (hZ : X.ZK (fun _ _ _ => True) cp δ)
    (hS : S.ShortWhp ε₂) (T) : DummySession X cp T (S.tries δ ε₂ T * (δ T + ε₂)) where
  close _ tag _ hh L _ hT D hD := Dummy.retry_close hZ hS hh tag hC _ L hT D hD
  len ck tag h L := retryP_simAttempt_length hZ ck tag h _ L

theorem forFin_map {Q R} {β γ : Type} (f : β → γ) {n} (c : Fin n → Comp Q R β) :
    forFin (fun i => f <$> c i) = (fun y j => f (y j)) <$> forFin c := by
  induction n with
  | zero => exact congrArg Comp.pure (funext fun i => i.elim0)
  | succ n ih =>
    simp only [forFin, ih, bind_map_left, _root_.map_bind]
    congr 1; funext a; congr 1; funext r
    exact congrArg Comp.pure (funext fun i => by cases i using Fin.cases <;> rfl)

theorem totalFin_eq (st : S.SimState) (r) : (totalGen Good).fin st r =
    Option.map (fun y j => some (y j)) <$> (do
      if ← S.simAccept st.ck.kid st.tag st.ct st.z r then
        some <$> forFin fun i => do
          let x := S.H.toX (← hash (.h1 st.ck.kid st.tag (st.inputs i)))
          let F := S.P.chi (S.P.tagKey (S.keyOf Good st.ck.K) st.h + x)
          hash (.h2 st.ck.kid st.tag (st.inputs i)
            (if false then F else S.delta st.z r i * F))
      else pure none : S.M (Option S.Outputs)) := by
  simp only [_root_.map_bind]
  congr 1; funext ok
  cases ok
  · rfl
  · simp only [if_true, forFin_map, Functor.map_map]; rfl

theorem total_ideal (hC : S.cl.Costs cp cv) {T ε} (Z : DummySession X cp T ε)
    (c : Comp S.CQ (S.CRo S.Outs) Bool) :
    ∀ (n T0 : ℕ) (s : List (Option S.SimState)) (L : S.Logs), c.Cost CQ.wS n →
      c.Cost (fun q => q.wH + S.P.blindTries * cp * q.wS) T0 → L.2.1.length + T0 ≤ T →
      Close (n * ε)
        (((c.sim ((totalGen Good).oracle (S.checkKeyG G)) s).run S.rom L).map fun o => o.1.1)
        (((c.subst upC).run (S.idealOracle X Good G false) (s, L)).map Prod.fst) := by
  induction c with
  | pure a => intros; exact Close.of_eq (by simp [PMF.pure_map])
  | sample p k ih =>
    intro n T0 s L h1 h2 h3
    simp only [subst_sample, sim_sample, run_sample, PMF.map_bind]
    exact Close.bind_left fun b _ => ih b n T0 s L (h1.of_sample b) (h2.of_sample b) h3
  | query q k ih =>
    intro n T0 s L h1 h2 h3
    obtain ⟨h1a, h1⟩ := h1.of_query
    obtain ⟨h2a, h2⟩ := h2.of_query
    rcases q with q | ⟨pk, π, tag, x⟩ | ⟨i, resp⟩
    · simp only [subst_query, sim_query, Gen.oracle, upC, run_bind, run_map, run_ask, idealOracle,
        PMF.map_bind, PMF.bind_map, Function.comp_def]
      refine Close.bind_left fun o ho => ih o.1 n _ s o.2 (by simpa [CQ.wS] using h1 o.1) (h2 o.1) ?_
      have := run_clLen (n := 1) ((Cost.ask (w := Client.wCl S) q).mono (w_le_one.2.1 q)) L o
        (by rwa [run_ask])
      simp [CQ.wH, CQ.wS] at h2a ⊢; omega
    swap
    · simp only [CQ.wS, CQ.wH, mul_zero, add_zero, tsub_zero] at h1 h2
      simp only [subst_query, sim_query, upC, run_bind, run_map, run_ask, PMF.map_bind,
        PMF.bind_map, Function.comp_def]
      rcases e : s[i]? with _ | _ | st
      · simp only [Gen.oracle, idealOracle, e, pure_def, run_pure, PMF.pure_bind]
        exact ih _ n T0 s L (h1 _) (h2 _) h3
      · simp only [Gen.oracle, idealOracle, e, pure_def, run_pure, PMF.pure_bind]
        exact ih _ n T0 s L (h1 _) (h2 _) h3
      · have hl := (cl_fixed (totalFin_le (Good := Good) wCl_inl st resp) L []).2
        simp only [Gen.oracle, idealOracle, e, run_map, PMF.bind_map, Function.comp_def]
        rw [totalFin_eq, run_map] at hl
        have e' := congrArg (Comp.run S.rom · L) (totalFin_eq (Good := Good) st resp)
        simp only [run_map] at e'
        rw [e', PMF.bind_map]
        refine Close.bind_left fun o ho => ih _ n T0 _ o.2 (h1 _) (h2 _) ?_
        rw [show o.2.2.1 = L.2.1 from hl _ ((mem_support_map_iff _ _ _).2 ⟨o, ho, rfl⟩)]; exact h3
    simp only [CQ.wS, CQ.wH, mul_one, zero_add] at h1a h1 h2a h2
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [add_tsub_cancel_right] at h1
    have fail := fun (L' : S.Logs) (e : L'.2.1 = L.2.1) =>
      (ih (0, none) n _ (s ++ [none]) L' (h1 _) (h2 _) (by rw [e]; omega)).mono
        (δ := (n + 1 : ℕ) * ε) (by gcongr; simp)
    simp only [subst_query, sim_query, Gen.oracle, upC, run_bind, run_ask, idealOracle, simStart,
      PMF.map_bind, PMF.bind_map, PMF.bind_bind, Function.comp_def]
    refine Close.bind_left fun ⟨ock, L1⟩ ho1 => ?_
    have e1 := (cl_fixed (checkKeyG_cl G pk π) L []).2 _ ho1
    cases ock with
    | none => simpa using fail L1 e1
    | some ck =>
      simp only [totalGen, run_map, run_bind, PMF.bind_map, PMF.bind_bind, Function.comp_def]
      refine Close.bind_left fun ⟨rt, L2⟩ ho2 => ?_
      have e2 := ((cl_fixed (hash_cl _) L1 []).2 _ ho2).trans e1
      cases hh : S.H.toH rt with
      | none => simpa [totalGen] using fail L2 e2
      | some h =>
        let f : ℕ × Option (S.Request × (S.P.Slot → S.P.F)) → S.M Bool := fun r =>
          Prod.fst <$> (k (r.1, r.2.map Prod.fst)).sim ((totalGen Good).oracle (S.checkKeyG G))
            (s ++ [r.2.map fun r => ⟨ck, tag, h, r.1.ct, r.2, x⟩])
        let D := fun r => (fun o => o.1.1) <$> toCl (f r) L2.1 L2.2.2
        have hD : ∀ r (b : S.cl.L), ((D r).run S.cl.ro b).map Prod.fst
            = ((f r).run S.rom (L2.1, b, L2.2.2)).map Prod.fst := fun r b => by
          rw [run_map, run_toCl (f r) (L2.1, b, L2.2.2), PMF.map_comp, PMF.map_comp]; rfl
        have hc := Z.close ck tag h (S.H.toH_short _ _ hh) L2.2.1 (T0 - S.P.blindTries * cp) (by
            simp only at e2; rw [e2]; omega) D
          fun r => (toCl_bound ((Cost.sim (total_cl hC) (h2 _) _).map _) _ _).map _
        rw [run_bind, PMF.map_bind] at hc
        simp only [hD, f, run_map, PMF.map_comp] at hc
        simp only [Option.elim_some, run_map, run_liftCl, PMF.bind_map, Function.comp_def]
        rw [Nat.cast_succ, add_mul, one_mul, add_comm]
        refine (Close.of_eq (ε := 0) ?_).trans (hc.trans (Close.bind_left fun o ho => ?_)) |>.mono
          (zero_add _).le
        · simp only [Prod.map, id, Option.map_map, Function.comp_def, totalGen]
        have hl := Z.len _ _ _ _ o ho
        have := ih (o.1.1, o.1.2.map Prod.fst) n _
          (s ++ [o.1.2.map fun r => ⟨ck, tag, h, r.1.ct, r.2, x⟩]) (L2.1, o.2, L2.2.2) (h1 _) (h2 _)
          (by simp only at e2 ⊢; rw [e2] at hl; omega)
        simpa only [Option.map_map, Function.comp_def] using this

theorem close_of_decide {p q : PMF α} {ε}
    (h : ∀ f : α → Bool, Close ε (p.map f) (q.map f)) : Close ε p q := by
  classical
  refine Close.of_le fun E => ?_
  simpa only [Pr_map, decide_eq_true_eq] using (h (fun a => decide (E a)) (· = true)).1

theorem totalGen_close (hC : S.cl.Costs cp cv) {ε} {env : Comp S.CQ (S.CRo S.Outs) α} {qH qS}
    (Z : DummySession X cp (qH + S.P.blindTries * cp * qS) ε) (hH : env.Cost CQ.wH qH)
    (hS : env.Cost CQ.wS qS) :
    Close (qS * ε) ((totalGen Good).run G env) (S.idealClients X Good G false (env.subst upC)) :=
  close_of_decide fun f => by
    have := total_ideal (Good := Good) (G := G) hC Z (f <$> env) qS _ [] S.noLogs (hS.map _)
      ((hH.add (hS.smul _)).map _) (by simp)
    simpa only [Gen.run, idealClients, sim_map, subst_map, run_map, PMF.map_comp,
      Function.comp_def] using this

/-! ### Undefined values -/

/-- The tables name the session's key and tag value. -/
def Named (Good : S.P.PkWit → Prop) (G : S.H.Seed → Option S.P.MatA) (L : S.Logs)
    (st : S.SimState) : Prop :=
  (∃ pk π, (⟨.kid pk π, st.ck.kid⟩ : Σ q, S.HR q) ∈ L.1 ∧ S.keyOf Good st.ck.K = keyG Good G pk) ∧
    ∃ rt, L.1.get (.ht st.ck.kid st.tag) = some rt ∧ S.H.toH rt = some st.h

theorem Named.mono {L L' : S.Logs} (g : Client.Grows L L') {st} : Named Good G L st → Named Good G L' st
  | ⟨⟨pk, π, a, b⟩, rt, c, d⟩ => ⟨⟨pk, π, g.1.subset a, b⟩, rt, g.2.1 _ _ c, d⟩

abbrev Hit (Good : S.P.PkWit → Prop) (G : S.H.Seed → Option S.P.MatA) (L : S.Logs) : Prop :=
  S.BadH (keyG Good G) L.1

theorem lift_hit {β γ : Type} {L : S.Logs} (h : Hit Good G L) (p : PMF β) (c : S.M γ)
    (Φ : β → γ × S.Logs → Prop) : Lift (fun o o' => Hit Good G o'.2 ∨ Φ o o') 0 p (c.run S.rom L) :=
  Lift.of_forall fun _ _ b hb => .inl (BadH.mono (Client.run_grows c L b hb).1 h)

theorem lift_devOut {st : S.SimState} {L} (h : Named Good G L st) (x δ) :
    Lift (fun o o' => Hit Good G o'.2 ∨ o = o') 0
      ((devOut Good st.ck st.tag x δ).run S.rom L) ((some <$> totOut Good st x δ).run S.rom L) := by
  obtain ⟨⟨pk, π, a, b⟩, rt, c, d⟩ := h
  rw [devOut, run_bind, Client.run_hash, ro_of_some _ c, PMF.pure_map, PMF.pure_bind]
  simp only [d, totOut, _root_.map_bind, run_bind]
  refine Lift.bind_same _ fun o ho => ?_
  split_ifs with z
  · have g := Client.run_grows _ _ o ho
    exact lift_hit ⟨pk, π, _, _, x, rt, _, o.1, g.1.subset a, g.1.subset (Log.mem_of_get c), d,
      Log.mem_of_get (mem_run_hash ho).1, b ▸ z⟩ _ _ _
  · exact Lift.refl _ fun _ _ => .inr rfl

theorem lift_forFin {β : Type} {n} {c c' : Fin n → S.M β} (I : S.Logs → Prop)
    (mono : ∀ L L', Client.Grows L L' → I L → I L')
    (h : ∀ i L, I L → Lift (fun o o' => Hit Good G o'.2 ∨ o = o') 0
      ((c i).run S.rom L) ((c' i).run S.rom L)) (L) (hL : I L) :
    Lift (fun o o' => Hit Good G o'.2 ∨ o = o') 0
      ((forFin c).run S.rom L) ((forFin c').run S.rom L) := by
  induction n generalizing L with
  | zero => exact Lift.refl _ fun _ _ => .inr rfl
  | succ n ih =>
    simp only [forFin]
    rw [run_bind, run_bind]
    refine ((h 0 L hL).bind (δ := 0) ?_).mono (fun _ _ e => e) (add_zero _).le
    rintro a - b hb (hit | rfl)
    · exact lift_hit hit _ _ _
    rw [run_bind, run_bind]
    refine ((ih (fun i => h i.succ) _ (mono _ _ (Client.run_grows _ _ _ hb) hL)).bind (δ := 0) ?_).mono
      (fun _ _ e => e) (add_zero _).le
    rintro u - v - (hit | rfl)
    · exact lift_hit hit _ _ _
    · exact Lift.refl _ fun _ _ => .inr rfl

/-- The state of `dummyGen` in a state of `totalGen`. -/
def forget (Good : S.P.PkWit → Prop) (st : S.SimState) : (dummyGen Good).St :=
  (st.ck, st.tag, st.inputs, st.ct, st.z)

theorem dummy_total {cpk cvk} (hK : S.pk.Costs cpk cvk) (env : Comp S.CQ (S.CRo S.Outs) α) :
    Close (Pr ((env.sim ((totalGen Good).oracle (S.checkKeyG G)) []).run S.rom S.noLogs)
        fun o => Hit Good G o.2)
      ((dummyGen Good).run G env) ((totalGen Good).run G env) := by
  have h := run_until_bad (h := compose ((dummyGen Good).oracle (S.checkKeyG G)) S.rom)
    (h' := compose ((totalGen Good).oracle (S.checkKeyG G)) S.rom)
    (fun s t => s.2 = t.2 ∧ s.1 = t.1.map (Option.map (forget Good)) ∧
      ∀ st, some st ∈ t.1 → Named Good G t.2 st) (fun _ => False) (fun t => Hit Good G t.2)
    (by simp) ?_ ?_ env (s := ([], S.noLogs)) (t := ([], S.noLogs)) ⟨rfl, rfl, by simp⟩
  · have := h.close_bad_right (u := Prod.fst) (v := Prod.fst) (bad := fun o => Hit Good G o.2.2)
      fun a b hab => (hab.resolve_left id).imp_right And.left
    simpa only [run_compose, PMF.map_comp, Pr_map, zero_add, Gen.run, Function.comp_def] using this
  · intro q t hb o ho
    obtain ⟨o, ho', rfl⟩ := (mem_support_map_iff _ _ _).1 ho
    exact BadH.mono (Client.run_grows _ _ o ho').1 hb
  rintro q ⟨s, L⟩ ⟨t, L'⟩ ⟨e1, e2, hk⟩ - -
  dsimp only at hk e1 e2
  subst e1 e2
  have keep : ∀ {L'}, Client.Grows L L' → ∀ st, some st ∈ t → Named Good G L' st :=
    fun g st h => (hk st h).mono g
  refine Lift.map_iff ?_
  rcases q with q | ⟨pk, π, tag, x⟩ | ⟨i, resp⟩
  · simp only [Gen.oracle, run_map]
    exact Lift.of_map _ _ _ fun o ho => .inr (.inr ⟨rfl, rfl, rfl, keep (Client.run_grows _ _ o ho)⟩)
  · simp only [Gen.oracle, run_bind]
    refine Lift.bind_same _ fun ⟨ock, L1⟩ ho1 => ?_
    have g1 := Client.run_grows _ _ _ ho1
    have fail : ∀ {L'}, Client.Grows L L' → ∀ st, some st ∈ t ++ [none] → Named Good G L' st :=
      fun g st h => keep g st (by simpa using h)
    cases ock with
    | none => exact Lift.pure (.inr (.inr ⟨rfl, rfl, by simp, fail g1⟩))
    | some ck =>
      obtain ⟨A, hA, hKm, hkid, -⟩ := checkKeyG_support hK ho1 rfl
      simp only [dummyGen, dummyBlind, _root_.map_bind, run_bind]
      refine Lift.bind_same _ fun ⟨rt, L2⟩ ho2 => ?_
      have g2 := Client.run_grows _ _ _ ho2
      cases hh : S.H.toH rt with
      | none => exact Lift.pure (.inr (.inr ⟨rfl, rfl, by simp; rfl, fail (g1.trans g2)⟩))
      | some h =>
        simp only [Option.elim_some, Functor.map_map, run_map]
        refine Lift.of_map _ _ _ fun o ho => .inr (.inr ⟨?_, rfl, ?_, fun st hs => ?_⟩)
        · simp [Option.map_map, Function.comp_def]
        · rcases o with ⟨⟨_, _ | _⟩, _⟩ <;> simp <;> rfl
        · have g3 := Client.run_grows _ _ o ho
          rcases List.mem_append.1 hs with hs | hs
          · exact keep ((g1.trans g2).trans g3) st hs
          · simp only [List.mem_singleton, Prod.map, Option.map_map] at hs
            obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 hs.symm
            exact Named.mono g3 ⟨⟨pk, π, g2.1.subset hkid, by
              simp only [Function.comp, keyG, hKm, hA, Option.getD_some]⟩, rt,
              (mem_run_hash ho2).1, hh⟩
  · simp only [Gen.oracle, List.getElem?_map]
    rcases e : t[i]? with _ | _ | st
    · exact Lift.pure (.inr (.inr ⟨rfl, rfl, rfl, hk⟩))
    · exact Lift.pure (.inr (.inr ⟨rfl, rfl, rfl, hk⟩))
    simp only [Option.map_some, run_map]
    refine Lift.map_iff (Lift.mono_support
      (Φ := fun o o' => Hit Good G o'.2 ∨ o = o') ?_ ?_)
    · simp only [dummyGen, forget, run_bind]
      refine Lift.bind_same _ fun o ho => ?_
      split_ifs
      · rw [run_map, run_map]
        exact Lift.map_iff ((lift_forFin (Named Good G · st) (fun _ _ g h => h.mono g)
          (fun i L h => lift_devOut h _ _) _
          (keep (Client.run_grows _ _ o ho) st (List.mem_of_getElem? e))).mono
          (fun _ _ h => h.imp_right fun e => by rw [e]) le_rfl)
      · exact Lift.refl _ fun _ _ => .inr rfl
    · rintro a - b hb (hit | rfl)
      · exact .inr (.inl hit)
      · refine .inr (.inr ⟨rfl, rfl, by simp [List.map_set], fun s hs => ?_⟩)
        exact keep (Client.run_grows _ _ _ hb) s ((List.mem_or_eq_of_mem_set hs).resolve_right (by simp))

/-- A bound on the chance that an input is zero or cancels the key, after `T` protocol hashes. -/
noncomputable def zeroErr (S : Suite) (εx εT : ℝ≥0∞) (T : ℕ) : ℝ≥0∞ :=
  T * (T / Fintype.card S.H.Kid + 3 * εx + T * εT)

variable {env : Comp S.CQ (S.CRo S.Outs) α} {qH qS qF : ℕ} (hH : env.Cost CQ.wH qH)
  (hS : env.Cost CQ.wS qS) (hF : env.Cost CQ.wF qF) {cpk cvk : ℕ} {εx εT : ℝ≥0∞}
include hH hS hF

/-- All-dummy clients are ideal clients, up to one session error per start and undefined values. -/
theorem dummyGen_close' (hC : S.cl.Costs cp cv) (hK : S.pk.Costs cpk cvk) (hs : S.H.Spread εx εT)
    {ε} (Z : DummySession X cp (qH + S.P.blindTries * cp * qS) ε) :
    Close (qS * ε + S.zeroErr εx εT (qH + 2 * qS + (1 + 2 * S.P.nMain) * qF))
      ((dummyGen Good).run G env) (S.idealClients X Good G false (env.subst upC)) := by
  rw [add_comm]
  refine ((dummy_total hK env).mono ?_).trans (totalGen_close hC Z hH hS)
  refine le_trans ?_ (badH_le (kf := keyG Good G) hs _ (toH_bound
    (Cost.sim (total_wP (Good := Good) (G := G)) ((hH.add (hS.smul _)).add (hF.smul _)) [])
    ([], [])))
  rw [run_toH _ S.noLogs, Pr_map]

theorem dummyGen_close {δ ε₂} (hC : S.cl.Costs cp cv) (hK : S.pk.Costs cpk cvk)
    (hZ : X.ZK (fun _ _ _ => True) cp δ) (hW : S.ShortWhp ε₂) (hs : S.H.Spread εx εT) :
    Close (qS * (S.tries δ ε₂ (qH + S.P.blindTries * cp * qS) * (δ (qH + S.P.blindTries * cp * qS) + ε₂))
        + S.zeroErr εx εT (qH + 2 * qS + (1 + 2 * S.P.nMain) * qF))
      ((dummyGen Good).run G env) (S.idealClients X Good G false (env.subst upC)) :=
  dummyGen_close' hH hS hF hC hK hs (dummy_session hC hZ hW _)

omit hH hS hF in
theorem cost_upC {w : S.CQ → ℕ} {n} (h : env.Cost w n) : (env.subst upC).Cost w n :=
  Cost.subst (by rintro (_ | _ | _); exacts [Cost.ask _, Cost.ask _, (Cost.ask _).map _]) h

/-- **Real clients against all-dummy clients.** -/
theorem typed_sim_close {δ εpk ε₁ ε₂} (h : S.ClientHyp X Good cp cvk δ εpk ε₁ ε₂ εx εT) :
    Close (S.clientErr cp cvk δ εpk ε₁ ε₂ εx εT qH qS qF
        + (qS * (S.tries δ ε₂ (qH + S.P.blindTries * cp * qS) * (δ (qH + S.P.blindTries * cp * qS) + ε₂))
          + S.zeroErr εx εT (qH + 2 * qS + (1 + 2 * S.P.nMain) * qF)))
      (S.realClients G (env.subst upC)) ((dummyGen Good).run G env) :=
  let ⟨⟨_, hC⟩, ⟨_, hK⟩, hZ, hV, hW, ⟨_, hE⟩, hs⟩ := h
  (clients_close hC hK hZ hV hW hE hs G _ (cost_upC hH) (cost_upC hS) (cost_upC hF)).trans
    (dummyGen_close hH hS hF hC hK hZ hW hs).symm

end Sylvanite.Suite
