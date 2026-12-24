import Sylvanite.Proof.Math.Final.SimDefs
/-! `Gen` clients with the two-level key id and hashed seed expansion are a mixture of typed ones. -/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp Privacy

namespace Suite
variable {S : Suite} {O α : Type} (Γ : S.Gen O)

def envAo (g : S.H.Seed → S.H.RA) : ∀ q : S.CQ, Comp S.CQ (S.CRo O) (S.CRo O q)
  | .hash (.inl (.expA s)) => .pure (g s)
  | q => ask q

theorem envAo_of {g : S.H.Seed → S.H.RA} {q : S.Q} (h : ∀ s, q ≠ .inl (.expA s)) :
    envAo (O := O) g (.hash q) = ask (CQ.hash q) := by
  rcases q with q | q
  · cases q with
    | expA s => exact absurd rfl (h s)
    | _ => rfl
  · rfl

theorem checkKey_fixA' (g : S.H.Seed → S.H.RA) (pk π) :
    (S.checkKey pk π).subst (fixA g) = S.checkKeyG (S.H.toA ∘ g) pk π := by
  simp only [checkKey, checkKeyG, subst_bind, Function.comp]
  erw [subst_ask]
  simp only [fixA, pure_bind']
  cases S.H.toA (g pk.seed) with
  | none => rfl
  | some A =>
    simp only [Option.elim, checkKeyWith, subst_bind, fixA_quiet g (quiet_pk _)]
    congr 1; funext b; split_ifs <;> rfl

theorem Gen.fixA (g : S.H.Seed → S.H.RA) (q s) : (Γ.oracle S.checkKey q s).subst (fixA g) =
    (envAo g q).sim (Γ.oracle (S.checkKeyG (S.H.toA ∘ g))) s := by
  cases q with
  | hash q =>
    by_cases hq : ∀ s, q ≠ .inl (.expA s)
    · rw [envAo_of hq, sim_ask]
      simp only [Gen.oracle, subst_map]; erw [subst_ask, (fixA_of hq).1]
    · push Not at hq; obtain ⟨s, rfl⟩ := hq; rfl
  | start pk π tag inputs =>
    simp only [envAo, sim_ask, Gen.oracle, subst_bind, checkKey_fixA']
    congr 1; funext o
    cases o with
    | none => rfl
    | some ck => simp only [subst_map, fixA_quiet g (Γ.quietB ..)]
  | finish i resp =>
    simp only [envAo, sim_ask, Gen.oracle]
    split
    · rw [subst_map, fixA_quiet g (Γ.quietF ..)]
    · rfl

theorem Gen.eager (env : Comp S.CQ (S.CRo O) α) :
    ((env.sim (Γ.oracle S.checkKey) []).run S.rom S.noLogs).map (fun o => o.1.1) =
      (uniformOfFintype (S.H.Seed → S.H.RA)).bind fun g =>
        Γ.run (S.H.toA ∘ g) (env.subst (envAo g)) := by
  have := congrArg (PMF.map Prod.fst) (eager_expA (env.sim (Γ.oracle S.checkKey) []))
  rw [PMF.map_comp, PMF.map_bind] at this
  refine this.trans ?_
  congr 1; funext g
  simp only [Gen.run, subst_sim, sim_subst, Gen.fixA, PMF.map_comp]; rfl

end Suite

namespace Seeding
open Suite
variable {S : Suite} {Z : Seeding S} {O α : Type} (Γ : S.Gen O)

abbrev EnvO (Z : Seeding S) (O : Type) := Comp (S.CQ ⊕ Z.XQ) (SumR (S.CRo O) Z.XR)

variable (Z) in
/-- The clients over the seeded oracles. -/
noncomputable def genOracle : ∀ q : S.CQ ⊕ Z.XQ, List (Option Γ.St) →
    Z.M (SumR (S.CRo O) Z.XR q × List (Option Γ.St))
  | .inl (.hash q), s => (·, s) <$> ask (Q := Z.Q) (R := Z.R) (.inl q)
  | .inl q, s => Z.lift (Γ.oracle S.checkKey q s)
  | .inr x, s => (·, s) <$> extra x

variable (Z) in
noncomputable def genRun (env : Z.EnvO O α) : PMF α :=
  ((env.sim (Z.genOracle Γ) []).run Z.rom Z.noLogs).map fun o => o.1.1

noncomputable def genC : ∀ q : S.CQ ⊕ Z.XQ, List (Option Γ.St) →
    Z.C (SumR (S.CRo O) Z.XR q × List (Option Γ.St))
  | .inl (.hash q), s => (·, s) <$> direct (.inl q)
  | .inl (.start pk π tag inputs), s => do
    let _ ← direct (.inr (.kid1 pk))
    let _ ← direct (.inr (.kid2 π))
    liftL (Γ.oracle S.checkKey (.start pk π tag inputs) s)
  | .inl (.finish i resp), s => liftL (Γ.oracle S.checkKey (.finish i resp) s)
  | .inr x, s => (·, s) <$> direct (.inr x)

theorem lower_genC {β} (env : Z.EnvO O α) (k : α × List (Option Γ.St) → Z.M β) (s L) :
    (((env.sim (genC Γ) s).subst Z.lowerK >>= k).run Z.rom L).map Prod.fst =
      ((env.sim (Z.genOracle Γ) s >>= k).run Z.rom L).map Prod.fst := by
  induction env generalizing s L with
  | pure a => rfl
  | sample p f ih => simp only [sim_sample, subst_sample, sample_bind, run_sample, PMF.map_bind, ih]
  | query q f ih =>
    have key : ∀ c : Z.M _, ((c >>= fun o : _ × List (Option Γ.St) =>
        ((f o.1).sim (genC Γ) o.2).subst Z.lowerK >>= k).run Z.rom L).map Prod.fst =
        ((c >>= fun o => (f o.1).sim (Z.genOracle Γ) o.2 >>= k).run Z.rom L).map Prod.fst :=
      fun c => by simp only [run_bind (c := c), PMF.map_bind, ih]
    simp only [sim_query, subst_bind, bind_assoc]
    rw [key]
    rcases q with q | x
    · cases q with
      | hash q => rfl
      | start pk π tag inputs =>
        simp only [genC, subst_bind, subst_liftL, bind_assoc]
        exact (drop_extra (.kid1 pk) _ L).trans (drop_extra (.kid2 π) _ L)
      | finish i resp => simp only [genC, subst_liftL]; rfl
    · rfl

def viaG (q : S.Q) : Comp S.CQ (S.CRo O) (S.R q) := ask (Q := S.CQ) (R := S.CRo O) (.hash q)

noncomputable def envSimO : ∀ q : S.CQ ⊕ Z.XQ, Z.Tab →
    Comp S.CQ (S.CRo O) (SumR (S.CRo O) Z.XR q × Z.Tab)
  | .inl (.hash q), t => (raiseB q t).subst viaG
  | .inl (.start pk π tag inputs), t => do
    let t ← (reg pk π t).subst viaG
    (·, t) <$> ask (Q := S.CQ) (R := S.CRo O) (.start pk π tag inputs)
  | .inl (.finish i resp), t => (·, t) <$> ask (Q := S.CQ) (R := S.CRo O) (.finish i resp)
  | .inr x, t => (raiseX x t).subst viaG

variable (Z) in
noncomputable def typedEnvO (g : S.H.Seed → S.H.RA) (env : Z.EnvO O α) : Comp S.CQ (S.CRo O) α :=
  (Prod.fst <$> env.sim envSimO ([], [])).subst (envAo g)

theorem sim_viaG (chk) (c : S.M α) (s) : (c.subst viaG).sim (Γ.oracle chk) s = (·, s) <$> c := by
  rw [sim_subst]
  exact (Cost.zero c).sim_quiet (fun q s _ => sim_ask _ _ _) s

theorem run_startO {pk π tag inputs} {t : Z.Tab} (h : regP pk π t = PMF.pure t) (s) (L : S.Logs) :
    ((Γ.oracle S.checkKey (.start pk π tag inputs) s).sim hon t).run S.rom L =
      ((·, t) <$> Γ.oracle S.checkKey (.start pk π tag inputs) s).run S.rom L := by
  simp only [Gen.oracle, sim_bind, run_bind, run_checkKey h, run_map, PMF.bind_map, PMF.map_bind,
    Function.comp_def]
  congr 1; funext o
  rcases o with ⟨_ | ck, L⟩
  · simp [PMF.pure_map]
  · simp [hon_quiet ((Γ.quietB ..).mono_weight wKid_le), PMF.map_comp, Function.comp_def]

theorem quiet_finishO (chk i resp s) : (Γ.oracle chk (.finish i resp) s).Cost wKey 0 := by
  simp only [Gen.oracle]
  split
  exacts [(Γ.quietF ..).map _, .pure _ _]

theorem both_genC (env : Z.EnvO O α) (L) :
    (((env.sim (genC Γ) []).sim Z.both ([], [])).run S.rom L).map (fun o => o.1.1.1) =
      (((Prod.fst <$> env.sim envSimO ([], [])).sim (Γ.oracle S.checkKey) []).run S.rom L).map
        fun o => o.1.1 := by
  rw [sim_map, sim_sim, sim_sim, run_map, run_map, run_map]
  let h' : ∀ q, Z.Tab × List (Option Γ.St) →
      S.M (SumR (S.CRo O) Z.XR q × Z.Tab × List (Option Γ.St)) := fun q s =>
    (fun o => (o.1.1, o.1.2, o.2)) <$> (envSimO q s.1).sim (Γ.oracle S.checkKey) s.2
  rw [run_sim_congr (h' := fun q s => (fun o => (o.1, o.2.swap)) <$> h' q s.swap)]
  · erw [sim_map_state (τ := Z.Tab × List (Option Γ.St)) Prod.swap (h' := h') (fun _ _ => rfl) env
      (([], []), [])]
    simp only [run_map, PMF.map_comp]; rfl
  rintro q ⟨s, t⟩ L
  rcases q with q | x
  · cases q with
    | hash q =>
      simp only [h', genC, envSimO, sim_viaG, sim_map, direct]; erw [sim_ask]
      simp [both, raise]
    | start pk π tag inputs =>
      have e : (genC Γ (.inl (.start pk π tag inputs)) s).sim Z.both t =
          reg pk π t >>= fun t => (Γ.oracle S.checkKey (.start pk π tag inputs) s).sim hon t := by
        simp only [genC, sim_bind, sim_liftL, reg, bind_assoc, direct]
        erw [sim_ask]
        congr 1
      simp only [h', e, envSimO, sim_bind, sim_viaG, sim_map, run_map, run_bind, run_reg,
        PMF.bind_map, PMF.map_bind, Function.comp_def, Prod.swap]
      refine bind_congr_support _ fun t' ht => ?_
      erw [run_startO Γ (regP_mem ht), sim_ask]
      simp only [run_map, PMF.map_comp]; rfl
    | finish i resp =>
      simp only [h', genC, envSimO, sim_map, sim_liftL]
      erw [sim_ask, hon_quiet ((quiet_finishO Γ ..).mono_weight wKid_le)]
      simp
  · simp only [h', genC, envSimO, sim_viaG, sim_map, direct]; erw [sim_ask]
    simp [both, raise]

theorem cost_genC {env : Z.EnvO O α} {T : ℕ}
    (hH : env.Cost (fun q => wHC q + 5 * Sum.elim CQ.wS (fun _ => 0) q) T) :
    ((env.sim (genC Γ) []).subst Z.lowerK).Cost Z.wK T := by
  rw [subst_sim]
  refine Cost.sim (fun q s => ?_) hH _
  rcases q with q | x
  · cases q with
    | hash q => exact ((Cost.ask (w := Z.wK) (.inl q)).map _).mono (Nat.zero_le _)
    | start pk π tag inputs =>
      simp only [genC, subst_bind, subst_liftL]
      refine .bind' (Cost.ask (w := Z.wK) (.inr (.kid1 pk))) (fun _ => .bind'
        (Cost.ask (w := Z.wK) (.inr (.kid2 π))) (fun _ => cost_lift (n := 1) ?_) (Nat.le_refl 4))
        (Nat.le_refl 5)
      refine .bind' (m := 0) (cost_checkKey ..) (fun o => ?_) le_rfl
      cases o
      exacts [.pure _ _, ((Γ.quietB ..).mono_weight wKid_le).map _]
    | finish i resp =>
      simp only [genC, subst_liftL]; exact cost_lift_quiet (quiet_finishO Γ ..)
  · exact ((Cost.ask (w := Z.wK) (.inr x)).map _).mono (by cases x <;> simp [wK, wX, wHC])

theorem genRun_close {env : Z.EnvO O α} {qH qS : ℕ} (hH : env.Cost wHC qH)
    (hS : env.Cost (Sum.elim CQ.wS fun _ => 0) qS) :
    Close (2 * Z.kidErr (qH + 5 * qS)) (Z.genRun Γ env)
      ((uniformOfFintype (S.H.Seed → S.H.RA)).bind fun g =>
        Γ.run (S.H.toA ∘ g) (Z.typedEnvO g env)) := by
  have c := (both_close _ (cost_genC Γ (hH.add (hS.smul 5)))).map Prod.fst
  have l := lower_genC Γ env .pure [] Z.noLogs
  rw [bind_pure', bind_pure'] at l
  rw [l, PMF.map_comp, PMF.map_comp] at c
  have b := (both_genC Γ env S.noLogs).trans (Γ.eager _)
  exact (c.trans (Close.of_eq (ε := 0) b)).mono (add_zero _).le

theorem cost_typedEnvO {env : Z.EnvO O α} {w : S.CQ → ℕ} {a n : ℕ} (hw : ∀ q, w (.hash q) = a)
    (h : env.Cost (Sum.elim w fun _ => a) n) (g) : (Z.typedEnvO g env).Cost w n := by
  have via : ∀ {β} {c : S.M β}, c.QBound 1 → (c.subst (viaG (O := O))).Cost w a := fun hc =>
    (Cost.subst (w := fun _ => a * 1)
      (fun q => (Cost.ask (w := w) (.hash q)).mono (by simp [hw])) (hc.smul a)).mono (by simp)
  refine Cost.subst (w := w) (fun q => ?_) ((Cost.sim (fun q t => ?_) h _).map _)
  · unfold envAo; split
    exacts [.pure _ _, Cost.ask _]
  rcases q with q | x
  · cases q with
    | hash q => exact (via (qb_raiseB ..)).mono (by simp [hw])
    | start =>
      exact .bind0 (Cost.subst (fun q => Cost.ask _) (qb_reg ..)) fun _ => (Cost.ask _).map _
    | finish => exact (Cost.ask _).map _
  · exact via (qb_raiseX ..)

/-- Two families of clients that are close in the typed world are close over the seeded oracles. -/
theorem genRun_close₂ (Γ' : S.Gen O) {env : Z.EnvO O α} {qH qS qF : ℕ} {ε : ℝ≥0∞}
    (hH : env.Cost wHC qH) (hS : env.Cost (Sum.elim CQ.wS fun _ => 0) qS)
    (hF : env.Cost (Sum.elim CQ.wF fun _ => 0) qF)
    (h : ∀ G (e : Comp S.CQ (S.CRo O) α), e.Cost CQ.wH qH → e.Cost CQ.wS qS → e.Cost CQ.wF qF →
      Close ε (Γ.run G e) (Γ'.run G e)) :
    Close (ε + 4 * Z.kidErr (qH + 5 * qS)) (Z.genRun Γ env) (Z.genRun Γ' env) :=
  (((genRun_close Γ hH hS).trans (Close.bind_left fun g _ => h _ _
    (cost_typedEnvO (fun _ => rfl) hH g) (cost_typedEnvO (fun _ => rfl) hS g)
    (cost_typedEnvO (fun _ => rfl) hF g))).trans (genRun_close Γ' hH hS).symm).mono
    (le_of_eq (by ring))

end Seeding
end Sylvanite
