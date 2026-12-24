import Sylvanite.Proof.Math.Leak.QPrfGoals
/-! From the real game to game R4 when KeyGen leaks. The proofs follow Proof/Math/Quantum/PrfExt*, PrfMain. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Sylvanite.Comp hiding pure
open Quantum hiding hon
open Suite Suite.QPrf QPrfL Function Bridge Seeding Model Scheme Privacy Quantum.Points
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (L : N.Shows) (T : Setting C N) {u : ℕ}

noncomputable def keysK (u : ℕ) : Comp (Q₂ C N) (R₂ C N) (List (Made C N)) :=
  ((typK L T).keys u).subst (ask₂ C N)

theorem keysK_eq (u : ℕ) : keysK L T u = iter (mkK L T) u := by
  have : ∀ u, (typK L T).keys u = iter (typK L T).make u := fun u => by
    induction u with
    | zero => rfl
    | succ n ih => rw [Scheme.keys, ih]; rfl
  rw [keysK, this]; exact iter_subst _ _ _

theorem phaseK_eq (u) : phaseK L T u = (keysK L T u).run (ro (unif (R₂ C N))) [] := by
  rw [keysK_eq]; rfl

/-- The servers, for fresh keys and the calls of a slim adversary. -/
noncomputable def thinK (q : Srv) (s : (typK L T).Servers) :
    Comp (TQ C N) (TR C N) (q.Ans ℕ × (typK L T).Servers) :=
  if wThin q = 0 then (typK L T).servers q s else pure (q.idle, s)

theorem thinK_cost (q s) : (thinK L T q s).Cost (Sum.elim (fun _ => 1) fun _ => 0) 0 := by
  have z : ∀ {α} (c : (C.seeding N).M α), (liftR c : Comp (TQ C N) (TR C N) α).Cost
      (Sum.elim (fun _ => 1) fun _ => 0) 0 := fun c => Cost.liftR (Cost.zero c)
  have key : ∀ {β} i (d : β) (c : (typK L T).SK → Bytes → Comp (TQ C N) (TR C N) β),
      (∀ a b, (c a b).Cost (Sum.elim (fun _ => 1) fun _ => 0) 0) →
      ((typK L T).onKey s i d c).Cost (Sum.elim (fun _ => 1) fun _ => 0) 0 := fun i d c h => by
    unfold Scheme.onKey; split
    exacts [(h _ _).map _, .pure _ _]
  unfold thinK
  split
  swap; · exact .pure _ _
  rename_i h
  cases q with
  | key src =>
    cases src
    swap; · cases h
    simp only [servers, newSeed]
    refine .sample _ _ _ fun seed => Cost.bind (m := 0) (c := (typK L T).keyGen seed) ?_ fun _ => .pure _ _
    simp only [typK, typed]
    split
    exacts [.pure _ _, z _]
  | corrupt i => simp only [servers]; exact key _ _ _ fun _ _ => .pure _ _
  | upkeep i => simp only [servers]; exact key _ _ _ fun _ _ => ((z _).map _).map _
  | eval i t r => simp only [servers]; exact key _ _ _ fun _ _ => (z _).map _
  | value i t x => simp only [servers]; exact key _ _ _ fun _ _ => ((z _).map _).map _
  | _ => cases h

variable {M : Reg (TQ C N)} {α : Type}

theorem real_eqK (A : (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α) (hA : Calls A wThin 0) :
    (typK L T).fresh.real A = ((qrom (RV C N) (regV T M)).run
      (serve (fun q s => (thinK L T q s).subst askV) (advV T A) {})).map Prod.fst := by
  have e : serve (typK L T).fresh.servers A {} = serve (thinK L T) A {} := by
    refine Cost.sim_congr hA ?_ _
    rintro (x | q) s h
    · rfl
    have h' : wThin q = 0 := h
    simp only [thinK, h', if_true]
    exact congrArg hon (fresh_servers _ q s h')
  rw [Scheme.real, run_map', e]
  congr 1
  refine ((lay C N).qrom_serve (Emb.keep_law _) _ (fun q s => (thinK L T q s).subst askZ) A _
    fun H₁ H₂ q s => ?_).trans ((toV C N).keep.qrom_serve (toV C N).keep_law _ _ _ _
    fun H₁ H₂ q s => ?_)
  · rw [eval_subst_of (fun | .inl _ => Classical.arbitrary Block | .inr q => H₁ q)
      H₁ askZ (by rintro (q | q) <;> rfl)]
    refine (thinK_cost L T q s).eval_congr ?_
    rintro (x | x) hx
    · cases hx
    · rfl
  · rw [eval_subst_of (pullT H₁) _ askZ (by rintro (q | (q | q | q) | q) <;> rfl),
      eval_subst_of (pullT H₁) _ askV (eval_askV H₁)]

/-- The servers' state after the keys phase. -/
def afterS (ks : List (Made C N)) : (typK L T).Servers := { keys := ks.map Prod.snd }

variable (H : ∀ q, RV C N q)

theorem run_newKeysK {M : Reg (QV C N)} (u) (ψ) :
    Comp.run (Local.both (M := M) H fun q s => ((thinK L T q s).subst askV).eval H)
      (newKeys (M := qrom (RV C N) M) u) (ψ, {}) =
      (((typK L T).keys u).eval (pullT H)).map fun ks : List (Made C N) =>
        (shown ks, ψ, afterS L T ks) := by
  have step : ∀ ks, ((thinK L T (.key none) (afterS L T ks)).subst askV).eval H =
      ((typK L T).make.eval (pullT H)).map fun k : Made C N =>
        (([k.1], k.2.map fun k => (k.2, kref C k.1.1.kid)), afterS L T (ks ++ [k])) := fun ks => by
    simp only [eval_subst_of (pullT H) _ askV (eval_askV H), thinK, wThin, if_true, servers, newSeed,
      make, eval_bind, eval_map, eval_coin, PMF.bind_map, PMF.map_bind, Function.comp_def, pure_def,
      eval_pure]
    erw [PMF.map_bind]
    congr 1; funext seed
    refine congrArg (PMF.bind _) (funext fun k => ?_)
    exact congrArg PMF.pure (Prod.ext rfl (congrArg (fun l => ({ keys := l } : (typK L T).Servers))
      (List.map_append (f := Prod.snd) (l₁ := ks) (l₂ := [k])).symm))
  induction u with
  | zero => exact (PMF.pure_map (fun ks : List (Made C N) => (shown ks, ψ, afterS L T ks)) []).symm
  | succ n ih =>
    simp only [newKeys, Scheme.keys]
    erw [run_bind, ih, eval_bind, PMF.bind_map, PMF.map_bind]
    congr 1; funext ks
    simp only [Function.comp_def, srv, Model.call]
    erw [run_map, run_ask]
    simp only [Local.both, step, eval_bind, PMF.map_bind, PMF.map_comp, pure_def, eval_pure]
    erw [PMF.map_comp]
    refine Eq.trans ?_ (PMF.map_comp (fun a : Made C N => ks ++ [a]) _ _).symm
    refine congrArg (PMF.map · _) (funext fun k => Prod.ext ?_ rfl)
    exact (List.map_append (l₁ := ks) (l₂ := [k])).symm

variable (d : (C.suite N).ServerKey) (ks : List (Made C N))

theorem thinK_eq (q : Srv) (hq : q.wFat = 0) (s) : thinK L T q s = thin T q s := by
  cases q <;> first
    | cases hq; done
    | (simp only [thinK, thin, wThin, hq, if_true, servers]
       exact (onKey_eq ..).trans (Eq.symm ((onKey_eq (typ T) s _ _ _).trans rfl)))

theorem run_transCK (hl : ks.length = u) (hd : Distinct u ks) (q : Srv) (hq : q.wFat = 0) :
    (thinK L T q (afterS L T ks)).eval (pullT H) =
      ((transC T (pos u ks) (fun j => (sks u d ks j).pub) (secs u ks) accB q).run
        (gV H d ks) ()).map fun o => (o.1, afterS L T ks) :=
  (congrArg _ (thinK_eq L T q hq _)).trans (run_transC T H d ks hl hd q hq)

theorem eval_playK (hl : ks.length = u) (hd : Distinct u ks) {M : Reg (QV C N)}
    {A : Comp ((Op (RV C N) M ⊕ QV C N) ⊕ Srv) (SumR (SumR OpR (RV C N)) (Srv.Ans ℕ)) α}
    (hA : A.Cost (Sum.elim (fun _ => 0) Srv.wFat) 0) :
    (A.run (Local.both H fun q s => ((thinK L T q s).subst askV).eval H) (M.init, afterS L T ks)).map
      Prod.fst =
    (((den (fun q => ask (R := VR C N u Bool) (.inl q)) (A.subst
      (trans T (pos u ks) (fun j => (sks u d ks j).pub) (secs u ks) accB))).sim
      ((C.suite N).cl.serveV (ctxOf fun j => (sks u d ks j).pub) (decSrv (sks u d ks))) ()).eval
      H).map Prod.fst := by
  rw [eval_sim]
  change _ = (Comp.run (gV H d ks) _ _).map _
  rw [run_den_at (H := H) (fun q s => by simp [gV, ProofSys.serveV, PMF.pure_map]), run_subst,
    hA.run_map_zero (fun s : Ket M.W × Unit => (s.1, afterS L T ks)) ?_ (M.init, ()), PMF.map_comp,
    PMF.map_comp]
  · rfl
  rintro (((I | q) | q) | q) ⟨ψ, ⟨⟩⟩ h
  · simp [Local.both, opAt, trans, fixAt, PMF.map_comp, Function.comp_def]
  · simp [Local.both, opAt, trans, fixAt, PMF.pure_map]
  · simp [Local.both, trans, fixAt, gV, ProofSys.serveV, PMF.pure_map]
  · simp only [Local.both, trans, run_fixAt_liftR, eval_subst_of (pullT H) _ askV (eval_askV H),
      run_transCK L T H d ks hl hd q h, PMF.map_comp]
    rfl

variable {L T} (hm : Makes L T)
include hm

theorem cost_keysK (u) : ((typK L T).keys u).Cost QPrf.wKey 0 := by
  induction u with
  | zero => exact .pure _ _
  | succ n ih =>
    exact .bind (m := 0) ih fun _ => .bind (m := 0) (.sample _ _ _ fun s => hm.cost s)
      fun _ => .pure _ _

theorem eval_keysK : (liftR (keysK L T u) : Comp (QV C N) (RV C N) _).eval H =
    ((typK L T).keys u).eval (pullT H) := by
  let F : ∀ q, TR C N q := fun
    | .inr (.inl (.inr (.inl q))) => Classical.arbitrary ((C.suite N).cl.R q)
    | q => pullT H q
  erw [Suite.eval_liftR, keysK, eval_subst_of F _ _ (by rintro (q | (q | q | q) | q) <;> rfl)]
  refine (cost_keysK hm u).eval_congr ?_
  rintro (q | (q | q | q) | q) hq
  all_goals first | rfl | cases hq

theorem mkK_bare : (mkK L T).Cost wUse₂ 0 := by
  refine Cost.subst (w := QPrf.wKey) (fun q => ?_) (.sample _ _ _ fun s => hm.cost s)
  rcases q with q | ((_ | _ | _ | _ | _ | _) | q | q) | q <;>
    first | exact .pure _ _ | exact Cost.ask _ | exact (Cost.ask _).mono (Nat.zero_le _)

theorem phaseK_support {u} : ∀ o ∈ (phaseK L T u).support, o.1.length = u ∧ Bare o.2 ∧
    ∀ j k, key? o.1 j = some k → Decrypts k.1.1 := fun o ho => by
  have m : (mkK L T).Ends fun o => ∀ k, o.2 = some k → Decrypts k.1.1 :=
    Final.QPrf.ends_subst (.sample _ _ hm.ends) _
  have e := Ends.support (iter_ends m u) _ _ o ho
  refine ⟨e.1, Bare.run (by simpa using iter_cost (mkK_bare hm) u) (L := []) rfl o ho, fun j k h => ?_⟩
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  exact e.2 a (List.mem_of_getElem? ha) k h

theorem sks_decryptsK {o} (ho : o ∈ (phaseK L T u).support) {d} (hd : Decrypts d) (j) :
    Decrypts (sks u d o.1 j) := by
  unfold sks
  cases e : key? o.1 j
  exacts [hd, (phaseK_support hm o ho).2.2 _ _ e]

omit H ks
variable (A₁ : Rest M α)

theorem real_le_wholeK (hA : ∀ m, Calls (A₁ m) Srv.wFat 0) (E : α → Prop) :
    Pr ((typK L T).fresh.real (newKeys u >>= A₁)) E ≤ Ex (phaseK L T u) fun o =>
      Pr ((whole T (u := u) d A₁ o.1).run (prodH (C.suite N).cl.ro (ro (unif (R₂ C N)))) ([], o.2))
        fun r => E r.1.1 ∨ ¬ Distinct u o.1 := by
  rw [real_eqK L T _ (Cost.bind (m := 0) (calls_newKeys u) fun m => Cost.mono_weight
    (by rintro (x | (_ | _) | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [wThin, Srv.wFat]) (hA m)),
    Pr_map]
  erw [qrom_run]
  refine (needP (c' := liftR (keysK L T u) >>= fun ks => (ks, ·) <$> whole T (u := u) d A₁ ks)
    (E' := fun r => E r.2.1 ∨ ¬ Distinct u r.1) (fun H => ?_) []).trans ?_
  · erw [eval_den, Local.serve_eq, evalAt_serve]
    rw [Pr_map, advV]
    erw [adv_newKeys, adv_newKeys, run_bind, run_newKeysK]
    erw [eval_bind, eval_keysK H hm, PMF.bind_map, pr_bind_ex, pr_bind_ex]
    refine ex_mono _ fun ks hk => ?_
    by_cases hd : Distinct u ks
    swap
    · exact (Pr_le_one _ _).trans (by rw [eval_map, Pr_map]; simp [hd, Pr, PMF.toOuterMeasure_apply])
    have := congrArg (Pr · E) (eval_playK L T H d ks (keys_length hk) hd (A := advV T (A₁ (shown ks)))
      (Cost.mono_weight (by rintro (((I | q) | q) | g) <;> exact le_rfl) (advV_calls T (hA _))))
    simp only [Pr_map] at this
    rw [eval_map, Pr_map]
    exact this.le.trans (Pr_mono _ fun _ _ h => .inl h)
  · have := out_join (liftR (keysK L T u) >>= fun ks => (ks, ·) <$> whole T (u := u) d A₁ ks) [] []
    erw [this]
    rw [Pr_map, run_bind, pr_bind_ex]
    have e : (liftR (keysK L T u) : Comp (QV C N) (RV C N) _).run
        (prodH (ro (unif (C.suite N).cl.R)) (ro (unif (R₂ C N)))) ([], []) =
        (phaseK L T u).map fun o => (o.1, [], o.2) := by
      rw [phaseK_eq, run_map_state' (fun L => (([] : (C.suite N).cl.L), L))
        (h' := fun q => prodH (ro (unif (C.suite N).cl.R)) (ro (unif (R₂ C N))) (.inr q))
        (fun _ _ => rfl)]
      exact run_subst_ask (R := RV C N) Sum.inr _ _ _
    rw [e, ex_map]
    simp only [run_map, Pr_map]
    rfl

omit d A₁

theorem phaseK_fst : (phaseK L T u).map Prod.fst = T.model.run (hon ((typK L T).keys u)) := by
  rw [phaseK_eq, romT_run, flat_hon]
  refine Eq.symm ((@out_of_local _ _ _ _ _ _ _ _ _ _ (_) (_) (_) (_) (_) (_) T.β.toLocal T.β.toLocal_law _
    (((typK L T).keys u).subst askZ) fun H₁ H₂ => ?_).trans ((out_of_local (toV C N).keep (toV C N).keep_law
      (c₁ := liftR (keysK L T u)) fun H₁ H₂ => ?_).trans ?_))
  · rw [T.eval_subst_lower, eval_subst_of
      (fun | .inl _ => Classical.arbitrary Block | .inr q => H₁ q) H₁ askZ
      (by rintro (q | q) <;> rfl)]
    refine (cost_keysK hm u).eval_congr ?_
    rintro (x | x) hx
    · cases hx
    · have := (T.eval_lower _ (.inr x)).symm.trans (T.β.eval_read_toLocal H₁ H₂ x)
      simpa using congrArg PMF.support this
  · erw [eval_keysK _ hm, eval_subst_of (pullT H₁) _ askZ (by rintro (q | (q | q | q) | q) <;> rfl)]
    rfl
  · erw [out_join (liftR (keysK L T u)) [] [], run_liftR, PMF.map_comp]
    rfl

/-- When `typK` is fresh with `ε` and `u` is at most the number of key ids, the chance that two of the `u` keys of the
keys phase have one id is at most `u.choose 2 * ε`. -/
theorem clash_leK (hu : u ≤ Fintype.card (C.suite N).H.Kid) {ε}
    (h : (typK L T).FreshCore T.model ε) :
    Pr (phaseK L T u) (fun o => ¬ Distinct u o.1) ≤ u.choose 2 * ε := by
  refine le_trans ?_ (keys_fresh T.pointwise h u)
  rw [← phaseK_fst hm]
  erw [Pr_map]
  exact Pr_mono _ fun o _ hd hp => hd (distinct_of_pairwise T hu hp)

end Sylvanite.Final.QPrf
