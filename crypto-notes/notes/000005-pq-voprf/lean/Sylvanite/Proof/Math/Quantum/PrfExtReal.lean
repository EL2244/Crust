import Sylvanite.Proof.Math.Quantum.PrfPhase
import Sylvanite.Proof.Math.Quantum.PrfExtIdeal
import Sylvanite.Proof.Math.Final.TransferVia
/-! The real game on slim adversaries, as a program that has its proofs verified. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

theorem Comp.Cost.run_map_zero {Q α σ τ : Type} {R : Q → Type} {w : Q → ℕ} {c : Comp Q R α}
    (hc : c.Cost w 0) {h : ∀ q, σ → PMF (R q × σ)} {h' : ∀ q, τ → PMF (R q × τ)} (f : τ → σ)
    (e : ∀ q s, w q = 0 → h q (f s) = (h' q s).map fun o => (o.1, f o.2)) (s : τ) :
    c.run h (f s) = (c.run h' s).map fun o => (o.1, f o.2) := by
  generalize hn : 0 = n at hc
  induction hc generalizing s with
  | pure a n => simp [PMF.pure_map]
  | sample p k n _ ih => simp only [run_sample, PMF.map_bind, ih _ s hn]
  | query q k n _ ih =>
    simp only [run_query, e q s (by omega), PMF.bind_map, PMF.map_bind, Function.comp_def,
      ih _ _ (by omega)]

theorem Comp.Cost.sim_congr {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {w : Q → ℕ}
    {c : Comp Q R α} (hc : c.Cost w 0) {h h' : ∀ q, σ → Comp Q' R' (R q × σ)}
    (e : ∀ q s, w q = 0 → h q s = h' q s) (s : σ) : c.sim h s = c.sim h' s := by
  generalize hn : 0 = n at hc
  induction hc generalizing s with
  | pure a n => rfl
  | sample p k n _ ih => simp only [sim_sample, ih _ s hn]
  | query q k n _ ih => simp only [sim_query, e q s (by omega), ih _ _ (by omega)]

namespace Final.QPrf
open Quantum Suite Suite.QPrf Function Bridge Seeding Model Scheme Privacy
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}

noncomputable abbrev typ := typed T.W (attempts T.W) T.Good

def wThin : Srv → ℕ
  | .key none => 0
  | q => q.wFat

omit T in
theorem onKey_eq {Q R Leak β} (S : Scheme Q R Leak) (s i) (d : β) (c) : S.onKey s i d c =
    s.keys[i]?.join.elim (pure (d, s)) fun k => (·, s) <$> c k.1 k.2 := by
  unfold onKey
  rcases s.keys[i]? with _ | _ | _ <;> rfl

omit T in
theorem fresh_servers {Q R Leak} (S : Scheme Q R Leak) (q s) (h : wThin q = 0) :
    S.fresh.servers q s = S.servers q s := by
  cases q with
  | key src => cases src; exacts [by simp only [servers, newSeed]; rfl, by cases h]
  | corrupt i | upkeep i | eval i _ _ | value i _ _ =>
    simp only [servers]
    refine (onKey_eq ..).trans (Eq.symm ?_)
    exact (onKey_eq S s i _ _).trans rfl
  | _ => cases h

/-- The servers, for fresh keys and the calls of a slim adversary. -/
noncomputable def thin (q : Srv) (s : (typ T).Servers) :
    Comp (TQ C N) (TR C N) (q.Ans ℕ × (typ T).Servers) :=
  if wThin q = 0 then (typ T).servers q s else pure (q.idle, s)

theorem thin_cost (q s) : (thin T q s).Cost (Sum.elim (fun _ => 1) fun _ => 0) 0 := by
  have z : ∀ {α} (c : (C.seeding N).M α), (liftR c : Comp (TQ C N) (TR C N) α).Cost
      (Sum.elim (fun _ => 1) fun _ => 0) 0 := fun c => Cost.liftR (Cost.zero c)
  have key : ∀ {β} i (d : β) (c : (typ T).SK → Bytes → Comp (TQ C N) (TR C N) β),
      (∀ a b, (c a b).Cost (Sum.elim (fun _ => 1) fun _ => 0) 0) →
      ((typ T).onKey s i d c).Cost (Sum.elim (fun _ => 1) fun _ => 0) 0 := fun i d c h => by
    unfold onKey; split
    exacts [(h _ _).map _, .pure _ _]
  unfold thin
  split
  swap; · exact .pure _ _
  rename_i h
  cases q with
  | key src =>
    cases src
    swap; · cases h
    simp only [servers, newSeed]
    refine .sample _ _ _ fun seed => Cost.bind (m := 0) (c := (typ T).keyGen seed) ?_ fun _ => .pure _ _
    simp only [typ, typed]
    split
    exacts [.pure _ _, z _]
  | corrupt i => simp only [servers]; exact key _ _ _ fun _ _ => .pure _ _
  | upkeep i => simp only [servers]; exact key _ _ _ fun _ _ => ((z _).map _).map _
  | eval i t r => simp only [servers]; exact key _ _ _ fun _ _ => (z _).map _
  | value i t x => simp only [servers]; exact key _ _ _ fun _ _ => ((z _).map _).map _
  | _ => cases h

noncomputable def askZ : ∀ q : TQ C N, (C.seeding N).M (TR C N q)
  | .inl _ => pure (Classical.arbitrary Block)
  | .inr q => ask q

noncomputable def askV : ∀ q : TQ C N, Comp (QV C N) (RV C N) (TR C N q)
  | .inr (.inl (.inr (.inl q))) => ask (R := RV C N) (.inl q)
  | q => liftR (ask₂ C N q)

/-- The function on `TQ` that `askV` reads. -/
noncomputable def pullT (H : ∀ q, RV C N q) : ∀ q, TR C N q
  | .inl _ => Classical.arbitrary Block
  | .inr (.inl (.inl q)) => H (.inr (.inl q))
  | .inr (.inl (.inr (.inl q))) => H (.inl q)
  | .inr (.inl (.inr (.inr q))) => H (.inr (.inr (.inl q)))
  | .inr (.inr q) => H (.inr (.inr (.inr q)))

omit T in
theorem eval_askV (H : ∀ q, RV C N q) (q) : (askV q).eval H = PMF.pure (pullT H q) := by
  rcases q with q | (q | q | q) | q <;> rfl

variable {M : Reg (TQ C N)} {α : Type}

theorem real_eq (A : (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α) (hA : Calls A wThin 0) :
    (typ T).fresh.real A = ((qrom (RV C N) (regV T M)).run
      (serve (fun q s => (thin T q s).subst askV) (advV T A) {})).map Prod.fst := by
  have e : serve (typ T).fresh.servers A {} = serve (thin T) A {} := by
    refine Cost.sim_congr hA ?_ _
    rintro (x | q) s h
    · rfl
    have h' : wThin q = 0 := h
    simp only [thin, h', if_true]
    exact congrArg hon (fresh_servers _ q s h')
  rw [Scheme.real, run_map', e]
  congr 1
  refine ((lay C N).qrom_serve (Emb.keep_law _) _ (fun q s => (thin T q s).subst askZ) A _
    fun H₁ H₂ q s => ?_).trans ((toV C N).keep.qrom_serve (toV C N).keep_law _ _ _ _
    fun H₁ H₂ q s => ?_)
  · rw [eval_subst_of (fun | .inl _ => Classical.arbitrary Block | .inr q => H₁ q)
      H₁ askZ (by rintro (q | q) <;> rfl)]
    refine (thin_cost T q s).eval_congr ?_
    rintro (x | x) hx
    · cases hx
    · rfl
  · rw [eval_subst_of (pullT H₁) _ askZ (by rintro (q | (q | q | q) | q) <;> rfl),
      eval_subst_of (pullT H₁) _ askV (eval_askV H₁)]

omit T in
theorem adv_newKeys {Q Q₁ Q₂ R R₁ R₂} [DecidableEq Q₁] [DecidableEq Q₂] [∀ q, Fintype (R₂ q)]
    [∀ q, Nonempty (R₂ q)] [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
    [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)] (S : Quantum.Local (Q := Q) (Q₁ := Q₁) (Q₂ := Q₂) R R₁ R₂)
    {M : Reg Q} (u) (k : _ → (qrom R M).Adv Srv (Srv.Ans ℕ) α) (L) :
    S.adv (newKeys (M := qrom R M) u >>= k) L =
      (newKeys (M := qrom R₁ (S.reg M)) u >>= fun m => S.adv (k m) L) := by
  have : Comp.sim S.advStep (newKeys (M := qrom R M) (Leak := ℕ) u) L =
      (·, L) <$> newKeys (M := qrom R₁ (S.reg M)) u := by
    induction u with
    | zero => rfl
    | succ n ih =>
      simp only [newKeys]
      erw [sim_bind, ih]
      erw [bind_map_left, map_bind]
      rfl
  simp only [Local.adv]
  erw [sim_bind, this]
  erw [bind_map_left, map_bind]
  rfl

/-- The servers' state after the keys phase. -/
def after (ks : List (Made C N)) : (typ T).Servers := { keys := ks.map Prod.snd }

variable (H : ∀ q, RV C N q)

theorem run_newKeys {M : Reg (QV C N)} (u) (ψ) :
    Comp.run (Local.both (M := M) H fun q s => ((thin T q s).subst askV).eval H)
      (newKeys (M := qrom (RV C N) M) u) (ψ, {}) =
      (((typ T).keys u).eval (pullT H)).map fun ks : List (Made C N) =>
        (shown ks, ψ, after T ks) := by
  have step : ∀ ks, ((thin T (.key none) (after T ks)).subst askV).eval H =
      ((typ T).make.eval (pullT H)).map fun k : Made C N =>
        (([k.1], k.2.map fun k => (k.2, kref C k.1.1.kid)), after T (ks ++ [k])) := fun ks => by
    simp only [eval_subst_of (pullT H) _ askV (eval_askV H), thin, wThin, if_true, servers, newSeed,
      make, eval_bind, eval_map, eval_coin, PMF.bind_map, PMF.map_bind, Function.comp_def, pure_def,
      eval_pure]
    erw [PMF.map_bind]
    congr 1; funext seed
    refine congrArg (PMF.bind _) (funext fun k => ?_)
    exact congrArg PMF.pure (Prod.ext rfl (congrArg (fun l => ({ keys := l } : (typ T).Servers))
      (List.map_append (f := Prod.snd) (l₁ := ks) (l₂ := [k])).symm))
  induction u with
  | zero => exact (PMF.pure_map (fun ks : List (Made C N) => (shown ks, ψ, after T ks)) []).symm
  | succ n ih =>
    simp only [newKeys, keys]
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

noncomputable def gV : ∀ x : VQ C N u, Unit → PMF (VR C N u Bool x × Unit) := fun x s =>
  ((C.suite N).cl.serveV (ctxOf fun j => (sks u d ks j).pub) (decSrv (sks u d ks)) x s).eval H

omit T in
theorem key?_cases (hl : ks.length = u) (i : ℕ) :
    (pos u ks i = none ∧ (ks.map Prod.snd)[i]?.join = none) ∨
    ∃ j k, pos u ks i = some j ∧ (ks.map Prod.snd)[i]?.join = some k ∧ sks u d ks j = k.1.1 ∧
      secs u ks j = k.1.2 := by
  cases e : key? ks i with
  | none =>
    refine .inl ⟨by simp [pos, e], ?_⟩
    rw [← e, key?, List.getElem?_map]; cases ks[i]? <;> rfl
  | some k =>
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 e
    have hi : i < u := hl ▸ (List.getElem?_eq_some_iff.1 hx).1
    exact .inr ⟨⟨i, hi⟩, k, by simp [pos, e, hi], by simp [hx, h], by simp [sks, e], by simp [secs, e]⟩

omit T in
theorem ev_prf (kid k t x) : ((C.seeding N).lift ((C.suite N).prf kid k t x)).eval
    (fun q => pullT H (.inr q)) = (onHQ ((C.suite N).prf kid k t x)).eval fun q => H (.inr q) := by
  simp only [prf, Seeding.lift, onHQ, Suite.hash, subst_bind, subst_ask, base, eval_bind, eval_ask,
    PMF.pure_bind, pullT]
  split
  · simp only [subst_bind, subst_ask, base, eval_bind, eval_ask, PMF.pure_bind, pullT]
    split <;> simp [base, pullT]
  · rfl

omit T in
theorem ev_respond (kid t ct z) : ((C.seeding N).lift ((C.suite N).respond kid t ct z)).eval
    (fun q => pullT H (.inr q)) =
    (onHQ ((C.suite N).respond kid t ct z)).eval fun q => H (.inr q) := by
  unfold respond
  dsimp only
  split <;> simp [Seeding.lift, onHQ, Suite.hash, base, pullT]

omit T in
theorem ev_verify (st K π) : ((C.seeding N).lift (liftCl ((C.suite N).cl.verify st K π))).eval
    (fun q => pullT H (.inr q)) = ((C.suite N).cl.verify st K π).eval fun q => H (.inl q) := by
  rw [Seeding.lift, liftCl, subst_subst]
  exact eval_subst_of _ _ _ (fun _ => rfl) _

theorem run_transC (hl : ks.length = u) (hd : Distinct u ks) (q : Srv) (hq : q.wFat = 0) :
    (thin T q (after T ks)).eval (pullT H) =
      ((transC T (pos u ks) (fun j => (sks u d ks j).pub) (secs u ks) accB q).run
        (gV H d ks) ()).map fun o => (o.1, after T ks) := by
  have hw : wThin q = 0 := by cases q <;> first | exact hq | cases hq
  simp only [thin, hw, if_true]
  cases q with
  | corrupt i =>
    rcases key?_cases d ks hl i with ⟨a, b⟩ | ⟨j, k, a, b, e, e'⟩ <;>
      simp only [servers, onKey_eq, after, transC, a] <;> erw [b]
    · simp [PMF.pure_map]; rfl
    · simp [callP, gV, ProofSys.serveV, decSrv, liftR, PMF.pure_map, e']; rfl
  | upkeep i =>
    rcases key?_cases d ks hl i with ⟨a, b⟩ | ⟨j, k, a, b, e, e'⟩ <;>
      simp only [servers, onKey_eq, after, transC, a] <;> erw [b]
    · simp [PMF.pure_map]; rfl
    · simp [typ, typed, attempts, liftR, PMF.pure_map, e, ServerKey.pub]
  | value i t x =>
    rcases key?_cases d ks hl i with ⟨a, b⟩ | ⟨j, k, a, b, e, e'⟩ <;>
      simp only [servers, onKey_eq, after, transC, a] <;> erw [b]
    · simp [PMF.pure_map]; rfl
    simp only [Option.elim, typ, typed, attempts, wPrf, eval_map, Suite.eval_liftR]
    cases partialInv T.W.tag t <;> cases partialInv T.W.input x 
    iterate 3
      refine Eq.trans (?_ : _ = PMF.pure (([0], none), after T ks))
        (PMF.pure_map (fun o : (List ℕ × Option Bytes) × Unit => (o.1, after T ks))
          (([0], none), ())).symm
      erw [eval_map, PMF.map_comp, PMF.map_comp, PMF.map_comp]
      exact PMF.pure_map ..
    erw [eval_map]
    erw [ev_prf]
    simp only [callP, run_map, run_ask, gV, ProofSys.serveV, Suite.eval_liftR, decSrv,
      eval_map, PMF.map_comp, Suite.direct, e]
    erw [PMF.map_comp]
    rfl
  | eval i t r =>
    rcases key?_cases d ks hl i with ⟨a, b⟩ | ⟨j, k, a, b, e, e'⟩ <;>
      simp only [servers, onKey_eq, after, transC, a] <;> erw [b]
    · simp [PMF.pure_map]; rfl
    simp only [Option.elim, typ, typed, attempts, wEvaluate, eval_map, Suite.eval_liftR]
    cases partialInv T.W.tag t <;> cases partialInv T.W.req (cut r) <;>
      try (simp [PMF.pure_map]; done)
    all_goals try (simp [PMF.pure_map]; rfl)
    rename_i t r
    have hc := fun h => ctxOf_eq _ (sks_inj hd d) j t h r.ct
    have hk : (sks u d ks j).pub.kid = k.1.1.kid := by rw [e]; rfl
    simp only [e] at hc
    have hp : ∀ q, pullT H (.inr (.inl (.inl q))) = H (.inr (.inl q)) := fun _ => rfl
    simp only [Suite.evaluate, Seeding.lift, Suite.hash, subst_bind, subst_ask, base, eval_map, eval_bind,
      eval_ask, PMF.pure_bind, hp, callT, run_bind, run_ask, gV, ProofSys.serveV, PMF.pure_map, hk]
    erw [hk]
    cases (C.suite N).H.toH (H (.inr (.inl (.ht k.1.1.kid t)))) with
    | none => simp [PMF.pure_map]
    | some h =>
      have v := ev_verify H ⟨k.1.1.kid, t, h, r.ct⟩ k.1.1.full r.π
      have w := ev_respond H k.1.1.kid t r.ct (Params.decrypt k.1.1.coins.S r.ct)
      simp only [Seeding.lift] at v w
      simp only [subst_bind, eval_bind, v, callV, run_bind, run_ask, gV, ProofSys.serveV, eval_map,
        Suite.eval_liftL, hc, PMF.bind_map, PMF.map_bind, Function.comp_def]
      congr 1; funext b
      cases b
      · simp [accB, PMF.pure_map]
      · simp only [accB, if_true, subst_map, eval_map, w, callP, run_map, run_ask, gV,
          ProofSys.serveV, Suite.eval_liftR, decSrv, PMF.map_comp, e]
        rfl
  | _ => cases hq

theorem eval_play (hl : ks.length = u) (hd : Distinct u ks) {M : Reg (QV C N)}
    {A : Comp ((Op (RV C N) M ⊕ QV C N) ⊕ Srv) (SumR (SumR OpR (RV C N)) (Srv.Ans ℕ)) α}
    (hA : A.Cost (Sum.elim (fun _ => 0) Srv.wFat) 0) :
    (A.run (Local.both H fun q s => ((thin T q s).subst askV).eval H) (M.init, after T ks)).map
      Prod.fst =
    (((den (fun q => ask (R := VR C N u Bool) (.inl q)) (A.subst
      (trans T (pos u ks) (fun j => (sks u d ks j).pub) (secs u ks) accB))).sim
      ((C.suite N).cl.serveV (ctxOf fun j => (sks u d ks j).pub) (decSrv (sks u d ks))) ()).eval
      H).map Prod.fst := by
  rw [eval_sim]
  change _ = (Comp.run (gV H d ks) _ _).map _
  rw [run_den_at (H := H) (fun q s => by simp [gV, ProofSys.serveV, PMF.pure_map]), run_subst,
    hA.run_map_zero (fun s : Ket M.W × Unit => (s.1, after T ks)) ?_ (M.init, ()), PMF.map_comp,
    PMF.map_comp]
  · rfl
  rintro (((I | q) | q) | q) ⟨ψ, ⟨⟩⟩ h
  · simp [Local.both, opAt, trans, fixAt, PMF.map_comp, Function.comp_def]
  · simp [Local.both, opAt, trans, fixAt, PMF.pure_map]
  · simp [Local.both, trans, fixAt, gV, ProofSys.serveV, PMF.pure_map]
  · simp only [Local.both, trans, run_fixAt_liftR, eval_subst_of (pullT H) _ askV (eval_askV H),
      run_transC T H d ks hl hd q h, PMF.map_comp]
    rfl

theorem eval_keysQ : (liftR (keysQ T u) : Comp (QV C N) (RV C N) _).eval H =
    ((typ T).keys u).eval (pullT H) := by
  let F : ∀ q, TR C N q := fun
    | .inr (.inl (.inr (.inl q))) => Classical.arbitrary ((C.suite N).cl.R q)
    | q => pullT H q
  erw [Suite.eval_liftR, keysQ, eval_subst_of F _ _ (by rintro (q | (q | q | q) | q) <;> rfl)]
  refine (cost_keys T u).eval_congr ?_
  rintro (q | (q | q | q) | q) hq
  all_goals first | rfl | cases hq

end Final.QPrf
end Sylvanite
