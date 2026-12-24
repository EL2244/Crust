import Sylvanite.Spec.Uc.QFree
import Sylvanite.Proof.Math.Quantum.LocalInst
import Sylvanite.Proof.Math.Quantum.PrfGateAt
import Sylvanite.Proof.Math.Uc.QDefs
/-! An adversary may answer the free inputs itself when the honest parties do not read them. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q X G τ σ α β : Type} {R : Q → Type} {RX : X → Type} {RG : G → Type} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq X] [∀ x, Fintype (RX x)]
  [∀ x, Nonempty (RX x)] {M : Reg Q} (free : Q → Prop)

theorem out_mix (E : Emb R RX) {c c' : Comp X RX α} (side : (∀ x, RX x) → Comp Q R α)
    (h' : ∀ ω, c'.eval ω = out (unif R) (side ω) []) (h : ∀ ω H, (side ω).eval H = c.eval (E.join H ω)) :
    out (unif RX) c [] = out (unif RX) c' [] := by
  have := out_congr_eval (L := []) (L' := []) (c := c')
    (c' := Prod.fst <$> (c.subst E.drop.link).sim (keepL (ro (unif R))) []) fun ω => by
    rw [h', eval_map, eval_keepL]
    refine out_congr_eval fun H => ?_
    rw [h, eval_fixL', eval_subst_of _ _ _ (E.drop.link_eval _ _)]; rfl
  rw [this, ← E.drop_law, Sylvanite.out, run_map, run_keepL, PMF.map_comp, PMF.map_comp]
  rfl

abbrev Sem (R : Q → Type) (M : Reg Q) (RG : G → Type) (τ : Type) :=
  ∀ x : (Op R M ⊕ Q) ⊕ G, τ → PMF (SumR (SumR OpR R) RG x × τ)

/-- The free part of a query as an instrument, then the rest. -/
noncomputable def freeTwo (B : Sem R M RG τ) (q : Query R M) (H : ∀ q, R q) (t : τ) : PMF (Unit × τ) :=
  (B (.inl (.inl (.act (.perm ((q.within (Free free)).σ H))))) t).bind fun o =>
    B (.inl (.inl (.query (q.within (¬ Free free ·))))) o.2

open Classical in
noncomputable def freeSide (B : Sem R M RG τ) : ∀ x : (Op R M ⊕ Q) ⊕ G, τ →
    Comp Q R (SumR (SumR OpR R) RG x × τ)
  | .inl (.inl (.query q)), t => readAll ask M.D.toList >>= fun H => coin (freeTwo free B q H t)
  | .inl (.inr q), t => if free q then (·, t) <$> ask q else coin (B (.inl (.inr q)) t)
  | x, t => coin (B x t)

open Classical in
/-- `B` with the free inputs answered by `H`. -/
noncomputable def freeJoined (B : Sem R M RG τ) (H : ∀ q, R q) : Sem R M RG τ
  | .inl (.inl (.query q)), t => freeTwo free B q H t
  | .inl (.inr q), t => if free q then PMF.pure (H q, t) else B (.inl (.inr q)) t
  | x, t => B x t

theorem eval_freeSide (B : Sem R M RG τ) (H x t) : (freeSide free B x t).eval H = freeJoined free B H x t := by
  rcases x with ((I | q) | q) | g
  · exact eval_coin ..
  · obtain ⟨H', e, hH⟩ := run_readAll (R := R) (hash := ask) (h := fun q u => PMF.pure (H q, u))
      (s := ()) (H := H) (by simp) M.D.toList
    have e' := congrArg (PMF.map Prod.fst) ((eval_eq_run (H := H) _ ()).symm.trans e)
    rw [PMF.map_comp, PMF.pure_map] at e'
    have e'' := (PMF.map_id _).symm.trans e'
    simp only [freeSide, freeJoined, eval_bind, e'', PMF.pure_bind, eval_coin, freeTwo]
    rw [(q.within _).σ_congr fun x hx => hH x (Finset.mem_toList.2 hx)]
  · simp only [freeSide, freeJoined]; split_ifs <;> simp [PMF.pure_map]
  · exact eval_coin ..

theorem run_own (B : Sem R M RG τ) (A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α) (t : τ) :
    (Prod.fst <$> A.sim (ownFree free) []).run B t = out (unif R) (A.sim (freeSide free B) t) [] := by
  rw [run_map, run_sim, Sylvanite.out, run_sim]
  simp only [PMF.map_comp]
  rw [← run_map_state' (fun s : Log Q R × τ => (s.2, s.1)) (h := compose (ownFree free) B) _ A ([], t),
    PMF.map_comp]
  · rfl
  rintro (((I | q) | q) | g) ⟨L, t⟩
  · simp [compose, ownFree, freeSide, PMF.map_comp, Function.comp_def]
  · simp [compose, ownFree, freeSide, freeTwo, PMF.map_comp, Function.comp_def, PMF.map_bind, PMF.bind_map]
  · by_cases h : free q <;> simp [compose, ownFree, freeSide, h, PMF.map_comp, Function.comp_def]
  · simp [compose, ownFree, freeSide, PMF.map_comp, Function.comp_def]

theorem local_law (E : Emb R RX) (A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α)
    {c c' : Comp X RX β} (SA SB : (∀ x, RX x) → Sem R M RG τ) (t : τ) (fin : α × τ → β)
    (hA : ∀ ω, c.eval ω = (A.run (SA ω) t).map fin)
    (hB : ∀ ω, c'.eval ω = ((Prod.fst <$> A.sim (ownFree free) []).run (SB ω) t).map fin)
    (step : ∀ ω H x t, freeJoined free (SB ω) H x t = SA (E.join H ω) x t) :
    out (unif RX) c [] = out (unif RX) c' [] :=
  out_mix E (fun ω => fin <$> A.sim (freeSide free (SB ω)) t)
    (fun ω => by rw [hB, run_own]; simp [Sylvanite.out, PMF.map_comp, Function.comp_def])
    fun ω H => by rw [hA, eval_map, eval_sim]; simp only [eval_freeSide, step]

open Classical in
/-- The free inputs. -/
noncomputable def freeEmb : Emb R R where
  dec q := if free q then some ⟨q, .refl _⟩ else none
  inj q q' a a' h h' e := by split_ifs at h h'; cases h; cases h'; exact e

open Classical in
theorem join_freeEmb (H ω : ∀ q, R q) (q) : (freeEmb free).join H ω q = if free q then H q else ω q := by
  unfold Emb.join freeEmb; dsimp only; split_ifs <;> rfl

/-- The two parts make up the query. -/
theorem σ_split (q : Query R M) {H ω J : ∀ q, R q} (h : ∀ x, free x → J x = H x)
    (h' : ∀ x, ¬ free x → J x = ω x) :
    ((q.within (Free free)).σ H).trans ((q.within (¬ Free free ·)).σ ω) = q.σ J := by
  ext w
  rw [Equiv.trans_apply, Query.within_σ, Query.within_σ]
  by_cases e : Free free (q.at' w)
  · rw [if_pos e, q.keeps, if_neg (not_not.2 e)]
    obtain ⟨x, e, fx⟩ := e
    exact q.reads _ _ w fun y hy => by cases e.symm.trans hy; exact (h _ fx).symm
  · rw [if_neg e, if_pos e]
    exact q.reads _ _ w fun y hy => (h' _ fun fy => e ⟨y, hy, fy⟩).symm

open Classical in
/-- No query of the program is free. -/
def Off (c : Comp Q R α) : Prop := c.Cost (fun q => if free q then 1 else 0) 0

variable {free}

theorem Off.eval {c : Comp Q R α} (h : Off free c) {H H' : ∀ q, R q} (e : ∀ q, ¬ free q → H q = H' q) :
    c.eval H = c.eval H' := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    obtain ⟨h0, hk⟩ := Cost.of_query h
    have : ¬ free q := fun f => by simp [f] at h0
    rw [eval_query, eval_query, e q this]
    exact ih _ ((hk _).mono (Nat.zero_sub _).le)
  | sample p k ih => exact congrArg _ (funext fun b => ih b (Cost.of_sample h b))

theorem serve_localFree {h : ∀ g, σ → Comp Q R (RG g × σ)} (hh : ∀ g s, Off free (h g s))
    (A : (qrom R M).Adv G RG α) (s : σ) :
    (qrom R M).run (serve h A s) = (qrom R M).run (serve h (localFree free A) s) := by
  refine (congrArg _ (Local.serve_eq h A s)).trans <| (qrom_run _).trans <| Eq.trans ?_ <|
    (qrom_run _).symm.trans (congrArg _ (Local.serve_eq h (localFree free A) s)).symm
  refine local_law free (freeEmb free) A (fun ω => Local.both ω fun g s => (h g s).eval ω) _ (M.init, s)
    (fun o => (o.1, o.2.2)) (fun ω => (eval_den ..).trans (evalAt_serve ..))
    (fun ω => (eval_den ..).trans (evalAt_serve ..)) ?_
  rintro ω H (((I | q) | q) | g) ⟨ψ, s⟩
  · rfl
  · simp only [freeJoined, freeTwo, Local.both, opAt, born_perm, PMF.pure_map]
    erw [PMF.pure_map, PMF.pure_bind, perm_perm, σ_split free q (J := (freeEmb free).join H ω)
      (fun x e => by simp [join_freeEmb, e]) fun x e => by simp [join_freeEmb, e]]
  · simp only [freeJoined, Local.both, join_freeEmb]; split_ifs <;> rfl
  · simp only [freeJoined, Local.both]
    rw [(hh g s).eval (H' := (freeEmb free).join H ω) fun x e => by simp [join_freeEmb, e]]

/-! ### The real world -/

variable {Leak : Type} {S : Scheme Q R Leak} {lim : ℕ∞}

theorem serve_unhash {N : Model Q R} {h : ∀ q : Call free, σ → Comp Q R (q.Ans R Leak × σ)}
    {h' : ∀ q : Call fun _ => False, σ → Comp Q R (q.Ans R Leak × σ)}
    (e : ∀ q s, serve h' (unhash (M := N) (.inr q)) s = hon (h q s)) (Z : Env N free Leak α) (s : σ) :
    serve h' (Z.subst unhash) s = serve h Z s := by
  rw [serve, sim_subst, serve]; congr 1; funext q s
  rcases q with q | q
  exacts [rfl, e q s]

theorem serve_envFree {h : ∀ q : Call free, σ → Comp Q R (q.Ans R Leak × σ)}
    {h' : ∀ q : Call fun _ => False, σ → Comp Q R (q.Ans R Leak × σ)} (hh : ∀ q s, Off free (h' q s))
    (e : ∀ q s, serve h' (unhash (M := qrom R M) (.inr q)) s = hon (h q s))
    (Z : Env (qrom R M) free Leak α) (s : σ) :
    (qrom R M).run (serve h Z s) = (qrom R M).run (serve h' (envFree Z) s) :=
  (congrArg _ (serve_unhash e Z s)).symm.trans (serve_localFree hh _ s)

variable (S free) in
/-- The parties ask no free input. -/
structure OffAll : Prop where
  derive : ∀ m l, Off free (S.derive m l)
  keyGen : ∀ s, Off free (S.keyGen s)
  upkeep : ∀ k, Off free (S.upkeep k)
  blindEval : ∀ k t r, Off free (S.blindEval k t r)
  evaluate : ∀ k t x, Off free (S.evaluate k t x)
  verify : ∀ k t x y, Off free (S.verify k t x y)
  validate : ∀ pk r, Off free (S.validate pk r)
  stored : ∀ sh r, Off free (S.stored sh r)
  blind : ∀ k t xs, Off free (S.blind k t xs)
  finalize : ∀ st r, Off free (S.finalize st r)

theorem Off.bind {c : Comp Q R α} {k : α → Comp Q R β} (h : Off free c) (h' : ∀ a, Off free (k a)) :
    Off free (c >>= k) := Cost.bind h h'
theorem Off.map {c : Comp Q R α} (h : Off free c) (k : α → β) : Off free (k <$> c) := Cost.map h k
theorem Off.pure (a : α) : Off (R := R) free (Pure.pure a) := Cost.pure ..
theorem Off.coin (p : PMF α) : Off (R := R) free (coin p) := Cost.coin ..

theorem Off.onKey {s : S.Servers} {i} {d : β} {c} (h : ∀ k pk, Off free (c k pk)) :
    Off free (S.onKey s i d c) := by
  unfold Scheme.onKey; split
  exacts [(h _ _).map _, .pure _]

theorem OffAll.key (h : OffAll free S) (src s) : Off free (S.servers (.key src) s) := by
  refine .bind ?_ fun o => ?_
  · rcases src with _ | ⟨j, l⟩ <;> simp only [Scheme.newSeed]
    · exact (Off.coin _).map _
    · split_ifs
      exacts [.pure _, (Off.coin _).bind fun _ => (h.derive ..).bind fun _ => .pure _]
  · split; split
    exacts [(h.keyGen _).bind fun _ => .pure _, .pure _]

theorem OffAll.clients (h : OffAll free S) (q s) : Off free (S.clients lim q s) := by
  rcases q with (_ | _) | _ | _ <;> simp only [Scheme.clients]
  · exact (h.validate ..).bind fun _ => .pure _
  · split_ifs
    exacts [(h.stored ..).bind fun _ => .pure _, .pure _]
  · split
    exacts [(h.blind ..).bind fun _ => .pure _, .pure _]
  · split
    · split_ifs
      exacts [.pure _, (h.finalize ..).bind fun _ => .pure _]
    · exact .pure _

theorem OffAll.srv (h : OffAll free S) (s) : (∀ i, Off free (S.servers (.corrupt i) s)) ∧
    (∀ i, Off free (S.servers (.upkeep i) s)) ∧ (∀ i t r, Off free (S.servers (.eval i t r) s)) ∧
    (∀ i t x, Off free (S.servers (.value i t x) s)) ∧ ∀ i t x y, Off free (S.servers (.check i t x y) s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> dsimp only [Scheme.servers] <;> refine Off.onKey fun _ _ => ?_
  exacts [.pure _, (h.upkeep _).map _, (h.blindEval ..).map _, (h.evaluate ..).map _, (h.verify ..).map _]

theorem OffAll.mixed {St b f} (h : OffAll free S) (h' : OffAll free (S.reclient St b f))
    (q : Call fun _ => False) (s) : Off free (mixed S (b := b) (f := f) lim q s) := by
  obtain ⟨a, b, c, d, e⟩ := h.srv s.1
  cases q with
  | hash _ e => exact e.elim
  | key src => exact (h.key ..).map _
  | corrupt i => exact (a _).map _
  | upkeep i => exact (b _).map _
  | eval i t r => exact (c ..).map _
  | value i t x => exact (d ..).map _
  | check i t x y => exact (e ..).map _
  | cli q => exact (h'.clients ..).map _

theorem OffAll.parties (h : OffAll free S) (q : Call fun _ => False) (s) : Off free (parties S lim q s) := by
  have := h.mixed (lim := lim) (b := S.blind) (f := S.finalize) h q s
  cases q <;> exact this

theorem real_envFree (h : OffAll free S) (Z : Env (qrom R M) free Leak α) :
    real S lim (envFree Z) = real S lim Z := by
  unfold real
  rw [run_map', run_map', serve_envFree (h' := parties S lim) h.parties]
  intro q s
  cases q <;> simp [unhash, parties]

theorem bound_envFree {Z : Env (qrom R M) free Leak α} {qH u qU qE qV qL qS qF}
    (h : Bound Z qH u qU qE qV qL qS qF) : Bound (envFree Z) qH u qU qE qV qL qS qF := by
  have own : ∀ {w : (Op R M ⊕ Q) ⊕ Call (fun _ : Q => False) → ℕ} (_ : ∀ I, w (.inl (.inl (.act I))) = 0)
      (_ : ∀ q q', w (.inl (.inl (.query q))) = w (.inl (.inl (.query q')))) x L,
      (ownFree (RG := Call.Ans R Leak) free x L).Cost w (w x) := by
    rintro w h₁ h₂ (((I | q) | q) | g) L
    · exact (Cost.ask _).map _
    · refine .sample _ _ _ fun o => ?_
      exact (Cost.query _ _ _ fun _ => (Cost.ask _).map _).mono (by rw [h₁, h₂ _ q, zero_add])
    · simp only [ownFree]; split_ifs
      exacts [Cost.coin .., (Cost.ask _).map _]
    · exact (Cost.ask _).map _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals refine (Cost.sim (own (fun _ => rfl) fun _ _ => rfl) (Cost.subst ?_ (by
    first | exact h.hash | exact h.key | exact h.upkeep | exact h.eval | exact h.value | exact h.load
          | exact h.start | exact h.finish)) _).map _
  all_goals
    rintro (q | q)
    · exact Cost.ask _
    · cases q <;> exact (Cost.ask _).mono (by simp)

end Sylvanite.Final.Uc
