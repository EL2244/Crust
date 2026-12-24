import Sylvanite.Spec.Oracle
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.CryptoFoundations.SecExp
/-! Spec/Oracle.lean against VCVio: programs, their semantics, the lazy random oracle, query bounds and advantages. -/
open OracleComp OracleSpec Sylvanite ENNReal

namespace References.Oracle
variable {Q : Type} {R : Q → Type} {α : Type}

abbrev hs (R : Q → Type) : OracleSpec Q := R

/-- A VCVio program with uniform coins and the oracle `R`, as a Sylvanite program. -/
noncomputable def toComp (oa : OracleComp (unifSpec + hs R) α) : Comp Q R α :=
  OracleComp.construct (C := fun _ => Comp Q R α) (fun a => .pure a)
    (fun t _ k => match t, k with
      | .inl n, k => .sample (PMF.uniformOfFintype (Fin (n + 1))) k
      | .inr q, k => .query q k) oa

theorem toComp_pure (a : α) : toComp (R := R) (pure a) = .pure a := rfl
theorem toComp_inl (n) (k : Fin (n+1) → OracleComp (unifSpec + hs R) α) :
    toComp (liftM ((unifSpec + hs R).query (.inl n)) >>= k) = .sample (PMF.uniformOfFintype (Fin (n + 1))) fun i => toComp (k i) := rfl
theorem toComp_inr (q) (k : R q → OracleComp (unifSpec + hs R) α) :
    toComp (liftM ((unifSpec + hs R).query (.inr q)) >>= k) = .query q fun i => toComp (k i) := rfl

/-- For a program with uniform coins, `Cost` is VCVio's query bound, where coins are free and the query `q` costs `w q`. -/
theorem cost_iff (w : Q → ℕ) (oa : OracleComp (unifSpec + hs R) α) (n : ℕ) :
    oa.IsQueryBound n (fun t b => Sum.elim (fun _ => 0) w t ≤ b) (fun t b => b - Sum.elim (fun _ => 0) w t) ↔
      (toComp oa).Cost w n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact ⟨fun _ => .pure _ _, fun _ => trivial⟩
  | query_bind t k ih =>
    rw [isQueryBound_query_bind_iff]
    rcases t with m | q
    · erw [toComp_inl]
      constructor
      · rintro ⟨-, h⟩; exact .sample _ _ _ fun b => (ih b _).1 (by simpa using h b)
      · intro h; cases h with
        | sample _ _ _ h => exact ⟨by simp, fun u => by simpa using (ih u _).2 (h u)⟩
    · erw [toComp_inr]
      constructor
      · rintro ⟨h0, h⟩
        have e : n = w q + (n - w q) := by simp at h0; omega
        rw [e]; exact .query _ _ _ fun r => (ih r _).1 (by simpa using h r)
      · intro h
        generalize hc : Comp.query q (fun i => toComp (k i)) = c at h
        cases h with
        | pure => cases hc
        | sample => cases hc
        | query q' k' n' h =>
          cases hc
          exact ⟨by simp, fun u => by simpa using (ih u _).2 (h u)⟩

/-- The law of a VCVio program without oracle. -/
noncomputable abbrev lawOf (c : ProbComp α) : PMF α := liftM c

theorem pr_law (c : ProbComp α) (x : α) : Pr[= x | c] = lawOf c x := SPMF.liftM_apply _ _

theorem law_map {β} (f : α → β) (c : ProbComp α) : lawOf (f <$> c) = (lawOf c).map f := by
  simp [lawOf, PMF.monad_map_eq_map]

/-- `Pr` is VCVio's probability of an event. -/
theorem pr_eq (c : ProbComp α) (E : α → Prop) : Sylvanite.Pr (lawOf c) E = Pr[E | c] := by
  classical
  rw [probEvent_eq_tsum_ite, Sylvanite.Pr, PMF.toOuterMeasure_apply]
  exact tsum_congr fun x => by simp [Set.indicator, pr_law]

section
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ t : (hs R).Domain, SampleableType ((hs R).Range t)]

/-- One query: `ro` gives the answer and the table of VCVio's lazy random oracle, which does not keep the order of entries. -/
theorem ro_query (q : Q) (L : Log Q R) :
    lawOf (((hs R).randomOracle q).run L.get) = (ro (unif R) q L).map fun o => (o.1, o.2.get) := by
  rw [ro]
  cases h : L.get q with
  | some r => erw [QueryImpl.withCaching_run_some _ h]; simp [lawOf, PMF.pure_map]
  | none =>
    erw [QueryImpl.withCaching_run_none _ h, law_map, PMF.map_comp]
    congr 1
    · funext u
      refine Prod.ext rfl (funext fun x => ?_)
      by_cases e : x = q
      · subst e; simp [Log.get]
      · exact (QueryCache.cacheQuery_of_ne _ _ e).trans (List.dlookup_cons_ne L ⟨q, u⟩ e).symm
    · ext u; rw [← pr_law]; simp

/-- A whole program with uniform coins: the same law of result and table. -/
theorem ro_agrees (oa : OracleComp (unifSpec + hs R) α) (L : Log Q R) :
    lawOf ((simulateQ (unifFwdImpl (hs R) + (hs R).randomOracle) oa).run L.get) =
      ((toComp oa).run (ro (unif R)) L).map fun o => (o.1, o.2.get) := by
  induction oa using OracleComp.inductionOn generalizing L with
  | pure a => simp [toComp_pure, Comp.run, PMF.pure_map, lawOf]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, lawOf, liftM_bind]
    rcases t with m | q
    · have e : lawOf (((unifFwdImpl (hs R) + (hs R).randomOracle) (.inl m)).run L.get) = (PMF.uniformOfFintype (Fin (m + 1))).map (·, L.get) := by
        refine (law_map (fun u => (u, L.get)) (liftM (unifSpec.query m) : ProbComp (Fin (m + 1)))).trans ?_
        congr 1; ext u; rw [← pr_law]; simp
      erw [toComp_inl, Comp.run, PMF.map_bind]
      exact (congrArg (PMF.bind · _) e).trans <| (PMF.bind_map ..).trans (congrArg (PMF.bind _) (funext fun u => ih u L))
    · erw [toComp_inr, Comp.run, PMF.map_bind]
      exact (congrArg (PMF.bind · _) (ro_query q L)).trans <| (PMF.bind_map ..).trans (congrArg (PMF.bind _) (funext fun o => ih o.1 o.2))

end

/-! `Comp` is VCVio's free monad over `R` and one more oracle, which draws from a named law. `run`, `eval`, `sim` and `subst` are `simulateQ`. -/
abbrev laws : OracleSpec.{1, 0} (Σ β : Type, PMF β) := fun t => t.1

def ofComp : Comp Q R α → OracleComp (laws + hs R) α
  | .pure a => pure a
  | .query q k => OracleComp.queryBind (spec := laws + hs R) (.inr q) fun r => ofComp (k r)
  | .sample p k => OracleComp.queryBind (spec := laws + hs R) (.inl ⟨_, p⟩) fun r => ofComp (k r)

noncomputable def back (oa : OracleComp (laws + hs R) α) : Comp Q R α :=
  OracleComp.construct (C := fun _ => Comp Q R α) (fun a => .pure a)
    (fun t _ k => match t, k with
      | .inl p, k => .sample p.2 k
      | .inr q, k => .query q k) oa

noncomputable def iso : Comp Q R α ≃ OracleComp (laws + hs R) α where
  toFun := ofComp
  invFun := back
  left_inv c := by
    induction c with
    | pure a => rfl
    | query q k ih => exact congrArg (Comp.query q) (funext ih)
    | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
  right_inv oa := by
    induction oa using OracleComp.recOn with
    | pure a => rfl
    | queryBind t k ih => rcases t with ⟨β, p⟩ | q <;> exact congrArg (OracleComp.queryBind _) (funext ih)

/-- The translation loses nothing. -/
theorem ofComp_bijective : Function.Bijective (ofComp : Comp Q R α → _) := iso.bijective

/-- It keeps `bind`. -/
theorem bind_eq {β} (c : Comp Q R α) (f : α → Comp Q R β) : ofComp (c >>= f) = ofComp c >>= fun a => ofComp (f a) := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (OracleComp.queryBind (spec := laws + hs R) (.inr q)) (funext ih)
  | sample p k ih => exact congrArg (OracleComp.queryBind (spec := laws + hs R) (.inl ⟨_, p⟩)) (funext ih)

/-- The handler: laws are drawn by `draw`, queries answered by `h`. -/
def handler {m : Type → Type _} (draw : ∀ {β : Type}, PMF β → m β) (h : ∀ q, m (R q)) : QueryImpl (laws + hs R) m
  | .inl p => draw p.2
  | .inr q => h q

/-- Against a stateful oracle. -/
theorem run_eq {σ} (h : ∀ q, σ → PMF (R q × σ)) (c : Comp Q R α) (s : σ) :
    c.run h s = (simulateQ (r := StateT σ PMF) (handler (fun p s => p.map (·, s)) h) (ofComp c)).run s := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih => exact congrArg (PMF.bind (h q s)) (funext fun o => ih _ _)
  | sample p k ih =>
    refine Eq.trans ?_ (PMF.bind_map p (·, s) _).symm
    exact congrArg (PMF.bind p) (funext fun o => ih _ _)

/-- Against a function. -/
theorem eval_eq (H : ∀ q, R q) (c : Comp Q R α) :
    c.eval H = simulateQ (r := PMF) (handler (fun p => p) fun q => PMF.pure (H q)) (ofComp c) := by
  induction c with
  | pure a => rfl
  | query q k ih => exact (ih _).trans (PMF.pure_bind (H q) fun r => simulateQ (r := PMF) (handler (fun p => p) fun q => PMF.pure (H q)) (ofComp (k r))).symm
  | sample p k ih => exact congrArg (PMF.bind p) (funext ih)

/-- Through a stateful program. -/
theorem sim_eq {σ Q' R'} (h : ∀ q, σ → Comp Q' R' (R q × σ)) (c : Comp Q R α) (s : σ) :
    c.sim h s = (simulateQ (r := StateT σ (Comp Q' R')) (handler (fun p s => .sample p fun b => .pure (b, s)) h) (ofComp c)).run s := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.bind (h q s)) (funext fun o => ih _ _)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun o => ih _ _)

/-- Through a stateless program. -/
theorem subst_eq {Q' R'} (h : ∀ q, Comp Q' R' (R q)) (c : Comp Q R α) :
    c.subst h = simulateQ (r := Comp Q' R') (handler Comp.coin h) (ofComp c) := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.bind (h q)) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

/-- `adv` is VCVio's advantage. -/
theorem adv_eq (p q : ProbComp Bool) (p' q' : PMF Bool) (hp : Pr[= true | p] = p' true) (hq : Pr[= true | q] = q' true) :
    (Sylvanite.adv p' q').toReal = p.boolDistAdvantage q := by
  rw [ProbComp.boolDistAdvantage, evalDist_apply_singleton, evalDist_apply_singleton, hp, hq, Sylvanite.adv]
  have a := p'.apply_ne_top true; have b := q'.apply_ne_top true
  rcases le_total (p' true) (q' true) with h | h
  · rw [tsub_eq_zero_of_le h, sup_eq_right.2 zero_le, toReal_sub_of_le h b, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (toReal_mono b h))]
  · rw [tsub_eq_zero_of_le h, sup_eq_left.2 zero_le, toReal_sub_of_le h a, abs_of_nonneg (sub_nonneg.2 (toReal_mono a h))]

/-- A uniform element of a finite type. -/
noncomputable def anyOf (α : Type) [Fintype α] [Nonempty α] : ProbComp α :=
  haveI : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  @uniformSample α (SampleableType.ofEquiv (Fintype.equivFin α).symm)

theorem law_uniform (α : Type) [Fintype α] [Nonempty α] : lawOf (anyOf α) = PMF.uniformOfFintype α := by
  ext x; rw [← pr_law, anyOf, @probOutput_uniformSample α (_) _ x, PMF.uniformOfFintype_apply]

end References.Oracle
