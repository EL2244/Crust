import Sylvanite.Spec.Uc.QMix
import Sylvanite.Proof.Math.Uc.QMixLocalDefs
import Sylvanite.Proof.Math.Quantum.LocalInst
/-! An adversary may answer a set of inputs from a table of its own if nobody else reads them. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q G σ α : Type} {R : Q → Type} {RG : G → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] {M : Reg Q} (f : Q → Bool)

noncomputable def tab : ∀ x : (Op R M ⊕ Q) ⊕ G, Log Q R →
    Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) (SumR (SumR OpR R) RG x × Log Q R)
  | .inl (.inl (.query q)), T => .sample ((readAll ask (M.D.toList.filter f)).run (ro (unif R)) T)
      fun o => (·, o.2) <$> ask (Q := (Op R M ⊕ Q) ⊕ G) (R := SumR (SumR OpR R) RG)
        (.inl (.inl (.query (overQuery o.2 q))))
  | .inl (.inr q), T => if f q then coin (ro (unif R) q T) else
      (·, T) <$> ask (Q := (Op R M ⊕ Q) ⊕ G) (R := SumR (SumR OpR R) RG) (.inl (.inr q))
  | x, T => (·, T) <$> ask x

def embOn : Emb R R where
  dec q := if f q then some ⟨q, .refl _⟩ else none
  inj q q' a a' h h' e := by
    split_ifs at h h'
    cases h; cases h'; exact e

theorem join_on (T H : ∀ q, R q) (q) : (embOn f).join T H q = if f q then T q else H q := by
  by_cases h : f q <;> simp [Emb.join, embOn, h]

theorem run_ro_get {c : Comp Q R α} {T : Log Q R} {o} (ho : o ∈ (c.run (ro (unif R)) T).support)
    {q r} (h : T.get q = some r) : o.2.get q = some r := by
  refine run_inv (ro (unif R)) (fun L => L.get q = some r) (fun x L hL o ho => ?_) c T h o ho
  cases e : L.get x with
  | some r' => rw [ro_of_some _ e] at ho; cases (PMF.mem_support_pure_iff _ _).1 ho; exact hL
  | none =>
    rw [ro_of_none _ e] at ho
    obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    rwa [Log.get_cons_ne (by rintro rfl; simp [e] at hL)]

theorem ro_facts {q : Q} {T : Log Q R} {o} (ho : o ∈ (ro (unif R) q T).support) :
    o.2.get q = some o.1 ∧ ∀ x, x ≠ q → o.2.get x = T.get x := by
  cases e : T.get q with
  | some r' => rw [ro_of_some _ e] at ho; cases (PMF.mem_support_pure_iff _ _).1 ho; exact ⟨e, fun _ _ => rfl⟩
  | none =>
    rw [ro_of_none _ e] at ho
    obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact ⟨Log.get_cons_self .., fun x hx => Log.get_cons_ne hx _ _⟩

theorem readAll_facts (l : List Q) {T : Log Q R} {o}
    (ho : o ∈ ((readAll ask l).run (ro (unif R)) T).support) :
    (∀ x ∈ l, o.2.get x = some (o.1 x)) ∧ ∀ x ∉ l, o.2.get x = T.get x := by
  induction l generalizing T o with
  | nil => cases (PMF.mem_support_pure_iff _ _).1 ho; simp
  | cons q qs ih =>
    simp only [readAll, run_bind, run_ask, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, b, hb, h⟩ := ho
    cases (PMF.mem_support_pure_iff _ _).1 h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_cases e : x = q
      · subst e; simpa using run_ro_get hb (ro_facts ha).1
      · simpa [Function.update_of_ne e] using (ih hb).1 x (by simpa [e] using hx)
    · simp only [List.mem_cons, not_or] at hx
      exact ((ih hb).2 x hx.2).trans ((ro_facts ha).2 x hx.1)

/-- The run on `H`, as a program that asks the table. -/
noncomputable def side (H : ∀ q, R q) (h : ∀ g, σ → Comp Q R (RG g × σ)) :
    ∀ x : (Op R M ⊕ Q) ⊕ G, Ket M.W × σ → Comp Q R (SumR (SumR OpR R) RG x × (Ket M.W × σ))
  | .inl (.inl (.act I)), s => (fun o => (o.1, o.2, s.2)) <$> coin (I.born s.1)
  | .inl (.inl (.query q)), s => (fun T => ((), s.1.perm (q.σ ((embOn f).join T H)), s.2)) <$>
      readAll ask (M.D.toList.filter f)
  | .inl (.inr q), s => if f q then (·, s) <$> ask q else .pure (H q, s)
  | .inr g, s => (fun o => (o.1, s.1, o.2)) <$> coin ((h g s.2).eval H)

theorem eval_side (H T) (h : ∀ g, σ → Comp Q R (RG g × σ)) (x : (Op R M ⊕ Q) ⊕ G) (s) :
    (side f H h x s).eval T = Local.both ((embOn f).join T H) (fun g s => (h g s).eval H) x s := by
  rcases x with ((I | q) | q) | g
  · simp [side, Local.both, opAt]
  · obtain ⟨H', e, hH⟩ := run_readAll (R := R) (hash := ask) (h := fun q u => PMF.pure (T q, u))
      (s := ()) (H := T) (by simp) (M.D.toList.filter f)
    have e' := congrArg (PMF.map Prod.fst) ((eval_eq_run (H := T) _ ()).symm.trans e)
    rw [PMF.map_comp, PMF.pure_map] at e'
    have e'' := (PMF.map_id _).symm.trans e'
    have : q.σ ((embOn f).join H' H) = q.σ ((embOn f).join T H) := q.σ_congr fun x hx => by
      rw [join_on, join_on]; split_ifs with hf
      · exact hH x (by simp [hx, hf])
      · rfl
    simp [side, Local.both, opAt, e'', PMF.pure_map, this]
  · by_cases hf : f q <;> simp [side, Local.both, join_on, hf, PMF.pure_map]
  · simp [side, Local.both]

theorem evalAt_tab (H) (h : ∀ g, σ → Comp Q R (RG g × σ))
    (A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α) (s : σ) :
    evalAt ((Prod.fst <$> A.sim (tab f) []).sim (serveStep h) s) H = Sylvanite.out (unif R)
      ((fun o => (o.1, o.2.2)) <$> A.sim (side f H h) (M.init, s)) [] := by
  rw [evalAt_serve, run_map, run_sim, Sylvanite.out, run_map, run_sim]
  simp only [PMF.map_comp]
  have key := run_lift_zero (h := compose (tab f) (Local.both H fun g s => (h g s).eval H))
    (h' := compose (side f H h) (ro (unif R)))
    (fun (a : Log Q R × Ket M.W × σ) (b : (Ket M.W × σ) × Log Q R) =>
      b = (a.2, a.1) ∧ ∀ x, ¬ f x → a.1.get x = none) ?_ A (s := ([], M.init, s))
      (t := ((M.init, s), [])) ⟨rfl, fun _ _ => rfl⟩
  · refine close_zero (key.close ?_)
    rintro ⟨a, T, ψ, s⟩ ⟨_, _⟩ ⟨rfl, rfl, -⟩; rfl
  · rintro (((I | q) | q) | g) ⟨T, ψ, s⟩ _ ⟨rfl, hT⟩
    · simp only [compose, tab, side, Local.both, opAt, run_map, run_ask, run_coin, PMF.map_comp]
      exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, hT⟩
    · simp only [compose, tab, side, Local.both, opAt, run_map, run_ask, run_sample, PMF.map_comp,
        PMF.map_bind, PMF.pure_map]
      erw [PMF.bind_pure_comp]
      refine .of_map _ _ _ fun o ho => ⟨trivial, ?_, fun x hx => ?_⟩
      · have : (overQuery o.2 q).σ H = q.σ ((embOn f).join o.1 H) := q.σ_congr fun x hx => by
          rw [join_on]; split_ifs with hf
          · rw [(readAll_facts _ ho).1 x (by simp [hx, hf])]; rfl
          · rw [(readAll_facts _ ho).2 x (by simp [hf]), hT x hf]; rfl
        simp [this]
      · exact ((readAll_facts _ ho).2 x (by simp [hx])).trans (hT x hx)
    · by_cases hf : f q
      · simp only [compose, tab, side, hf, if_true, run_map, run_ask, run_coin, PMF.map_comp]
        exact .of_map _ _ _ fun o ho => ⟨rfl, rfl, fun x hx =>
          ((ro_facts ho).2 x (by rintro rfl; exact hx hf)).trans (hT x hx)⟩
      · simp only [compose, tab, side, hf, Local.both, run_map, run_ask, run_pure, PMF.pure_map,
          Bool.false_eq_true, if_false]
        exact .pure ⟨rfl, rfl, hT⟩
    · simp only [compose, tab, side, Local.both, run_map, run_ask, run_coin, PMF.map_comp]
      exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, hT⟩

/-- **The table.** -/
theorem out_tab (h : ∀ g, σ → Comp Q R (RG g × σ)) (hh : ∀ g s, Deaf (f ·) (h g s))
    (A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α) (s : σ) {L : Log Q R}
    (hL : ∀ q, f q → L.get q = none) :
    Sylvanite.out (unif R) (den ask ((Prod.fst <$> A.sim (tab f) []).sim (serveStep h) s)) L =
      Sylvanite.out (unif R) (den ask (A.sim (serveStep h) s)) L := by
  rw [← (embOn f).drop_law' (L₁ := []) (L' := L) (den ask (A.sim (serveStep h) s)) (fun q => by
    by_cases e : f q <;> simp [embOn, e, hL])]
  have := out_congr_eval (L := L) (L' := L)
    (c := den ask ((Prod.fst <$> A.sim (tab f) []).sim (serveStep h) s))
    (c' := Prod.fst <$> ((den ask (A.sim (serveStep h) s)).subst (embOn f).drop.link).sim
      (keepL (ro (unif R))) []) fun H => by
    rw [eval_den, evalAt_tab, eval_map, eval_keepL]
    refine out_congr_eval fun T => ?_
    rw [eval_fixL', eval_subst_of _ _ _ ((embOn f).drop.link_eval _ _), eval_den, evalAt_serve,
      eval_map, eval_sim]
    have e : (fun g s => (h g s).eval ((embOn f).drop.Φ (L.overlay H) (Log.overlay [] T))) =
        fun g s => (h g s).eval (L.overlay H) := by
      funext g s
      exact hh g s _ _ fun q hq => by simp [Emb.drop, join_on, hq]
    rw [e]
    simp only [eval_side]
    rfl
  rw [this, Sylvanite.out, run_map, run_keepL, PMF.map_comp, PMF.map_comp]
  rfl

end Sylvanite.Final.Uc
