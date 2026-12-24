import Sylvanite.Spec.Math.Quantum.Via
import Sylvanite.Proof.Math.Quantum.Raise
import Sylvanite.Proof.Math.Protocol.Bytes.Main
import Sylvanite.Proof.Math.Final.TransferVia
/-!
Games whose honest parties read typed values from strings, as games in which strings and typed
queries are independent oracles.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp Final Privacy
variable {Q Q₀ Q₁ Q₂ G : Type} {R : Q → Type} {R₀ : Q₀ → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
  {RG : G → Type} {α β σ : Type}

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

theorem Local.Law.inr [DecidableEq Q₁] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
    [DecidableEq (Q₀ ⊕ Q₁)] [∀ q, Fintype (SumR R₀ R₁ q)] [∀ q, Nonempty (SumR R₀ R₁ q)]
    {S : Local R R₁ R₂} (h : S.Law) : (S.inr R₀).Law := fun α c => by
  rw [← h α c]
  refine Eq.trans (congrArg (fun c => (run _ c _).map _) (subst_subst S.link _ c).symm) ?_
  rw [run_subst]
  refine run_fst_eq (fun s t => s.2 = t.2 ∧ ∀ q, s.1.get (.inr q) = t.1.get q) ?_ _ (by simp)
  rintro (x | y) ⟨L, L₂⟩ ⟨L', _⟩ ⟨rfl, e⟩
  · simp only [run_ask, prodH]
    refine Lift.map_iff ?_
    cases e' : L'.get x with
    | some r => rw [ro_of_some _ e', ro_of_some _ ((e x).trans e')]; exact .pure ⟨rfl, rfl, e⟩
    | none =>
      rw [ro_of_none _ e', ro_of_none _ ((e x).trans e'),
        show unif (SumR R₀ R₁) (.inr x) = unif R₁ x by unfold unif; congr 1; exact Subsingleton.elim _ _]
      refine .of_map _ _ _ fun r _ => ⟨rfl, rfl, fun q => ?_⟩
      by_cases eq : q = x
      · subst eq; exact (Log.get_cons_self _ _ _).trans (Log.get_cons_self q r L').symm
      · rw [Log.get_cons_ne (by simpa using eq), Log.get_cons_ne eq, e]
  · simp only [run_ask, prodH]
    exact .of_map _ _ _ fun r _ => ⟨rfl, rfl, e⟩

variable [DecidableEq (Q ⊕ Q₁)] [∀ q, Fintype (SumR R R₁ q)] [∀ q, Nonempty (SumR R R₁ q)]
  (S : Local R (SumR R R₁) R₂) (ι : ∀ q : Q ⊕ Q₁, Comp Q R (SumR R R₁ q)) {M : Reg Q}

theorem viaAdv_hashes {A : ((qrom R M).via ι).Adv G RG α} {n} (h : Model.Hashes A n) :
    Model.Hashes (viaAdv S ι A) n := by
  refine (Cost.sim ?_ h _).map _
  rintro ((o | q | q) | g) L
  · refine Cost.liftL ((S.step_cost (.inl o) L).mono_weight ?_ |>.mono ?_)
    · rintro ((_ | _) | _) <;> exact le_rfl
    · cases o <;> exact le_rfl
  · refine Cost.liftL ((S.step_cost (M := M) (.inr q) L).mono_weight ?_)
    rintro ((_ | _) | _) <;> exact le_rfl
  · exact (Cost.ask _).map _
  · exact (Cost.ask _).map _

theorem viaAdv_calls {A : ((qrom R M).via ι).Adv G RG α} {w n} (h : Model.Calls A w n) :
    Model.Calls (viaAdv S ι A) w n := by
  refine (Cost.sim ?_ h _).map _
  rintro ((o | q | q) | g) L
  exacts [Cost.liftL (Cost.zero _), Cost.liftL (Cost.zero _), (Cost.ask _).map _, (Cost.ask _).map _]

/-- Counts string queries. -/
def wStr : Q ⊕ Q₁ → ℕ := Sum.elim (fun _ => 1) fun _ => 0

/-- What the translation needs: `Φ` is uniform, strings are read as they are, and typed values are
those of the independent oracle. -/
structure Raises : Prop where
  law : S.Law
  str : ∀ q, ι (.inl q) = ask q
  typ : ∀ H H₂ q, (ι (.inr q)).eval (S.Φ H H₂) = PMF.pure (H (.inr q))

/-- The translation of a whole game. -/
noncomputable def viaProg : ∀ x : Op R M ⊕ (Q ⊕ Q₁), Log Q₂ R₂ →
    Prog (SumR R R₁) (S.reg M) (Q ⊕ Q₁) (SumR R R₁) (SumR OpR (SumR R R₁) x × Log Q₂ R₂)
  | .inl o, L => S.op o L
  | .inr (.inl q), L => S.step (M := M) (.inr q) L
  | .inr (.inr q), L => (·, L) <$> liftR (ask (R := SumR R R₁) (Sum.inr q))

theorem viaProg_hon {c : Comp (Q ⊕ Q₁) (SumR R R₁) α} (h : c.Cost wStr 0) (L) :
    Comp.sim (viaProg S) (Model.hon (M := (qrom R M).via ι) c) L =
      (·, L) <$> Model.hon (M := qrom _ (S.reg M)) c := by
  induction c with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (h.of_sample b))
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h.of_query
    rcases q with q | q
    · cases h1
    · exact congrArg (Comp.query _) (funext fun r => ih r (h2 r))

theorem viaProg_serve {h : ∀ g, σ → Comp (Q ⊕ Q₁) (SumR R R₁) (RG g × σ)}
    (hh : ∀ g s, (h g s).Cost wStr 0) (A : ((qrom R M).via ι).Adv G RG α) (s : σ) (L) :
    Comp.sim (viaProg S) (Model.serve h A s) L = (fun o => ((o.1.1, o.2), o.1.2)) <$>
      Model.serve (M := qrom _ (S.reg M)) h (Comp.sim (viaStep S) A L) s := by
  rw [Local.serve_eq]
  refine (sim_sim _ _ A s L).trans ?_
  erw [sim_sim (viaStep S) (serveStep h) A L s, Functor.map_map,
    sim_map_state (τ := Log Q₂ R₂ × σ) Prod.swap (h' := fun q t =>
      (fun o => (o.1.1, o.1.2, o.2)) <$> (viaStep S q t.1).sim (serveStep h) t.2) _ A (L, s),
    Functor.map_map]
  · rfl
  rintro ((o | q | q) | g) ⟨L, s⟩
  · erw [Local.sim_serve_liftL, sim_map, sim_ask]; simp [viaProg]; exact Functor.map_map _ _ _
  · erw [Local.sim_serve_liftL, sim_map, sim_ask]; simp [viaProg]
  · rfl
  · erw [viaProg_hon S ι (hh g s), sim_map, sim_ask, Functor.map_map, Functor.map_map,
      Functor.map_map]
    rfl

variable {S ι}

theorem via_prog (hS : Raises S ι) (c : ((qrom R M).via ι).Prog α) :
    ((qrom R M).via ι).run c = (qrom _ (S.reg M)).run (Prod.fst <$> Comp.sim (viaProg S) c []) := by
  let a : ∀ x : Op R M ⊕ (Q ⊕ Q₁), Comp ((Op R M ⊕ Q) ⊕ Q₁) (SumR (SumR OpR R) R₁)
      (SumR OpR (SumR R R₁) x) := fun
    | .inl o => ask (Q := (Op R M ⊕ Q) ⊕ Q₁) (R := SumR (SumR OpR R) R₁) (.inl (.inl o))
    | .inr (.inl q) => ask (Q := (Op R M ⊕ Q) ⊕ Q₁) (R := SumR (SumR OpR R) R₁) (.inl (.inr q))
    | .inr (.inr q) => ask (Q := (Op R M ⊕ Q) ⊕ Q₁) (R := SumR (SumR OpR R) R₁) (.inr q)
  have := congrArg (PMF.map Prod.fst) (S.qrom_serve hS.law (fun q (u : Unit) => (·, u) <$> ι (.inr q))
    (fun q u => (·, u) <$> ask (R := SumR R R₁) (.inr q)) (Comp.subst a c) ()
    fun H H₂ q u => by simp [hS.typ, PMF.pure_map])
  rw [← Model.run_map', ← Model.run_map', Local.serve_eq] at this
  erw [Local.serve_eq (M := S.reg M)] at this
  rw [← Model.run_down]
  convert this using 2
  · erw [sim_subst, Model.down, ← Seeding.sim_unit]
    congr 2; funext x u
    rcases x with o | q | q
    · rfl
    · simp only [hS.str]; rfl
    · erw [sim_ask]; exact (subst_map _ _ _).symm
  · erw [Local.adv, sim_map, sim_subst, sim_sim, Functor.map_map, Functor.map_map,
      sim_map_state (τ := Log Q₂ R₂) (·, ()) (h' := viaProg S) _ c [], Functor.map_map]
    · rfl
    rintro (o | q | q) L
    · erw [sim_ask, Local.sim_serve_liftL]; simp [viaProg, Local.step]
    · erw [sim_ask, Local.sim_serve_liftL]; simp [viaProg]
    · rfl

/-- **From strings to independent oracles**, for parties that ask no string. -/
theorem via_serve' (hS : Raises S ι) {κ : Type} {c : Comp (Q ⊕ Q₁) (SumR R R₁) κ} (hc : c.Cost wStr 0)
    {h : κ → ∀ g, σ → Comp (Q ⊕ Q₁) (SumR R R₁) (RG g × σ)}
    (hh : ∀ k g s, (h k g s).Cost wStr 0) {j : κ → α × σ → Comp (Q ⊕ Q₁) (SumR R R₁) β}
    (hj : ∀ k o, (j k o).Cost wStr 0) (A : κ → ((qrom R M).via ι).Adv G RG α) (s : σ) :
    ((qrom R M).via ι).run (Model.hon c >>= fun k => Model.serve (h k) (A k) s >>= fun o =>
        Model.hon (j k o)) =
      (qrom _ (S.reg M)).run (Model.hon c >>= fun k => Model.serve (h k) (viaAdv S ι (A k)) s >>=
        fun o => Model.hon (j k o)) := by
  rw [via_prog hS]
  congr 1
  erw [sim_bind, viaProg_hon S ι hc, bind_map_left, _root_.map_bind]
  congr 1; funext k
  erw [sim_bind, viaProg_serve S ι (hh k), bind_map_left, _root_.map_bind, viaAdv, Model.serve_map,
    bind_map_left]
  congr 1; funext o
  erw [viaProg_hon S ι (hj _ _), Functor.map_map]
  exact id_map _

theorem via_serve (hS : Raises S ι) {h : ∀ g, σ → Comp (Q ⊕ Q₁) (SumR R R₁) (RG g × σ)}
    (hh : ∀ g s, (h g s).Cost wStr 0) {j : α × σ → Comp (Q ⊕ Q₁) (SumR R R₁) β}
    (hj : ∀ o, (j o).Cost wStr 0) (A : ((qrom R M).via ι).Adv G RG α) (s : σ) :
    ((qrom R M).via ι).run (Model.serve h A s >>= fun o => Model.hon (j o)) =
      (qrom _ (S.reg M)).run (Model.serve h (viaAdv S ι A) s >>= fun o => Model.hon (j o)) :=
  via_serve' hS (c := .pure ()) (.pure _ _) (fun _ => hh) (fun _ => hj) (fun _ => A) s

/-- The bridge as such a translation. -/
theorem raises_bridge {Bq A : Type} [Fintype A] [Nonempty A] [DecidableEq Bq] [DecidableEq (Bq ⊕ Q₁)]
    [DecidableEq (Q₁ ⊕ Bq)] [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)]
    [∀ q, Fintype (SumR (Bridge.RB Bq A) R₁ q)] [∀ q, Nonempty (SumR (Bridge.RB Bq A) R₁ q)]
    (β : Bridge Bq A Q₁ R₁) : Raises (β.toLocal.inr (Bridge.RB Bq A)) β.lower where
  law := by
    classical
    exact Local.Law.inr (by convert β.toLocal_law)
  str _ := rfl
  typ H _ q := β.eval_read_toLocal (fun q => H (.inr q)) _ q

end Sylvanite.Quantum
