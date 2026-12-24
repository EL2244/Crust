import Sylvanite.Proof.Math.Passwords.ToolsDefs
import Sylvanite.Proof.Math.Oracle.Hidden
/-! Programs of a model as runs against two oracles side by side, and the rules for `All`. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp

namespace Comp.All
variable {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} {Φ Ψ : α → Prop}

theorem mono {c : Comp Q R α} (h : c.All Φ) (hΦ : ∀ a, Φ a → Ψ a) : c.All Ψ := by
  induction h with
  | pure a h => exact .pure a (hΦ a h)
  | query q k _ ih => exact .query q k ih
  | sample p k _ ih => exact .sample p k ih

theorem bind {c : Comp Q R α} {k : α → Comp Q R β} {T : β → Prop} (h : c.All Φ)
    (hk : ∀ a, Φ a → (k a).All T) : (c >>= k).All T := by
  induction h with
  | pure a h => exact hk a h
  | query q k _ ih => exact .query q _ ih
  | sample p k _ ih => exact .sample p _ ih

theorem triv (c : Comp Q R α) : c.All fun _ => True := by
  induction c with
  | pure a => exact .pure a trivial
  | query q k ih => exact .query q k ih
  | sample p k ih => exact .sample p k fun b _ => ih b

theorem of_forall (c : Comp Q R α) (h : ∀ a, Φ a) : c.All Φ := (triv c).mono fun a _ => h a

theorem map {c : Comp Q R α} {f : α → β} {T : β → Prop} (h : c.All fun a => T (f a)) : (f <$> c).All T :=
  h.bind fun _ h => .pure _ h

theorem and {c : Comp Q R α} (h : c.All Φ) (h' : c.All Ψ) : c.All fun a => Φ a ∧ Ψ a := by
  induction h with
  | pure a h => cases h'; exact .pure a ⟨h, ‹_›⟩
  | query q k _ ih => cases h' with | query _ _ h' => exact .query q k fun r => ih r (h' r)
  | sample p k _ ih => cases h' with | sample _ _ h' => exact .sample p k fun b hb => ih b hb (h' b hb)

theorem ask {q : Q} {T : R q → Prop} (h : ∀ r, T r) : (Comp.ask q : Comp Q R _).All T :=
  .query q _ fun r => .pure r (h r)

theorem coin {p : PMF α} (h : ∀ a ∈ p.support, Φ a) : (Comp.coin p : Comp Q R α).All Φ :=
  .sample p _ fun a ha => .pure a (h a ha)

theorem subst {c : Comp Q R α} (h : c.All Φ) (g : ∀ q, Comp Q' R' (R q)) : (c.subst g).All Φ := by
  induction h with
  | pure a h => exact .pure a h
  | query q k _ ih => exact (triv (g q)).bind fun r _ => ih r
  | sample p k _ ih => exact .sample p _ ih

theorem sim {h : ∀ q, σ → Comp Q' R' (R q × σ)} (I : σ → Prop)
    (hI : ∀ q s, I s → (h q s).All fun o => I o.2) (c : Comp Q R α) {s : σ} (hs : I s) :
    (c.sim h s).All fun o => I o.2 := by
  induction c generalizing s with
  | pure a => exact .pure _ hs
  | query q k ih => exact (hI q s hs).bind fun o ho => ih o.1 ho
  | sample p k ih => exact .sample p _ fun b _ => ih b hs

theorem run {c : Comp Q R α} (hc : c.All Φ) (h : ∀ q, σ → PMF (R q × σ)) (s : σ) :
    ∀ o ∈ (c.run h s).support, Φ o.1 := by
  induction hc generalizing s with
  | pure a ha => intro o ho; simp at ho; subst ho; exact ha
  | query q k _ ih =>
    intro o ho
    simp only [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, -, ho⟩ := ho; exact ih _ _ o ho
  | sample p k _ ih =>
    intro o ho
    simp only [run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho; exact ih _ ha _ o ho
end Comp.All

/-- The same query, or two whose answers correspond by `e`, on two tables. -/
theorem ro_lift {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} [DecidableEq Q] [DecidableEq Q']
    {D : ∀ q, PMF (R q)} {D' : ∀ q, PMF (R' q)} {q : Q} {q' : Q'} {L : Log Q R} {L' : Log Q' R'}
    (e : R q → R' q') (he : (D q).map e = D' q') (h : L'.get q' = (L.get q).map e)
    {Φ : R q × Log Q R → R' q' × Log Q' R' → Prop} (old : ∀ a, L.get q = some a → Φ (a, L) (e a, L'))
    (new : ∀ a, L.get q = none → Φ (a, ⟨q, a⟩ :: L) (e a, ⟨q', e a⟩ :: L')) :
    Lift Φ 0 (ro D q L) (ro D' q' L') := by
  cases e' : L.get q with
  | some r =>
    rw [e'] at h
    rw [ro_of_some D e', ro_of_some D' h]
    exact .pure (old r e')
  | none =>
    rw [e'] at h
    rw [ro_of_none D e', ro_of_none D' h, ← he, PMF.map_comp]
    exact .of_map _ _ _ fun r _ => new r e'

theorem unif_eq {A : Type} (i i' : Fintype A) (n n' : Nonempty A) :
    @PMF.uniformOfFintype A i n = @PMF.uniformOfFintype A i' n' := by
  congr; exact Subsingleton.elim _ _

namespace Pw
open Final Final.Model
variable {Q G G' σ τ τ' α : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type} {M : Model Q R}

/-- The run of a program whose game calls are answered by `h`, with the final state of `h`. -/
noncomputable def runH (M : Model Q R) (h : ∀ g, τ → PMF (RG g × τ)) (t : τ) (c : M.Adv G RG α) :
    PMF (α × τ) :=
  M.init.bind fun m => (c.run (prodH M.step h) (m, t)).map fun o => (o.1, o.2.2)

theorem run_alone (h : ∀ g, τ → PMF (RG g × τ)) (c : M.Prog α) (m : M.σ) (t : τ) :
    (alone (RG := RG) c).run (prodH M.step h) (m, t) = (c.run M.step m).map fun o => (o.1, o.2, t) :=
  run_liftL M.step h c m t

theorem run_call (h : ∀ g, τ → PMF (RG g × τ)) (g : G) (m : M.σ) (t : τ) :
    (Model.call (M := M) (RG := RG) g).run (prodH M.step h) (m, t) =
      (h g t).map fun o => (o.1, m, o.2) := run_ask _ _ _

theorem runP_eq_runH {P : Type} {RP : P → Type} [DecidableEq P] [∀ p, Fintype (RP p)]
    [∀ p, Nonempty (RP p)] (c : M.Adv P RP α) :
    runP M c = (runH M (ro (unif RP)) [] c).map Prod.fst := by
  rw [runP, Model.run, runH, PMF.map_bind]
  refine congrArg _ (funext fun m => ?_)
  have : serve (M := M) (fun p L => Comp.coin (ro (unif RP) p L)) c [] =
      c.sim (keepL (ro (unif RP))) [] := by
    unfold serve; congr 1; funext q L; cases q <;> rfl
  rw [this, run_map, run_keepL]
  simp [PMF.map_comp, Function.comp_def]

theorem run_via {g : ∀ q, M.Adv G' RG' (RG q)} {h : ∀ g, τ → PMF (RG' g × τ)}
    {hg : ∀ g, τ → PMF (RG g × τ)}
    (e : ∀ q m t, (g q).run (prodH M.step h) (m, t) = (hg q t).map fun o => (o.1, m, o.2))
    (c : M.Adv G RG α) (s : M.σ × τ) :
    (via g c).run (prodH M.step h) s = c.run (prodH M.step hg) s := by
  rw [via, run_subst]; congr 1; funext q ⟨m, t⟩
  rcases q with q | q
  · exact (run_alone h _ m t).trans (by rw [run_ask]; rfl)
  · exact e q m t

theorem runH_via {g : ∀ q, M.Adv G' RG' (RG q)} {h : ∀ g, τ → PMF (RG' g × τ)}
    {hg : ∀ g, τ → PMF (RG g × τ)}
    (e : ∀ q m t, (g q).run (prodH M.step h) (m, t) = (hg q t).map fun o => (o.1, m, o.2))
    (c : M.Adv G RG α) (t : τ) : runH M h t (via g c) = runH M hg t c := by
  simp only [runH, run_via e]

theorem runH_wrap {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} {h : ∀ g, τ → PMF (RG' g × τ)}
    {hk : ∀ g, σ × τ → PMF (RG g × σ × τ)}
    (e : ∀ q s m t, (k q s).run (prodH M.step h) (m, t) =
      (hk q (s, t)).map fun o => ((o.1, o.2.1), m, o.2.2))
    (c : M.Adv G RG α) (s : σ) (t : τ) :
    runH M h t (wrap k c s) = (runH M hk (s, t) c).map fun o => ((o.1, o.2.1), o.2.2) := by
  rw [runH, runH, PMF.map_bind]
  refine congrArg _ (funext fun m => ?_)
  rw [wrap, run_sim, ← run_map_state' (h := prodH M.step hk) (fun x => (x.2.1, x.1, x.2.2)) _ c (m, s, t)]
  · simp [PMF.map_comp, Function.comp_def]
  · rintro (q | q) ⟨m, s, t⟩
    · simp only [compose, run_map]
      erw [run_alone, run_ask]
      simp [prodH, PMF.map_comp, Function.comp_def]
    · simp only [compose]
      erw [e]
      simp [prodH, PMF.map_comp, Function.comp_def]

theorem runH_map {β : Type} (h : ∀ g, τ → PMF (RG g × τ)) (t : τ) (f : α → β) (c : M.Adv G RG α) :
    (runH M h t (f <$> c)).map Prod.fst = (runH M h t c).map fun o => f o.1 := by
  simp [runH, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Related handlers give the same outputs. -/
theorem runH_fst_eq {h : ∀ g, τ → PMF (RG g × τ)} {h' : ∀ g, τ' → PMF (RG g × τ')} (Φ : τ → τ' → Prop)
    (step : ∀ g t t', Φ t t' → Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0 (h g t) (h' g t'))
    (c : M.Adv G RG α) {t t'} (h0 : Φ t t') :
    (runH M h t c).map Prod.fst = (runH M h' t' c).map Prod.fst := by
  simp only [runH, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun m => ?_)
  refine run_fst_eq (fun s s' : _ × _ => s.1 = s'.1 ∧ Φ s.2 s'.2) ?_ c ⟨rfl, h0⟩
  rintro (q | q) ⟨m, t⟩ ⟨_, t'⟩ ⟨rfl, ht⟩
  · exact .of_map _ _ _ fun _ _ => ⟨rfl, rfl, ht⟩
  · exact .map_iff ((step q t t' ht).mono (fun _ _ h => ⟨h.1, rfl, h.2⟩) le_rfl)

/-- A read of the private function whose answer is dropped changes nothing. -/
theorem run_drop {P : Type} {RP : P → Type} [DecidableEq P] (D : ∀ p, PMF (RP p))
    (h : ∀ g, τ → PMF (RG g × τ)) (c : Comp (G ⊕ P) (SumR RG RP) α) (t : τ) (p : P) (L : Log P RP) :
    ((ro D p L).bind fun o => (c.run (prodH h (ro D)) (t, o.2)).map Prod.fst) =
      (c.run (prodH h (ro D)) (t, L)).map Prod.fst := by
  have e : ∀ L, (c.run (prodH h (ro D)) (t, L)).map Prod.fst =
      out D (Prod.fst <$> c.sim (keepR h) t) L := fun L => by
    simp [out, run_keepR, PMF.map_comp, Function.comp_def]
  simp only [e, out_ro]

end Pw
end Sylvanite
