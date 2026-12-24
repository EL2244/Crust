import Sylvanite.Spec.Reductions
import Sylvanite.Proof.Math.Oracle.Basic
import Sylvanite.Spec.Lemmas.Eqns.Spec.Protocol
/-! Running protocol programs on the three tables, and taking one table outside. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp Privacy

section
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ σ' τ ρ : Type}

/-- A handler on `mk r t` that is a program over an outer oracle with state `t`. -/
theorem run_outer (h : ∀ q, σ → PMF (R q × σ)) (h' : ∀ q, τ → PMF (R' q × τ))
    (g : ∀ q, ρ → Comp Q' R' (R q × ρ)) (mk : ρ → τ → σ)
    (hg : ∀ q r t, h q (mk r t) = ((g q r).run h' t).map fun o => (o.1.1, mk o.1.2 o.2))
    (c : Comp Q R α) (r : ρ) (t : τ) :
    c.run h (mk r t) = ((c.sim g r).run h' t).map fun o => (o.1.1, mk o.1.2 o.2) := by
  induction c generalizing r t with
  | pure a => simp [PMF.pure_map]
  | query q k ih => simp [hg, ih, PMF.bind_map, PMF.map_bind, Function.comp_def]
  | sample p k ih => simp [ih, PMF.map_bind]

/-- A program whose queries touch one component of the state. -/
theorem run_inner (h : ∀ q, σ → PMF (R q × σ)) (h' : ∀ q, τ → PMF (R' q × τ))
    (g : ∀ q, Comp Q R (R' q)) (mk : τ → σ)
    (hg : ∀ q t, (g q).run h (mk t) = (h' q t).map fun o => (o.1, mk o.2))
    (c : Comp Q' R' α) (t : τ) :
    (c.subst g).run h (mk t) = (c.run h' t).map fun o => (o.1, mk o.2) := by
  induction c generalizing t with
  | pure a => simp [PMF.pure_map]
  | query q k ih => simp [hg, ih, PMF.bind_map, PMF.map_bind, Function.comp_def]
  | sample p k ih => simp [ih, PMF.map_bind]

/-- Related states give ordered expectations, where runs that have gone bad count for nothing. -/
theorem ex_run_le (h : ∀ q, σ → PMF (R q × σ)) (h' : ∀ q, σ' → PMF (R q × σ'))
    (Rel : σ → σ' → Prop) (bad : σ → Prop)
    (hbad : ∀ q s, bad s → ∀ o ∈ (h q s).support, bad o.2)
    (hstep : ∀ q s s', Rel s s' → ∀ (g : R q × σ → ℝ≥0∞) (g' : R q × σ' → ℝ≥0∞),
      (∀ r t t', Rel t t' → g (r, t) ≤ g' (r, t')) → (∀ r t, bad t → g (r, t) = 0) →
      Ex (h q s) g ≤ Ex (h' q s') g')
    (f : α × σ → ℝ≥0∞) (f' : α × σ' → ℝ≥0∞) (hf : ∀ a t t', Rel t t' → f (a, t) ≤ f' (a, t'))
    (hf0 : ∀ a t, bad t → f (a, t) = 0) (c : Comp Q R α) (s : σ) (s' : σ') (hs : Rel s s') :
    Ex (c.run h s) f ≤ Ex (c.run h' s') f' := by
  induction c generalizing s s' with
  | pure a => simpa [ex_pure] using hf a s s' hs
  | query q k ih =>
    simp only [run_query, ex_bind]
    refine hstep q s s' hs _ _ (fun r t t' ht => ih r t t' ht) fun r t ht => ?_
    refine le_antisymm (ex_le_of_le _ fun o ho => (hf0 o.1 o.2 ?_).le) zero_le
    exact run_inv h bad hbad _ _ ht o ho
  | sample p k ih =>
    simp only [run_sample, ex_bind]
    exact ex_mono _ fun b _ => ih b s s' hs
end

namespace Suite
variable {S : Suite} {α : Type}

@[simp] theorem run_hash_rom (q : S.HQ) (L : S.Logs) :
    (hash q).run S.rom L = (ro (unif S.HR) q L.1).map fun o => (o.1, (o.2, L.2)) :=
  run_ask _ _ _

theorem run_liftCl_rom (c : Comp S.cl.Q S.cl.R α) (L : S.Logs) :
    (liftCl c).run S.rom L = (c.run S.cl.ro L.2.1).map fun o => (o.1, (L.1, o.2, L.2.2)) :=
  run_inner S.rom S.cl.ro _ (fun t => (L.1, t, L.2.2)) (fun q t => by
    rw [run_ask]; simp [rom, sumH, PMF.map_comp, Function.comp_def]) c L.2.1

theorem run_liftPk (c : Comp S.pk.Q S.pk.R α) (L : S.Logs) :
    (liftPk c).run S.rom L = (c.run S.pk.ro L.2.2).map fun o => (o.1, (L.1, L.2.1, o.2)) :=
  run_inner S.rom S.pk.ro _ (fun t => (L.1, L.2.1, t)) (fun q t => by
    rw [run_ask]; simp [rom, sumH, PMF.map_comp, Function.comp_def]) c L.2.2

/-- The hash table and the client-proof table only grow. -/
def Grows (L L' : S.Logs) : Prop :=
  L.1.Le L'.1 ∧ L.2.1 <:+ L'.2.1

theorem Grows.refl (L : S.Logs) : Grows L L := ⟨.refl _, List.suffix_refl _⟩
theorem Grows.trans {L L' L'' : S.Logs} (h : Grows L L') (h' : Grows L' L'') : Grows L L'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem rom_grows (q : S.Q) (L : S.Logs) : ∀ o ∈ (S.rom q L).support, Grows L o.2 := by
  rcases q with q | q | q <;>
    simp only [rom, sumH, PMF.support_map, Set.mem_image, forall_exists_index, and_imp]
  · rintro _ o ho rfl; exact ⟨ro_le _ ho, List.suffix_refl _⟩
  · rintro _ _ o ho rfl rfl; exact ⟨.refl _, ro_suffix _ ho⟩
  · rintro _ _ o ho rfl rfl; exact .refl _

theorem run_grows (c : S.M α) (L : S.Logs) : ∀ o ∈ (c.run S.rom L).support, Grows L o.2 :=
  run_inv _ (Grows L) (fun q s h o ho => h.trans (rom_grows q s o ho)) c L (.refl _)

/-- Counts queries to the client-proof oracle. -/
def wCl : S.Q → ℕ | .inr (.inl _) => 1 | _ => 0
/-- Counts queries to the key-proof oracle. -/
def wPk : S.Q → ℕ | .inr (.inr _) => 1 | _ => 0

/-- The client-proof oracle is outside; the other two are simulated. -/
noncomputable def outCl : ∀ q : S.Q, Log S.HQ S.HR × S.pk.L →
    Comp S.cl.Q S.cl.R (S.R q × (Log S.HQ S.HR × S.pk.L))
  | .inl q, r => coin ((ro (unif S.HR) q r.1).map fun o => (o.1, (o.2, r.2)))
  | .inr (.inl q), r => (·, r) <$> ask q
  | .inr (.inr q), r => coin ((S.pk.ro q r.2).map fun o => (o.1, (r.1, o.2)))

/-- The key-proof oracle is outside; the other two are simulated. -/
noncomputable def outPk : ∀ q : S.Q, Log S.HQ S.HR × S.cl.L →
    Comp S.pk.Q S.pk.R (S.R q × (Log S.HQ S.HR × S.cl.L))
  | .inl q, r => coin ((ro (unif S.HR) q r.1).map fun o => (o.1, (o.2, r.2)))
  | .inr (.inl q), r => coin ((S.cl.ro q r.2).map fun o => (o.1, (r.1, o.2)))
  | .inr (.inr q), r => (·, r) <$> ask q

theorem run_outCl (c : S.M α) (L : S.Logs) :
    c.run S.rom L = ((c.sim outCl (L.1, L.2.2)).run S.cl.ro L.2.1).map
      fun o => (o.1.1, (o.1.2.1, o.2, o.1.2.2)) :=
  run_outer S.rom S.cl.ro outCl (fun r t => (r.1, t, r.2)) (fun q r t => by
    rcases q with q | q | q <;>
      simp [rom, sumH, outCl, PMF.map_comp, Function.comp_def]) c (L.1, L.2.2) L.2.1

theorem run_outPk (c : S.M α) (L : S.Logs) :
    c.run S.rom L = ((c.sim outPk (L.1, L.2.1)).run S.pk.ro L.2.2).map
      fun o => (o.1.1, (o.1.2.1, o.1.2.2, o.2)) :=
  run_outer S.rom S.pk.ro outPk (fun r t => (r.1, r.2, t)) (fun q r t => by
    rcases q with q | q | q <;>
      simp [rom, sumH, outPk, PMF.map_comp, Function.comp_def]) c (L.1, L.2.1) L.2.2

theorem qbound_outCl {c : S.M α} {n : ℕ} (h : c.Cost wCl n) (r) : (c.sim outCl r).QBound n :=
  Cost.sim (fun q s => by
    rcases q with q | q | q
    exacts [Cost.coin _ _, (Cost.ask q).map _, Cost.coin _ _]) h r

theorem qbound_outPk {c : S.M α} {n : ℕ} (h : c.Cost wPk n) (r) : (c.sim outPk r).QBound n :=
  Cost.sim (fun q s => by
    rcases q with q | q | q
    exacts [Cost.coin _ _, Cost.coin _ _, (Cost.ask q).map _]) h r

section Cost
variable {w : S.Q → ℕ} (hw : ∀ q, w (.inl q) = 0)
include hw

theorem cost_hash (q : S.HQ) : (hash q).Cost w 0 := hw q ▸ Cost.ask (w := w) (.inl q)

theorem cost_prf (kid k tag input) : (S.prf kid k tag input).Cost w 0 := by
  refine (cost_hash hw _).bind (m := 0) fun r => ?_
  split
  · refine (cost_hash hw _).bind (m := 0) fun r => ?_
    dsimp only
    split
    exacts [Cost.pure _ _, (cost_hash hw _).map _]
  · exact Cost.pure _ _

theorem cost_respond (kid tag ct z) : (S.respond kid tag ct z).Cost w 0 := by
  unfold respond
  dsimp only
  split
  exacts [Cost.pure _ _, (cost_hash hw _).bind (m := 0) fun _ => Cost.pure _ _]

theorem cost_evaluate {sk : S.ServerKey} {n : ℕ}
    (hv : ∀ st K π, (liftCl (S.cl.verify st K π)).Cost w n) (tag req) :
    (S.evaluate sk tag req).Cost w n := by
  refine (cost_hash hw _).bind' (m := n) (fun r => ?_) (by omega)
  split
  · refine (hv _ _ _).bind (m := 0) fun b => ?_
    split
    exacts [(cost_respond hw _ _ _ _).map _, Cost.pure _ _]
  · exact Cost.pure _ _

omit hw in
theorem cost_allC {Q R} {w : Q → ℕ} (l : List (Comp Q R Bool)) (h : ∀ c ∈ l, c.Cost w 0) :
    (allC l).Cost w 0 := by
  induction l with
  | nil => exact Cost.pure _ _
  | cons c l ih =>
    exact (h c (by simp)).bind (m := 0) fun _ =>
      (ih fun c hc => h c (by simp [hc])).bind (m := 0) fun _ => Cost.pure _ _

theorem cost_omuPlay {A : S.OmuAdv} {qH qE qV n : ℕ} (hA : A.Bounded qH qE qV)
    (hw1 : ∀ q, w q ≤ 1) (hv : ∀ st K π, (liftCl (S.cl.verify st K π)).Cost w n)
    (sk : S.ServerKey) : (S.omuPlay A sk).Cost w (qH + qE * n) := by
  have h := (hA sk.pk sk.π).1.add ((hA sk.pk sk.π).2.1.smul n)
  refine (Cost.sim (fun q s => ?_) h _).bind' (m := 0) (fun o => ?_) (by rw [mul_comm]; omega)
  · rcases q with q | ⟨tag, req⟩ | ⟨tag, input, out⟩
    · exact ((Cost.ask q).map _).mono (by simpa [OQ.wH, OQ.wE] using hw1 q)
    · exact (cost_evaluate hw hv tag req).bind' (m := 0) (fun _ => Cost.pure _ _)
        (by simp [OQ.wH, OQ.wE])
    · exact (cost_prf hw _ _ _ _).bind' (m := 0) (fun _ => Cost.pure _ _) (by simp)
  · dsimp only
    split
    · refine cost_allC _ fun c hc => ?_
      obtain ⟨io, -, rfl⟩ := List.mem_map.1 hc
      exact (cost_prf hw _ _ _ _).map _
    · exact Cost.pure _ _
end Cost

theorem cost_omuPlay_cl {A : S.OmuAdv} {qH qE qV cp cv : ℕ} (hA : A.Bounded qH qE qV)
    (hc : S.cl.Costs cp cv) (sk : S.ServerKey) : (S.omuPlay A sk).Cost wCl (qH + qE * cv) :=
  cost_omuPlay (fun _ => rfl) hA (fun q => by rcases q with q | q | q <;> simp [wCl])
    (fun st K π => Cost.subst (fun q => Cost.ask (w := wCl) (.inr (.inl q))) (hc.verify st K π)) sk

theorem cost_omuPlay_pk {A : S.OmuAdv} {qH qE qV : ℕ} (hA : A.Bounded qH qE qV)
    (sk : S.ServerKey) : (S.omuPlay A sk).Cost wPk qH :=
  cost_omuPlay (n := 0) (fun _ => rfl) hA (fun q => by rcases q with q | q | q <;> simp [wPk])
    (fun _ _ _ => Cost.subst (fun q => Cost.ask (w := wPk) (.inr (.inl q))) (Cost.zero _)) sk

end Suite
end Sylvanite
