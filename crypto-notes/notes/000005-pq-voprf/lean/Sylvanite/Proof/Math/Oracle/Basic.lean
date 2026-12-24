import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
import Sylvanite.Spec.Oracle
import Sylvanite.Proof.Math.Privacy.Close
/-! Laws of oracle programs: monad laws, semantics, costs, the lazy oracle, the hazard bound. -/
open PMF ENNReal
namespace Sylvanite
open Privacy

section Ex
variable {α β : Type*}

theorem ex_le_add (p : PMF α) {f g : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a ∈ p.support, f a ≤ g a + c) : Ex p f ≤ Ex p g + c := by
  refine (ex_mono p h).trans ?_; rw [ex_add, ex_const]

theorem pr_true_eq (p : PMF Bool) : Pr p (· = true) = p true := by
  rw [Pr_eq_tsum, tsum_eq_single true] <;> simp

theorem adv_le_of_close {p p' : PMF Bool} {ε : ℝ≥0∞} (h : Close ε p p') : adv p p' ≤ ε := by
  have := h (· = true)
  simp only [pr_true_eq] at this
  exact sup_le (tsub_le_iff_left.2 this.1) (tsub_le_iff_left.2 this.2)

theorem le_add_adv (p p' : PMF Bool) : p true ≤ p' true + adv p p' :=
  le_add_tsub.trans (by gcongr; exact le_sup_left)

theorem adv_comm (p p' : PMF Bool) : adv p p' = adv p' p := sup_comm _ _
end Ex

namespace Comp
variable {Q Q' Q'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {α β γ σ τ : Type}

theorem bind_def (c : Comp Q R α) (f : α → Comp Q R β) : c >>= f = c.bind f := rfl
theorem coin_bind (p : PMF β) (k : β → Comp Q R α) : coin p >>= k = sample p k := rfl

section sim
variable (h : ∀ q, σ → Comp Q' R' (R q × σ)) (g : ∀ q, Comp Q' R' (R q))

theorem run_compose (h' : ∀ q, τ → PMF (R' q × τ)) (c : Comp Q R α) (s : σ) (t : τ) :
    c.run (compose h h') (s, t) = ((c.sim h s).run h' t).map fun o => (o.1.1, o.1.2, o.2) := by
  rw [run_sim, PMF.map_comp]; exact (PMF.map_id _).symm

end sim

section eval
variable (H : ∀ q, R q)
theorem eval_subst_ask (f : Q' → Q) (c : Comp Q' (fun q => R (f q)) α) :
    (c.subst fun q => ask (f q)).eval H = c.eval fun q => H (f q) := by
  induction c with
  | pure a => simp
  | query q k ih => simp [ih]
  | sample p k ih => simp [ih]

end eval

namespace Cost
variable {w : Q → ℕ} {w' : Q' → ℕ}

/-- If each query raises a measure of the state by at most its weight, a run of cost `n` raises it by at most `n`. -/
theorem run_measure {h : ∀ q, σ → PMF (R q × σ)} (μ : σ → ℕ)
    (hμ : ∀ q s, ∀ o ∈ (h q s).support, μ o.2 ≤ μ s + w q) {c : Comp Q R α} {n : ℕ}
    (hc : Cost w c n) (s : σ) : ∀ o ∈ (c.run h s).support, μ o.2 ≤ μ s + n := by
  induction hc generalizing s with
  | pure a n => intro o ho; simp at ho; subst ho; exact Nat.le_add_right _ _
  | query q k n _ ih =>
    intro o ho
    simp only [run_query, mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    have := ih _ _ o ho; have := hμ q s a ha; omega
  | sample p k n _ ih =>
    intro o ho
    simp only [run_sample, mem_support_bind_iff] at ho
    obtain ⟨a, -, ho⟩ := ho
    exact ih _ _ o ho
end Cost
end Comp

section ro
variable {Q : Type} {R : Q → Type} [DecidableEq Q] {α β : Type} (D : ∀ q, PMF (R q))
open Sylvanite.Comp

theorem Log.Le.of_suffix {L L' : Log Q R} (h : L <:+ L') (hL : L'.NodupKeys) : L.Le L' :=
  fun _ _ e => Log.get_of_mem hL (h.subset (Log.mem_of_get e))

theorem ro_suffix {L : Log Q R} {q : Q} {o : R q × Log Q R} (ho : o ∈ (ro D q L).support) :
    L <:+ o.2 := by
  rcases mem_support_ro D ho with ⟨h, e⟩ | ⟨h, -, e⟩ <;> rw [e]
  exact List.suffix_cons _ _

theorem run_ro_suffix (c : Comp Q R α) (L : Log Q R) :
    ∀ o ∈ (c.run (ro D) L).support, L <:+ o.2 :=
  run_inv _ (L <:+ ·) (fun _ _ h _ ho => h.trans (ro_suffix D ho)) c L (List.suffix_refl _)

theorem run_ro_le (c : Comp Q R α) (L : Log Q R) :
    ∀ o ∈ (c.run (ro D) L).support, L.Le o.2 :=
  run_inv _ (L.Le ·) (fun _ _ h _ ho => h.trans (ro_le D ho)) c L (.refl _)

theorem run_ro_length {c : Comp Q R α} {T : ℕ} (hc : c.QBound T) (L : Log Q R) :
    ∀ o ∈ (c.run (ro D) L).support, o.2.length ≤ L.length + T :=
  Cost.run_measure List.length (fun q L o ho => by
    rcases mem_support_ro D ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [e]) hc L

/-- The total weight of the recorded queries grows by at most the cost. -/
theorem run_ro_weight {w : Q → ℕ} {c : Comp Q R α} {T : ℕ} (hc : c.Cost w T) (L : Log Q R) :
    ∀ o ∈ (c.run (ro D) L).support, (o.2.map fun e => w e.1).sum ≤ (L.map fun e => w e.1).sum + T :=
  Cost.run_measure (fun L : Log Q R => (L.map fun e => w e.1).sum) (fun q L o ho => by
    rcases mem_support_ro D ho with ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [e, add_comm]) hc L

namespace Log
@[simp] theorem evalLog_ask (L : Log Q R) (q : Q) : L.evalLog (ask q) = L.get q := by
  simp [ask]

@[simp] theorem evalLog_bind (L : Log Q R) (c : Comp Q R α) (f : α → Comp Q R β) :
    L.evalLog (c >>= f) = (L.evalLog c).bind fun a => L.evalLog (f a) := by
  induction c with
  | pure a => simp
  | query q k ih => simp [ih, Option.bind_assoc]
  | sample p k ih => simp

@[simp] theorem evalLog_map (L : Log Q R) (f : α → β) (c : Comp Q R α) :
    L.evalLog (f <$> c) = (L.evalLog c).map f := by
  rw [Comp.map_def, evalLog_bind]; cases L.evalLog c <;> rfl

end Log

theorem run_ro_of_evalLog {L : Log Q R} {c : Comp Q R α} {a : α} (e : L.evalLog c = some a) :
    c.run (ro D) L = PMF.pure (a, L) := by
  induction c with
  | pure b => cases e; rfl
  | query q k ih =>
    simp only [Log.evalLog_query, Option.bind_eq_some_iff] at e
    obtain ⟨r, hr, e⟩ := e
    rw [run_query, ro_of_some D hr, PMF.pure_bind]; exact ih r e
  | sample p k ih => simp at e

/-- A coin-free program can be replayed on the table that it leaves. -/
theorem evalLog_of_run {c : Comp Q R α} (hc : c.Det) (L : Log Q R) :
    ∀ o ∈ (c.run (ro D) L).support, o.2.evalLog c = some o.1 := by
  induction hc generalizing L with
  | pure a => intro o ho; simp at ho; subst ho; rfl
  | query q k _ ih =>
    intro o ho
    simp only [run_query, mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    rw [Log.evalLog_query, run_ro_le D _ _ o ho q _ (ro_get D ha)]
    exact ih _ _ o ho

/-- Whatever a program returns against the lazy oracle, it can return against every function
that extends the final table. -/
theorem mem_eval_of_run (c : Comp Q R α) (L : Log Q R) :
    ∀ o ∈ (c.run (ro D) L).support, ∀ H : ∀ q, R q, (∀ q r, o.2.get q = some r → H q = r) →
      o.1 ∈ (c.eval H).support := by
  induction c generalizing L with
  | pure a => intro o ho H _; simp at ho; subst ho; simp
  | query q k ih =>
    intro o ho H hH
    simp only [run_query, mem_support_bind_iff] at ho
    obtain ⟨a, ha, ho⟩ := ho
    rw [eval_query, hH q _ (run_ro_le D _ _ o ho q _ (ro_get D ha))]
    exact ih _ _ o ho H hH
  | sample p k ih =>
    intro o ho H hH
    simp only [run_sample, eval_sample, mem_support_bind_iff] at ho ⊢
    obtain ⟨b, hb, ho⟩ := ho
    exact ⟨b, hb, ih _ _ o ho H hH⟩

/-- **Hazard bound**, weighted. If a fresh query `q` makes `P` true with probability at most
`w q * ε`, then `P` holds of some table met after `L₀` with probability at most `n * ε`. -/
theorem hazard_weight {w : Q → ℕ} (P : Log Q R → Prop) (ε : ℝ≥0∞) (B : ℕ)
    (hP : ∀ L q, L.length < B → ¬ P L → Log.get L q = none →
      Pr (D q) (fun r => P (⟨q, r⟩ :: L)) ≤ w q * ε)
    {c : Comp Q R α} {n T : ℕ} (hw : c.Cost w n) (hc : c.QBound T) (L₀ : Log Q R) (h₀ : ¬ P L₀)
    (hB : L₀.length + T ≤ B) :
    Pr (c.run (ro D) L₀) (fun o => ∃ L, L₀ <:+ L ∧ L <:+ o.2 ∧ P L) ≤ n * ε := by
  classical
  induction hw generalizing L₀ T with
  | pure a n =>
    rw [pr_eq_zero]; · exact zero_le
    rintro o ho ⟨L, h1, h2, h3⟩
    simp at ho; subst ho
    exact h₀ (h1.sublist.antisymm h2.sublist ▸ h3)
  | query q k n _ ih =>
    obtain ⟨hT, hk⟩ := hc.of_query
    cases hq : L₀.get q with
    | some r =>
      rw [run_query, ro_of_some D hq, PMF.pure_bind]
      exact (ih r (hk r) L₀ h₀ (by omega)).trans (by gcongr; omega)
    | none =>
      rw [run_query, ro_of_none D hq, PMF.bind_map, pr_bind_ex]
      refine (ex_le_add _ (g := fun r => if P (⟨q, r⟩ :: L₀) then 1 else 0) (c := n * ε)
        fun r _ => ?_).trans ?_
      · split_ifs with hr
        · exact (Pr_le_one _ _).trans le_self_add
        · rw [zero_add]
          refine le_trans (Pr_mono _ ?_) (ih r (hk r) _ hr (by simp; omega))
          rintro o ho ⟨L, h1, h2, h3⟩
          refine ⟨L, ?_, h2, h3⟩
          have hs := run_ro_suffix D _ _ o ho
          have hne : L₀ ≠ L := fun e => h₀ (e ▸ h3)
          refine List.suffix_of_suffix_length_le hs h2 ?_
          have := h1.length_le
          have : L₀.length ≠ L.length := fun e => hne (h1.eq_of_length e)
          simp; omega
      · rw [← pr_eq_ex, Nat.cast_add, add_mul]
        gcongr; exact hP L₀ q (by omega) h₀ hq
  | sample p k n _ ih =>
    rw [run_sample]
    exact Pr_bind_le _ _ _ fun b _ => ih b (hc.of_sample b) L₀ h₀ hB

/-- **Hazard bound.** -/
theorem hazard (P : Log Q R → Prop) (ε : ℝ≥0∞) (n₀ T : ℕ)
    (hP : ∀ L q, L.length < n₀ + T → ¬ P L → Log.get L q = none →
      Pr (D q) (fun r => P (⟨q, r⟩ :: L)) ≤ ε)
    {c : Comp Q R α} (hc : c.QBound T) (L₀ : Log Q R) (h₀ : ¬ P L₀) (hl : L₀.length ≤ n₀) :
    Pr (c.run (ro D) L₀) (fun o => ∃ L, L₀ <:+ L ∧ L <:+ o.2 ∧ P L) ≤ T * ε :=
  hazard_weight D (w := fun _ => 1) P ε (n₀ + T) (by simpa using hP) hc hc L₀ h₀ (by omega)

/-- The hazard bound from the empty table. -/
theorem hazard_nil (P : Log Q R → Prop) (ε : ℝ≥0∞) (T : ℕ)
    (hP : ∀ L q, L.length < T → ¬ P L → Log.get L q = none →
      Pr (D q) (fun r => P (⟨q, r⟩ :: L)) ≤ ε)
    {c : Comp Q R α} (hc : c.QBound T) (h₀ : ¬ P []) :
    Pr (c.run (ro D) []) (fun o => ∃ L, L <:+ o.2 ∧ P L) ≤ T * ε := by
  simpa using hazard D P ε 0 T (by simpa using hP) hc [] h₀ le_rfl
end ro
end Sylvanite
