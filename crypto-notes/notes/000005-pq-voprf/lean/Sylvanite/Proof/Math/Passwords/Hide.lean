import Sylvanite.Proof.Math.Passwords.PeekDefs
import Sylvanite.Proof.Math.Passwords.ToolsAvg
import Sylvanite.Proof.Math.Oracle.Hidden
/-! Hiding for a random set, and two more facts on lazily sampled oracles. -/
open ENNReal MeasureTheory
namespace Sylvanite.Pw
open Sylvanite.Comp
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

theorem lint_pmf {K : Type} (μ : PMF K) (f : K → ℝ≥0∞) :
    ∫⁻ k, f k ∂(@PMF.toMeasure K ⊤ μ) = Ex μ f := by
  letI : MeasurableSpace K := ⊤
  have : μ.toMeasure = Measure.sum fun k => μ k • Measure.dirac k := by
    ext s hs
    rw [PMF.toMeasure_apply _ hs, Measure.sum_apply _ hs]
    exact tsum_congr fun k => by by_cases h : k ∈ s <;> simp [h]
  rw [this, lintegral_sum_measure]
  exact tsum_congr fun k => by simp

theorem ex_countP {K X : Type} (μ : PMF K) (S : K → X → Prop) [∀ k, DecidablePred (S k)] {p : ℝ≥0∞}
    (h : ∀ x, Pr μ (S · x) ≤ p) (l : List X) :
    Ex μ (fun k => (l.countP fun x => S k x : ℕ)) ≤ l.length * p := by
  induction l with
  | nil => simp [ex_const]
  | cons x l ih =>
    simp only [List.countP_cons, Nat.cast_add, ex_add, List.length_cons, add_mul, Nat.cast_one, one_mul]
    refine add_le_add ih (le_trans (le_of_eq ?_) (h x))
    rw [pr_eq_ex]; exact ex_congr _ fun k _ => by by_cases h : S k x <;> simp [h]

section
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {I K α : Type}

abbrev wI (ef : Effect O) : ISig ef I → ℕ := Sum.elim (fun e => ef.cost e.1) fun _ => 1

theorem looks_length {peek : ef.E → ef.τ → PMF (List X)}
    (hl : ∀ e t, ∀ l ∈ (peek e t).support, l.length ≤ ef.cost e) (q : ISig ef I) (t) :
    ∀ l ∈ (looks ef peek q t).support, l.length ≤ wI ef q := by
  rcases q with e | x
  · exact hl _ _
  · intro l h; simp [looks] at h; simp [h]

theorem ex_totJ {peek : ef.E → ef.τ → PMF (List X)}
    (hl : ∀ e t, ∀ l ∈ (peek e t).support, l.length ≤ ef.cost e) (μ : PMF K) {S : K → I → X → Prop}
    {p : ℝ≥0∞} (hp : ∀ i x, Pr μ (S · i x) ≤ p) {w : ISig ef I → ℕ}
    (hw : ∀ q, (∀ k x, ¬ S k (ISig.idx ef q) x) ∨ wI ef q ≤ w q) (Ω : I → ∀ x, RX O x)
    {c : Comp (ISig ef I) (IAns ef) α} {T : ℕ} (hc : c.Cost w T) (t) :
    Ex μ (fun k => totJ ef peek (S k) Ω c t) ≤ T * p := by
  classical
  induction hc generalizing t with
  | pure a n => simp [totJ, ex_const]
  | sample q k n _ ih => simp only [totJ]; rw [Hidden.ex_comm]; exact ex_le_of_le _ fun b _ => ih b t
  | query q k n _ ih =>
    simp only [totJ, ex_add, Nat.cast_add, add_mul]
    refine add_le_add ?_ ?_
    · rw [Hidden.ex_comm]
      refine ex_le_of_le _ fun l h => ?_
      rcases hw q with h0 | h1
      · simp [h0, ex_const]
      · exact (ex_countP μ _ (hp _) l).trans (by gcongr; exact (looks_length hl q t l h).trans h1)
    · rw [Hidden.ex_comm]; exact ex_le_of_le _ fun o _ => ih o.1 o.2

/-- **Hiding.** The oracles named by `k` differ from fixed ones on a set that holds each input with
probability at most `p`. -/
theorem hides {f g} (hp : ef.Peeks f) (hf : Concave f g) (μ : PMF K) (Ω : K → I → ∀ x, RX O x)
    (Ω' : I → ∀ x, RX O x) (S : K → I → X → Prop) {p : ℝ≥0∞} {w : ISig ef I → ℕ}
    (hS : ∀ k i x, ¬ S k i x → Ω k i x = Ω' i x) (hμ : ∀ i x, Pr μ (S · i x) ≤ p)
    (hw : ∀ q, (∀ k x, ¬ S k (ISig.idx ef q) x) ∨ wI ef q ≤ w q)
    {c : Comp (ISig ef I) (IAns ef) α} {T : ℕ} (hc : c.Cost w T) (E : K → α → Prop) :
    let real := Ex μ fun k => Pr (c.run (stepJ ef (Ω k)) ef.t₀) fun o => E k o.1
    let ideal := Ex μ fun k => Pr (c.run (stepJ ef Ω') ef.t₀) fun o => E k o.1
    real ≤ f T (T * p) ideal ∧ ideal ≤ f T (T * p) real := by
  obtain ⟨peek, hl, hop⟩ := hp
  have h := fun k => hop (Ω k) Ω' (S k) w (hS k) (fun q => (hw q).imp_left fun h => h k) c T hc (E k)
  have ht := ex_totJ hl μ hμ hw Ω' hc ef.t₀
  have key : ∀ a a' : K → ℝ≥0∞, (∀ k, a k ≤ f T (totJ ef peek (S k) Ω' c ef.t₀) (a' k)) →
      Ex μ a ≤ f T (T * p) (Ex μ a') := fun a a' h => by
    letI : MeasurableSpace K := ⊤
    have := hf.avg T μ.toMeasure (τ := fun k => totJ ef peek (S k) Ω' c ef.t₀) (a := a')
      measurable_from_top measurable_from_top
    simp only [lint_pmf] at this
    exact (ex_mono μ fun k _ => h k).trans (this.trans (hf.mono T ht le_rfl))
  exact ⟨key _ _ fun k => (h k).1, key _ _ fun k => (h k).2⟩

theorem Concave.add {f g} (hf : Concave f g) {T τ a b} (h : a ≤ f T τ b) (ha : a ≤ 1) (hb : b ≤ 1) :
    a ≤ b + g T τ := (le_min ha h).trans (hf.le T τ b hb)
end

section
variable {Q Q' U Z α : Type} {R : Q → Type} {R' : Q' → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]

/-- `out_reindex` with the renaming given as a relation. -/
theorem out_rename (k : ∀ q, Comp Q' R' (R q)) (T : Q → Q' → Prop)
    (hT : ∀ q₁ q₂ q', T q₁ q' → T q₂ q' → q₁ = q₂)
    (hk : ∀ q, ∃ q', T q q' ∧ ∃ g : R' q' → R q, k q = g <$> Comp.ask q' ∧ (unif R' q').map g = unif R q)
    (c : Comp Q R α) : out (unif R') (c.subst k) [] = out (unif R) c [] := by
  choose ι h1 g h2 h3 using hk
  rw [funext h2]
  exact out_reindex (fun a b e => hT a b _ (h1 a) (by rw [e]; exact h1 b)) g h3 c

variable [DecidableEq U] [DecidableEq Z] {B : Type} [Fintype B] [Nonempty B] (N : ℕ)

/-- The position of `u` in the list, cut at `N`. -/
def slot (u : U) (l : List U) : Fin (N + 1) := ⟨min (l.idxOf u) N, by omega⟩
def enter (u : U) (l : List U) : List U := if u ∈ l then l else l ++ [u]

/-- Names are numbered by first use. -/
def alloc : ∀ q : (U × Z) ⊕ Q, List U →
    Comp ((Fin (N + 1) × Z) ⊕ Q) (SumR (fun _ => B) R) (SumR (fun _ => B) R q × List U)
  | .inl q, l => (·, enter q.1 l) <$>
      Comp.ask (Q := (Fin (N + 1) × Z) ⊕ Q) (R := SumR (fun _ => B) R) (.inl (slot N q.1 l, q.2))
  | .inr q, l => (·, l) <$> Comp.ask (Q := (Fin (N + 1) × Z) ⊕ Q) (R := SumR (fun _ => B) R) (.inr q)

theorem out_alloc {c : Comp ((U × Z) ⊕ Q) (SumR (fun _ => B) R) α}
    (hc : c.Cost (Sum.elim (fun _ => 1) fun _ => 0) N) :
    out (unif _) (Prod.fst <$> c.sim (alloc N) []) [] = out (unif _) c [] := by
  rw [out, run_map, run_sim, PMF.map_comp, PMF.map_comp, out]
  have := run_lift_idx (h := compose (alloc N) (ro (unif (SumR (fun _ => B) R))))
    (h' := ro (unif (SumR (fun _ : U × Z => B) R))) (w := fun _ => 0) (ε := 0)
    (v := Sum.elim (fun _ => 1) fun _ => 0)
    (fun m s L => s.1.length + m ≤ N ∧ (∀ q, L.get (.inr q) = s.2.get (.inr q)) ∧
      (∀ u z, L.get (.inl (u, z)) = if u ∈ s.1 then s.2.get (.inl (slot N u s.1, z)) else none) ∧
      ∀ n z, s.1.length ≤ n.val → s.2.get (.inl (n, z)) = none) ?_ (Cost.zero c) hc
    (s := ([], [])) (t := []) ⟨by simp, fun _ => rfl, by simp [Log.get], fun _ _ _ => rfl⟩
  · exact close_zero (by
      simpa [Function.comp_def] using this.close (u := fun o => o.1) (v := fun o => o.1) fun _ _ e => e.1)
  rintro (⟨u, z⟩ | q) m ⟨l, L'⟩ L ⟨h1, h2, h3, h4⟩
  · simp only [Sum.elim_inl] at h1
    simp only [compose, alloc, run_map, run_ask, PMF.map_comp, Nat.cast_zero, zero_mul]
    have hs : ∀ u ∈ l, (slot N u l).val = l.idxOf u ∧ l.idxOf u < l.length := fun u hu => by
      have := List.idxOf_lt_length_of_mem hu; exact ⟨by simp [slot]; omega, this⟩
    have hn : u ∉ l → (slot N u l).val = l.length := fun hu => by
      simp [slot, List.idxOf_eq_length hu]; omega
    have he : ∀ u' ∈ l, slot N u' (enter u l) = slot N u' l := fun u' hu' => by
      unfold enter; split_ifs
      · rfl
      · simp [slot, List.idxOf_append_of_mem hu']
    have he' : slot N u (enter u l) = slot N u l := by
      by_cases hu : u ∈ l
      · exact he u hu
      · simp [slot, enter, hu, List.idxOf_append_of_notMem hu]
    have hm : ∀ u', u' ∈ enter u l ↔ u' ∈ l ∨ u' = u := fun u' => by
      unfold enter; split_ifs with h
      · exact ⟨.inl, fun e => e.elim id fun e => e ▸ h⟩
      · simp
    have hlen : l.length ≤ (enter u l).length ∧ (enter u l).length ≤ l.length + 1 ∧
        (slot N u l).val < (enter u l).length := by
      unfold enter; split_ifs with h
      · have := hs u h; omega
      · have := hn h; simp; omega
    have hg : L.get (.inl (u, z)) = L'.get (.inl (slot N u l, z)) := by
      rw [h3]; split_ifs with h
      · rfl
      · exact (h4 _ _ (hn h).ge).symm
    have inj : ∀ u' ∈ l, slot N u' l = slot N u l → u' = u := fun u' hu' e => by
      have e' := congrArg Fin.val e
      by_cases hu : u ∈ l
      · rw [(hs u hu).1, (hs u' hu').1] at e'
        exact (List.idxOf_inj hu').1 e'
      · have := hs u' hu'; have := hn hu; omega
    have old : ∀ u' z', L.get (.inl (u', z')) =
        if u' ∈ enter u l then L'.get (.inl (slot N u' (enter u l), z')) else none := fun u' z' => by
      rw [h3]
      by_cases h : u' ∈ l
      · rw [if_pos h, if_pos ((hm u').2 (.inl h)), he u' h]
      · by_cases e : u' = u
        · subst e; rw [if_neg h, if_pos ((hm u').2 (.inr rfl)), he', h4 _ _ (hn h).ge]
        · simp [h, hm, e]
    cases e : L'.get (.inl (slot N u l, z)) with
    | some r =>
      rw [ro_of_some _ e, ro_of_some _ (hg.trans e), PMF.pure_map]
      exact .pure ⟨rfl, by show (enter u l).length + m ≤ N; omega, h2, old, fun n z' h => h4 n z' (hlen.1.trans h)⟩
    | none =>
      rw [ro_of_none _ e, ro_of_none _ (hg.trans e), PMF.map_comp]
      refine .of_map _ _ _ fun r _ => ⟨rfl, by simp only [Function.comp]; omega, fun q => ?_,
        fun u' z' => ?_, fun n z' h => ?_⟩ <;> simp only [Function.comp] at *
      · rw [Log.get_cons_ne (by simp), Log.get_cons_ne (by simp), h2]
      · by_cases e' : (u', z') = (u, z)
        · cases e'; rw [if_pos ((hm u).2 (.inr rfl)), he']; simp
        · rw [Log.get_cons_ne (by simpa using e'), old]
          split_ifs with h
          · rw [Log.get_cons_ne]
            intro e2
            simp only [Sum.inl.injEq, Prod.mk.injEq] at e2
            refine e' (Prod.ext ?_ e2.2)
            rcases (hm u').1 h with h | h
            · exact inj u' h ((he u' h).symm.trans e2.1)
            · exact h
          · rfl
      · rw [Log.get_cons_ne, h4 n z' (hlen.1.trans h)]
        intro e2
        simp only [Sum.inl.injEq, Prod.mk.injEq] at e2
        have := hlen.2.2; rw [← e2.1] at this; omega
  · simp only [compose, alloc, run_map, run_ask, PMF.map_comp, Nat.cast_zero, zero_mul]
    simp only [Sum.elim_inr, zero_add] at h1
    cases e : L'.get (.inr q) with
    | some r =>
      rw [ro_of_some _ e, ro_of_some _ ((h2 q).trans e), PMF.pure_map]
      exact .pure ⟨rfl, h1, h2, h3, h4⟩
    | none =>
      rw [ro_of_none _ e, ro_of_none _ ((h2 q).trans e), PMF.map_comp]
      refine .of_map _ _ _ fun r _ => ⟨rfl, h1, fun q' => ?_, fun u' z' => ?_, fun n z' h => ?_⟩ <;>
        simp only [Function.comp] at *
      · by_cases e' : q' = q
        · subst e'; simp
        · rw [Log.get_cons_ne (by simpa using e'), Log.get_cons_ne (by simpa using e'), h2]
      · rw [Log.get_cons_ne (by simp), Log.get_cons_ne (by simp), h3]
      · rw [Log.get_cons_ne (by simp), h4 n z' h]
end
end Sylvanite.Pw
