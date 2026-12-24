import Base.ResThm

namespace Comp
open Skel Classical

namespace Few
def two {σ H B A C : Type} (hon : Step σ H B) (adv : Step σ A C) : Step σ (H ⊕ A) (B ⊕ C) := fun s q => match q with
  | .inl h => (hon s h).map fun r => (.inl r.1, r.2)
  | .inr a => (adv s a).map fun r => (.inr r.1, r.2)

end Few

end Comp

namespace Comp.Ls
open Skel Skel.Prog Skel.Dist Classical

section draw
variable {H B A C A' C' τ σ α : Type}
/-- The simulator that draws its state from D at its first call. -/
def drawStep (step : τ → A' → Prog A C (C' × τ)) (D : Dist τ) : Option τ → A' → Prog A C (C' × Option τ)
  | some t, q => (step t q).map fun r => (r.1, some r.2)
  | none, q => .coin D fun t => (step t q).map fun r => (r.1, some r.2)
def simSys (step : τ → A' → Prog A C (C' × τ)) (hon : Step σ H B) (adv : Step σ A C) : Step (τ × σ) (H ⊕ A') (B ⊕ C') :=
  Few.two (fun s h => (hon s.2 h).map fun r => (r.1, (s.1, r.2))) (wrap step adv)
variable (step : τ → A' → Prog A C (C' × τ)) (D : Dist τ) (hon : Step σ H B) (adv : Step σ A C)
theorem after_draw (T : Prog (H ⊕ A') (B ⊕ C') α) (t : τ) (s : σ) (g : α → Rat) :
    (T.run (simSys (drawStep step D) hon adv) (some t, s)).E (fun r => g r.1) = (T.run (simSys step hon adv) (t, s)).E fun r => g r.1 :=
  Prog.run_map (st := simSys step hon adv) (st' := simSys (drawStep step D) hon adv) (fun x => (some x.1, x.2))
    (fun x q G => by cases q <;> simp only [simSys, Few.two, wrap, drawStep, E_map, E_run_map]) T (t, s) _
theorem before_draw (T : Prog (H ⊕ A') (B ⊕ C') α) (s : σ) (g : α → Rat) (hg : ∀ x, 0 ≤ g x) :
    D.E (fun t => (T.run (simSys step hon adv) (t, s)).E fun r => g r.1) ≤
      (T.run (simSys (drawStep step D) hon adv) (none, s)).E fun r => g r.1 := by
  induction T generalizing s with
  | ret x => simp only [run, E_pure]; exact E_le_const _ (hg x) fun _ _ => Rat.le_refl
  | coin d k ih => simp only [run, E_bind]; rw [E_comm]; exact E_mono _ fun b => ih b s
  | ask q k ih =>
    cases q with
    | inl h => simp only [run, simSys, Few.two, E_bind, E_map]; rw [E_comm]; exact E_mono _ fun r => ih _ r.2
    | inr a =>
      simp only [run, simSys, Few.two, wrap, drawStep, E_bind, E_map, E_run_map]
      exact E_mono _ fun t => E_mono _ fun r => le_of_eq' (after_draw step D hon adv _ _ _ g).symm
end draw

end Comp.Ls

namespace Comp.Ad
open Skel Skel.Prog Skel.Dist Classical
variable {U P X Q A α β : Type}

def Pres (D : Dist U) (t : U → U) : Prop := ∀ G, D.E (fun u => G (t u)) = D.E G

theorem pmf_zero {d : Dist β} {y : β} (h : ¬ d.Supp y) : d.pmf y = 0 := by
  unfold pmf
  rw [E_congr_supp (g := fun _ => 0) fun x hx => if_neg fun (e : x = y) => h (e ▸ hx), E_zero]
theorem E_split (D : Dist U) (k : U → Dist β) : ∃ cov : List β, ∀ (w : U → Rat) (F : U → β → Rat),
    D.E (fun u => w u * (k u).E (F u)) = Skel.lsum cov fun y => D.E fun u => w u * (k u).pmf y * F u y := by
  obtain ⟨cov, hn, hc⟩ := exists_cover (D.atoms.flatMap fun x => (k x.1).atoms.map Prod.fst)
  refine ⟨cov, fun w F => ?_⟩
  rw [← E_lsum]
  refine E_congr_supp fun u ⟨a, ha, _⟩ => ?_
  rw [(k u).E_eq_sum_pmf hn fun y ⟨b, hb, _⟩ => hc y (List.mem_flatMap.2 ⟨_, ha, List.mem_map.2 ⟨_, hb, rfl⟩⟩), ← Skel.lsum_mul_left]
  exact Skel.lsum_congr fun _ _ => (Rat.mul_assoc _ _ _).symm

variable (D : Dist U) (Good : P → Prop) (V : P → (U → U) → Prop) (mk : U → P → X) (st st' : Step X Q A)
def Common (p : P) (q : Q) : Prop := ∃ k : U → Dist (A × P),
  (∀ u G, (st (mk u p) q).E G = (k u).E fun r => G (r.1, mk u r.2)) ∧ (∀ u G, (st' (mk u p) q).E G = (k u).E fun r => G (r.1, mk u r.2)) ∧
  (∀ s, V p s → ∀ u, k (s u) = k u) ∧ ∀ u r, (k u).Supp r → Good r.2 ∧ ∀ s, V r.2 s → V p s

def Both (p : P) (q : Q) : Prop := ∃ (s t t' : U → U) (k : U → Dist (A × P)), V p s ∧ Pres D s ∧ Pres D t ∧ (∀ u, t' (t u) = u) ∧
  (∀ u G, (st (mk u p) q).E G = (k (t (s u))).E fun r => G (r.1, mk (t (s u)) r.2)) ∧
  (∀ u G, (st' (mk u p) q).E G = (k (t u)).E fun r => G (r.1, mk (t u) r.2)) ∧
  ∀ u r, (k u).Supp r → Good r.2 ∧ ∀ s', V r.2 s' → V p s' ∧ (∀ u, k (s' u) = k u) ∧ ∀ u, t' (s' u) = s' (t' u)
theorem recouple' (h : ∀ p q, Good p → Common Good V mk st st' p q ∨ Both D Good V mk st st' p q) (g : α → Rat) (T : Prog Q A α) :
    ∀ (p : P) (w : U → Rat), Good p → (∀ s, V p s → ∀ u, w (s u) = w u) →
      D.E (fun u => w u * (T.run st (mk u p)).E fun r => g r.1) = D.E fun u => w u * (T.run st' (mk u p)).E fun r => g r.1 := by
  induction T with
  | ret x => intro p w _ _; simp only [run, E_pure]
  | coin d k ih =>
    intro p w hp hw
    simp only [run, E_bind]
    rw [E_congr D fun u => (E_mul_left d (w u) _).symm, E_comm, E_congr D fun u => (E_mul_left d (w u) _).symm, E_comm D]
    exact E_congr _ fun b => ih b p w hp hw
  | ask q k ih =>
    intro p w hp hw
    have key : ∀ (w : U → Rat) (c : U → Dist (A × P)),
        (∀ u r, (c u).Supp r → Good r.2 ∧ ∀ s, V r.2 s → ∀ u, w (s u) = w u ∧ c (s u) = c u) →
        D.E (fun u => w u * (c u).E fun r => ((k r.1).run st (mk u r.2)).E fun r => g r.1) =
        D.E fun u => w u * (c u).E fun r => ((k r.1).run st' (mk u r.2)).E fun r => g r.1 := fun w c hc => by
      obtain ⟨cov, e⟩ := E_split D c
      rw [e, e]
      refine Skel.lsum_congr fun y _ => ?_
      by_cases hy : ∃ u, (c u).Supp y
      · obtain ⟨u, hu⟩ := hy
        exact ih y.1 y.2 _ (hc u y hu).1 fun s hs u' => by rw [((hc u y hu).2 s hs u').1, ((hc u y hu).2 s hs u').2]
      · exact E_congr _ fun u => by rw [pmf_zero fun x => hy ⟨u, x⟩]; simp only [Rat.mul_zero, Rat.zero_mul]
    simp only [run, E_bind]
    rcases h p q hp with ⟨c, h1, h2, h3, h4⟩ | ⟨s, t, t', c, h1, h2, h3, h4, h5, h6, h7⟩
    · simp only [h1, h2]
      exact key w c fun u r hr => ⟨(h4 u r hr).1, fun s hs u' => ⟨hw s ((h4 u r hr).2 s hs) u', h3 s ((h4 u r hr).2 s hs) u'⟩⟩
    · simp only [h5, h6]
      have := key (fun u => w (t' u)) c fun u r hr => ⟨(h7 u r hr).1, fun s' hs u' =>
        ⟨by rw [((h7 u r hr).2 s' hs).2.2, hw s' ((h7 u r hr).2 s' hs).1], ((h7 u r hr).2 s' hs).2.1 u'⟩⟩
      rw [← h3, ← h3 fun u => w (t' u) * _] at this
      simp only [h4] at this
      rw [← this, ← h2 fun u => w u * (c (t u)).E fun r => ((k r.1).run st (mk (t u) r.2)).E fun r => g r.1]
      exact E_congr _ fun u => by rw [hw s h1]

end Comp.Ad

namespace Comp.Ad
open Skel Skel.Dist Classical

theorem prodF_shift {J Ev : Type} [DecidableEq J] (k : J → Dist Ev) (e₀ : J → Ev) (u : List J) (hn : u.Nodup) :
    ∀ (f : J → Ev → Ev), (∀ j ∈ u, ∀ G, (k j).E (fun x => G (f j x)) = (k j).E G) → (∀ j, j ∉ u → f j (e₀ j) = e₀ j) →
      ∀ G, (prodF k e₀ u).E (fun e => G fun j => f j (e j)) = (prodF k e₀ u).E G := by
  induction u with
  | nil => intro f _ h0 G; simp only [prodF, E_pure, h0 _ List.not_mem_nil]
  | cons j u ih =>
    intro f h h0 G
    have hj := (List.nodup_cons.1 hn).1
    simp only [prodF, E_bind, E_map]
    rw [← h j List.mem_cons_self fun x => (prodF k e₀ u).E fun e => G (setAt e j x)]
    refine E_congr _ fun x => ?_
    rw [← ih (List.nodup_cons.1 hn).2 (setAt f j id) (fun i hi => by
      rw [setAt_ne _ _ fun (e : i = j) => hj (e ▸ hi)]; exact h i (List.mem_cons_of_mem _ hi)) (fun i hi => by
      by_cases e : i = j
      · subst e; rw [setAt_self]; rfl
      · rw [setAt_ne _ _ e]; exact h0 i (by simp [e, hi])) fun e => G (setAt e j (f j x))]
    refine E_congr _ fun e => congrArg G (funext fun i => ?_)
    by_cases e' : i = j
    · subst e'; rw [setAt_self, setAt_self]
    · rw [setAt_ne _ _ e', setAt_ne _ _ e', setAt_ne _ _ e']

end Comp.Ad

namespace Comp.Mac
open Skel Skel.Prog Skel.Dist Classical
variable {Q A σ σ' Ω α : Type}

noncomputable def upTo (st' : Step σ' Q A) (bad : σ' → Q → Prop) (g : α → Rat) : Prog Q A α → σ' → Rat
  | .ret x, _ => g x
  | .ask q k, s => if bad s q then 1 else (st' s q).E fun r => upTo st' bad g (k r.1) r.2
  | .coin d k, s => d.E fun b => upTo st' bad g (k b) s

theorem upTo_ask (st' : Step σ' Q A) (bad : σ' → Q → Prop) (g : α → Rat) (q : Q) (k : A → Prog Q A α) (s : σ') :
    upTo st' bad g (.ask q k) s = if bad s q then 1 else (st' s q).E fun r => upTo st' bad g (k r.1) r.2 := rfl

theorem upTo_nonneg (st' : Step σ' Q A) (bad : σ' → Q → Prop) {g : α → Rat} (hg : Test g) (T : Prog Q A α) (s : σ') :
    0 ≤ upTo st' bad g T s := by
  induction T generalizing s with
  | ret x => exact (hg x).1
  | ask q k ih =>
    unfold upTo; split
    · decide
    · exact E_nonneg _ fun r => ih r.1 r.2
  | coin d k ih => exact E_nonneg _ fun b => ih b s

theorem run_le_upTo {st : Step σ Q A} {st' : Step σ' Q A} {bad : σ' → Q → Prop} (Rel : σ → σ' → Prop)
    (hstep : ∀ s s' q, Rel s s' → ¬ bad s' q → ∀ (f : A × σ → Rat) (f' : A × σ' → Rat),
      (∀ a t t', Rel t t' → f (a, t) ≤ f' (a, t')) → (∀ r, 0 ≤ f' r) → (st s q).E f ≤ (st' s' q).E f')
    {g : α → Rat} (hg : Test g) (T : Prog Q A α) (s : σ) (s' : σ') (h : Rel s s') :
    (T.run st s).E (fun r => g r.1) ≤ upTo st' bad g T s' := by
  induction T generalizing s s' with
  | ret x => simp [run, upTo]
  | ask q k ih =>
    unfold upTo; split
    · exact E_test_le_one _ fun r => hg r.1
    · next hb =>
      simp only [run, E_bind]
      exact hstep s s' q h hb _ _ (fun a t t' ht => ih a t t' ht) fun r => upTo_nonneg _ _ hg _ _
  | coin d k ih =>
    simp only [run, E_bind, upTo]
    exact E_mono _ fun b => ih b s s' h

theorem upTo_mean {st' : Step σ' Q A} (d : Dist Ω) (bad : σ' → Q → Ω → Prop) (Φ : σ' → Rat) (h0 : ∀ s, 0 ≤ Φ s)
    (hΦ : ∀ s q, d.Pr (fun ω => decide (bad s q ω)) ≤ Φ s ∧
      ∀ r, (st' s q).Supp r → d.Pr (fun ω => decide (bad s q ω)) + Φ r.2 ≤ Φ s)
    {g : α → Rat} (hg : Test g) (T : Prog Q A α) (s : σ') :
    d.E (fun ω => upTo st' (fun s q => bad s q ω) g T s) ≤ (T.run st' s).E (fun r => g r.1) + Φ s := by
  induction T generalizing s with
  | ret x =>
    have := d.E_le_const (f := fun _ => g x) (hg x).1 fun _ _ => Rat.le_refl
    have := h0 s
    simp only [run, upTo, E_pure]; grind
  | ask q k ih =>
    have h1 : d.E (fun ω => upTo st' (fun s q => bad s q ω) g (.ask q k) s) ≤
        d.E (fun ω => ind (decide (bad s q ω)) + (st' s q).E fun r => upTo st' (fun s q => bad s q ω) g (k r.1) r.2) := by
      refine E_mono _ fun ω => ?_
      have := E_nonneg (st' s q) fun r => upTo_nonneg st' (fun s q => bad s q ω) hg (k r.1) r.2
      rw [upTo_ask]
      by_cases hb : bad s q ω <;> simp [hb] <;> grind
    rw [E_add, E_comm] at h1
    have h2 : (st' s q).E (fun r => d.E fun ω => upTo st' (fun s q => bad s q ω) g (k r.1) r.2) ≤
        (st' s q).E (fun r => ((k r.1).run st' r.2).E (fun r => g r.1) + Φ r.2) := E_mono _ fun r => ih r.1 r.2
    rw [E_add] at h2
    have h3 : (st' s q).E (fun r => Φ r.2) ≤ Φ s - d.Pr (fun ω => decide (bad s q ω)) :=
      E_le_const _ (by have := (hΦ s q).1; grind) fun r hr => by have := (hΦ s q).2 r hr; grind
    simp only [run, E_bind]
    unfold Pr at h3; grind
  | coin e k ih =>
    simp only [run, E_bind, upTo]
    rw [E_comm]
    have h2 := E_mono e fun b => ih b s
    rw [E_add] at h2
    have := e.E_le_const (f := fun _ => Φ s) (h0 s) fun _ _ => Rat.le_refl
    grind

variable {H B C : Type}
theorem le_until_bad {R I : Res H B A C} (d : Dist Ω) (Rel : Ω → R.σ → I.σ → Prop) (bad : I.σ → A → Ω → Prop)
    (Φ : I.σ → Rat) {δ : Rat} (hδ : 0 ≤ δ) (h0 : ∀ s, 0 ≤ Φ s)
    (init : ∀ (f : R.σ → Rat) (f' : Ω → I.σ → Rat), (∀ ω s s', Rel ω s s' → f s ≤ f' ω s') →
      R.init.E f ≤ I.init.E fun s' => d.E fun ω => f' ω s')
    (initΦ : ∀ s, I.init.Supp s → Φ s ≤ δ)
    (hon : ∀ ω s s' q, Rel ω s s' → ∀ (f : B × R.σ → Rat) (f' : B × I.σ → Rat),
      (∀ a t t', Rel ω t t' → f (a, t) ≤ f' (a, t')) → (∀ r, 0 ≤ f' r) → (R.hon s q).E f ≤ (I.hon s' q).E f')
    (adv : ∀ ω s s' q, Rel ω s s' → ¬ bad s' q ω → ∀ (f : C × R.σ → Rat) (f' : C × I.σ → Rat),
      (∀ a t t', Rel ω t t' → f (a, t) ≤ f' (a, t')) → (∀ r, 0 ≤ f' r) → (R.adv s q).E f ≤ (I.adv s' q).E f')
    (honΦ : ∀ s q r, (I.hon s q).Supp r → Φ r.2 ≤ Φ s)
    (advΦ : ∀ s q, d.Pr (fun ω => decide (bad s q ω)) ≤ Φ s ∧
      ∀ r, (I.adv s q).Supp r → d.Pr (fun ω => decide (bad s q ω)) + Φ r.2 ≤ Φ s) : Le δ R I := by
  intro α T g hg
  let bad' : I.σ → H ⊕ A → Ω → Prop := fun s q ω => match q with | .inl _ => False | .inr a => bad s a ω
  have hz : ∀ p : Ω → Bool, (∀ ω, p ω = false) → d.Pr p = 0 := fun p h => by simp [Pr, E_zero, h]
  simp only [out, E_map, E_bind]
  refine Rat.le_trans (init _ (fun ω s' => upTo I.sys.step (fun s q => bad' s q ω) g T s') fun ω s s' h =>
    run_le_upTo (st := R.sys.step) (Rel ω) (fun s s' q h hb f f' hf h0' => ?_) hg T s s' h) ?_
  · cases q with
    | inl q => simp only [E_map]; exact hon ω s s' q h _ _ (fun a t t' ht => hf _ t t' ht) fun r => h0' _
    | inr q => simp only [E_map]; exact adv ω s s' q h hb _ _ (fun a t t' ht => hf _ t t' ht) fun r => h0' _
  · have h1 := E_mono I.init fun s' => upTo_mean (st' := I.sys.step) d bad' Φ h0 (fun s q => by
      cases q with
      | inl q =>
        refine ⟨by rw [hz _ fun _ => by simp [bad']]; exact h0 s, fun r hr => ?_⟩
        obtain ⟨x, hx, rfl⟩ := supp_map hr
        have := honΦ s q x hx
        rw [hz _ fun _ => by simp [bad']]; grind
      | inr q =>
        refine ⟨(advΦ s q).1, fun r hr => ?_⟩
        obtain ⟨x, hx, rfl⟩ := supp_map hr
        exact (advΦ s q).2 x hx) hg T s'
    rw [E_add] at h1
    have := E_le_const I.init hδ initΦ
    grind

end Comp.Mac
