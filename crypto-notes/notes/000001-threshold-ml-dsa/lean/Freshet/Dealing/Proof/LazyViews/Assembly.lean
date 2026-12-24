import Freshet.Dealing.Proof.LazyViews.Steps
import Freshet.Dealing.Proof.LazyViews.Trace
/-! # The lazy game is forged at most as often as the views game under the first layer, but for the bad event

A forgery with an honest vouch has its vouch from some session, or ends in a bad state, which shows the bad event. The
identity keys are made with equal calls of `H` from related empty states, the adversary's run is
coupled move by move until the lazy state is bad, and the tests at a good end pass in the views game. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {α : Type}

/-- The joint state at the start. -/
def Joint.start (G : Setting) : Joint G := ⟨.empty, fun _ => none, .empty, .empty, fun _ => none⟩
theorem own_start (κ : Fin G.U) : Own κ (Joint.start G) := by
  refine ⟨⟨fun _ h => absurd rfl h, fun _ _ _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ _ h => ?_,
      fun _ _ h => absurd rfl h⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ h => ?_, fun _ _ h => absurd rfl h⟩,
    fun _ h => ?_, fun _ _ => ⟨rfl, fun _ _ h => absurd rfl h⟩, fun _ h => ?_, fun _ h => ?_,
    fun _ _ _ => rfl, fun _ _ _ h => absurd rfl h, fun ⟨_, h⟩ => ?_,
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, ⟨fun h => ?_, fun _ _ h => ?_⟩⟩
  all_goals first | exact absurd h (by simp [Joint.start, LState.empty, State.empty, Process.empty, Sim.empty, marksOf])
theorem rel_start (κ : Fin G.U) : Rel κ (Joint.start G) := by
  refine ⟨⟨⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩,
    ⟨rfl, rfl, rfl, fun _ _ => .refl _⟩, fun τ _ => own_start τ,
    ⟨fun _ h => absurd rfl h, fun _ _ _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ _ h => ?_,
      fun _ _ h => absurd rfl h⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ h => ?_, fun _ _ h => absurd rfl h⟩,
    fun _ h => ?_, fun _ _ => ⟨rfl, fun _ _ h => absurd rfl h⟩, fun _ h => ?_, fun _ h => ?_,
    fun _ _ _ => rfl, fun _ _ _ h => absurd rfl h, fun ⟨_, h⟩ => ?_,
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩⟩, ⟨fun h => ?_, fun _ _ h => ?_⟩⟩
  all_goals first | exact absurd h (by simp [Joint.start, LState.empty, State.empty, Process.empty, Sim.empty, marksOf])

/-- A program on `H` alone, as the lazy game and the reduction run it. -/
theorem lRun_hash (p : P α) (st : LState G) :
    lRun (p.via fun x => read (.h x)) st = (·, st) <$> p.via fun x => (read (.h x) : O G Out) := by
  unfold lRun
  rw [serve_via, ← serve_still]
  congr 1; funext x st
  simp only [read, serve_call, StateT.run, lRead]
  exact if_neg id
theorem runO_hash (p : P α) (sm : Sim G) :
    runO (p.via fun x => read (.h x)) sm = (·, sm) <$> p.via fun x => (vcall (.hash x) : VP G Out) := by
  unfold runO
  rw [serve_via, ← serve_still]
  congr 1
theorem calls_hash (p : P α) : (p.via fun x => (read (.h x) : O G Out)).Calls isCoins 0 := by
  induction p with
  | ret a => trivial
  | draw μ k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
/-- The identity keys. -/
theorem cpl_keys (hG : G.Valid) (κ : Fin G.U) (a : Rho × Mat) (p : P α) :
    Cpl (fun r r' => r.1 = r'.1 ∧ Rel κ ⟨.empty, r.2, .empty, r'.2.1, r'.2.2⟩)
      (lawWith roL (p.via fun x => (read (.h x) : O G Out)) fun _ => none)
      (lawWith (hV a) (p.via fun x => (vcall (.hash x) : VP G Out)) (.empty, fun _ => none)) := by
  have h := both_run (a := a) hG (rel_start κ).link (fun _ e => e) _ (calls_hash p)
  unfold Both runL runR at h
  simp only [StateT.run, lRun_hash, runO_hash, lawWith_map] at h
  exact (Coupled.of_map h).mono (fun r r' e => ⟨e.1, e.2.2.1.rel (rel_start κ) e.2.1⟩) le_rfl le_rfl

/-- A bad state shows the bad event. -/
theorem badL_of_bad {e : LEndingT G} (hs : e.s = e.last.s) (h : Bad e.last) : badL e := by
  rcases h with ⟨κ, l, d, hd, b, hb, hC, v, k, S, hS, hp⟩ | ⟨κ, i, b, op, op', d, h1, -, h2, h3⟩ | h
  · refine .inl ⟨κ, l, d, hs ▸ hd, b, hb, hC, v, k, fun ⟨p, hp'⟩ => hp ⟨p, fun j hj => ?_⟩⟩
    have := hp' j (by rw [hs]; exact mem_echoers.2 ⟨(hS j hj).1, (hS j hj).2.1⟩)
    rwa [hs] at this
  · exact .inr (.inl ⟨_, op, op', d, h1, h2, h3⟩)
  · exact .inr (.inr h)

theorem lazy_true {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) (T : Tab V) :
    lazy ν p T True = mean (lawWith (ro ν) p T) fun r => ind r.1 := by
  rw [lazy_eq_lawWith, ← mean_ind_true, mean_map]; rfl
/-- The test of the lazy run's end, from the state after the adversary's last move. -/
def endL (a : Rho × Mat) (pub : Keys G) (E : LEndingT G → Prop) (r : Forgery G × (LState G × Trace G) × TabL G) : ℝ≥0∞ :=
  mean (lawWith roL (passes a pub r.1) r.2.2) fun o => ind (E ⟨⟨a, pub, r.1, o.1, r.2.1.1.s⟩, r.2.1.2, r.2.1.1⟩)
/-- The test of the views game's end. -/
def endV (a : Rho × Mat) (r : Forgery G × Sim G × World G) : ℝ≥0∞ :=
  mean (lawWith roV (Views.valid a r.2.2.1 (forgeryOf a r.2.1.l.s r.1)) r.2.2.2)
    fun o => ind (o.1 ∧ Views.fewFinal r.2.2.1 (forgeryOf a r.2.1.l.s r.1).M)
theorem lazyChanceT_eq (𝒜 : Adversary G) (E : LEndingT G → Prop) : lazyChanceT 𝒜 E =
    (mean (unif (Rho × Mat)) fun a =>
      mean (lawWith roL ((each G.N fun _ => G.Γ.keygen).via fun x => (read (.h x) : O G Out)) fun _ => none) fun k =>
        mean (lawWith (under roL (lHostT a fun i => (k.1 i).2)) (𝒜 (a, fun i => (k.1 i).1)) ((.empty, []), k.2))
          (endL a (fun i => (k.1 i).1) E)).toReal := by
  unfold lazyChanceT
  rw [lazy_true, mean_lawWith_map, mean_lawWith_sample_seq]
  congr 2; funext a
  unfold lPlayT
  rw [mean_lawWith_seq, via_each]
  congr 1; funext k
  rw [mean_lawWith_seq, mean_lawWith_serve]
  congr 1; funext r
  simp only [mean_lawWith_seq, mean_lawWith_pure, endL]
theorem viewsChance_eq (𝒜 : Adversary G) : bareChance (playing 𝒜) =
    (mean (unif (Rho × Mat)) fun a =>
      mean (lawWith (hV a) ((each G.N fun _ => G.Γ.keygen).via fun x => (vcall (.hash x) : VP G Out))
          (.empty, fun _ => none)) fun k =>
        mean (lawWith (under (hV a) (simHost a fun i => (k.1 i).2)) (𝒜 (a, fun i => (k.1 i).1)) (.empty, k.2))
          (endV a)).toReal := by
  unfold bareChance bareGame
  rw [lazy_true, mean_lawWith_sample_seq]
  congr 2; funext a
  rw [mean_lawWith_seq, mean_lawWith_serve]
  unfold playing
  rw [mean_lawWith_seq, via_each]
  congr 1; funext k
  rw [mean_lawWith_seq, mean_lawWith_serve]
  congr 1; funext r
  simp only [mean_lawWith_seq, mean_lawWith_pure, endV]

/-- **Until bad, on good ends.** A test that is 0 at bad ends of the left run is at most the test of the right run. -/
theorem run_good {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {Rl : σ → τ → Prop} {Bd : σ → Prop}
    (step : ∀ x s t, Rl s t → ¬ Bd s →
      Cpl (fun (r : R x × σ) (r' : R x × τ) => Bd r.2 ∨ (r.1 = r'.1 ∧ Rl r.2 r'.2)) (h x s) (h' x t))
    (stays : ∀ x s, Bd s → ∀ r ∈ (h x s).support, Bd r.2) {F : α × σ → ℝ≥0∞} {F' : α × τ → ℝ≥0∞} (h1 : ∀ r, F r ≤ 1)
    (h0 : ∀ r, Bd r.2 → F r = 0) (hF : ∀ y s t, Rl s t → F (y, s) ≤ F' (y, t)) (p : Prog Q R α) (s : σ) (t : τ)
    (hst : Rl s t) : mean (lawWith h p s) F ≤ mean (lawWith h' p t) F' := by
  have bad : ∀ (p : Prog Q R α) s, Bd s → mean (lawWith h p s) F ≤ 0 := fun p s hs =>
    mean_le _ fun r hr => (h0 r (lawWith_inv (Inv := Bd) stays p hs r hr)).le
  induction p generalizing s t with
  | ret y => simpa only [lawWith, mean_pure] using hF y s t hst
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono l fun b _ => ih b s t hst
  | ask x k ih =>
    by_cases hb : Bd s
    · exact (bad _ s hb).trans zero_le
    simp only [lawWith, mean_bind]
    have := step x s t hst hb (fun r => mean (lawWith h (k r.1) r.2) F) (fun r => mean (lawWith h' (k r.1) r.2) F')
      (fun r => mean_le_one _ h1) fun r r' e => by
        rcases e with e | ⟨e1, e2⟩
        · exact (bad _ _ e).trans zero_le
        · rw [← e1]; exact ih r.1 r.2 r'.2 e2
    rwa [one_mul, add_zero] at this

/-- The test of a forgery with an honest vouch from some session, at an end that is not bad. -/
def endIn (a : Rho × Mat) (pub : Keys G) (r : Forgery G × (LState G × Trace G) × TabL G) : ℝ≥0∞ :=
  if Bad r.2.1.1 then 0 else endL a pub (fun e => e.toEnding.Forged ∧ ∃ κ, Serves a e.s e.F κ) r
theorem endL_le_one (a : Rho × Mat) (pub : Keys G) (E : LEndingT G → Prop) (r) : endL a pub E r ≤ 1 :=
  mean_le_one _ fun _ => ind_le_one _
theorem endIn_le_one (a : Rho × Mat) (pub : Keys G) (r) : endIn a pub r ≤ 1 := by
  unfold endIn; split_ifs; exacts [zero_le, endL_le_one _ _ _ _]
theorem endIn_empty [IsEmpty (Fin G.U)] (a : Rho × Mat) (pub : Keys G) (r) : endIn a pub r ≤ 0 := by
  unfold endIn; split_ifs
  · exact le_rfl
  · exact mean_le _ fun _ _ => (ind_neg fun ⟨_, κ, _⟩ => isEmptyElim κ).le
/-- At the end, a forgery with an honest vouch comes from some session, or the bad event holds. -/
theorem endL_split (a : Rho × Mat) (pub : Keys G) (r : Forgery G × (LState G × Trace G) × TabL G)
    (h : Sourced a r.2.1.1.s) : endL a pub (fun e => e.toEnding.Forged ∧ e.toEnding.Vouched) r ≤
      endIn a pub r + endL a pub badL r := by
  by_cases hb : Bad r.2.1.1
  · exact ((endL_le_one _ _ _ _).trans (le_mean _ fun o _ => (ind_pos (badL_of_bad rfl hb)).ge)).trans le_add_self
  · refine le_trans ?_ le_self_add
    simp only [endIn, if_neg hb, endL]
    refine mean_mono _ fun o _ => ind_mono fun ⟨h1, n, h2, h3⟩ => ?_
    obtain ⟨κ, v⟩ := h _ _ h3
    exact ⟨h1, κ, n, h2, v⟩
theorem mem_under {a : Rho × Mat} {sk : Party G → G.Γ.SK} {x : Move G} {s : (LState G × Trace G) × TabL G}
    {P : LState G → Prop} (h : Leaves (fun r => P r.2) (lHost a sk x s.1.1)) :
    ∀ r ∈ (under roL (lHostT a sk) x s).support, P r.2.1.1 := by
  intro r hr
  unfold under lHostT at hr
  rw [lawWith_map, PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨u, hu, rfl⟩ := hr
  exact lawWith_leaves h _ u hu

/-- **The steps give the claim.** -/
theorem lazyToViews_of (moves : ∀ G : Setting, G.Fit → ∀ x : Move G, MoveStep x) (stays : ∀ G : Setting, Stays G)
    (sources : ∀ G : Setting, Sources G) (finish : ∀ G : Setting, G.Fit → Finish G) : LazyToViews := by
  intro G hG 𝒜
  rw [lazyChance_eq_traced, lazyChanceT_eq, lazyChanceT_eq, viewsChance_eq]
  have le1V : ∀ a r, endV (G := G) a r ≤ 1 := fun _ _ => mean_le_one _ fun _ => ind_le_one _
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ (le1V _))
    (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ (endL_le_one _ _ _)) ?_
  rw [← mean_add]
  refine mean_mono _ fun a _ => ?_
  have run : ∀ (κ : Fin G.U) (k : Fin G.N → G.Γ.PK × G.Γ.SK) (TL : TabL G) (w : World G),
      Rel κ ⟨.empty, TL, .empty, w.1, w.2⟩ →
      mean (lawWith (under roL (lHostT a fun i => (k i).2)) (𝒜 (a, fun i => (k i).1)) ((.empty, []), TL))
          (endIn a fun i => (k i).1) ≤
        mean (lawWith (under (hV a) (simHost a fun i => (k i).2)) (𝒜 (a, fun i => (k i).1)) (.empty, w)) (endV a) := by
    intro κ k TL w h0
    refine run_good
      (Rl := fun (s : (LState G × Trace G) × TabL G) (t : Sim G × World G) => Rel κ ⟨s.1.1, s.2, t.1, t.2.1, t.2.2⟩)
      (Bd := fun s => Bad s.1.1) (fun x s t r hb => ?_) (fun x s hb => mem_under (stays G a _ x s.1.1 hb))
      (endIn_le_one _ _) (fun r hb => if_pos hb) (fun F s t r => ?_) _ _ _ h0
    · have := moves G hG x κ a (fun i => (k i).2) ⟨s.1.1, s.2, t.1, t.2.1, t.2.2⟩ r hb
      unfold under lHostT
      rw [lawWith_map, PMF.map_comp]
      exact Coupled.map this
    · unfold endIn
      split_ifs
      · exact zero_le
      have same : ∀ τ, Serves a s.1.1.s F τ ↔ Serves a t.1.l.s F τ := fun τ => by
        have e : ∀ l, (s.1.1.s.proc τ l).keys = (t.1.l.s.proc τ l).keys := fun l => (r.link.same.proc τ l).keys
        simp only [Serves, e]
      rcases hs : served a t.1.l.s F with _ | τ
      · exact (mean_le _ fun o _ => (ind_neg fun ⟨_, τ, e⟩ =>
          List.find?_eq_none.1 hs τ (List.mem_finRange τ) (decide_eq_true ((same τ).1 e))).le).trans zero_le
      · have hτ : Serves a t.1.l.s F τ :=
          of_decide_eq_true (List.find?_some (p := fun κ => decide (Serves a t.1.l.s F κ)) hs)
        refine le_trans (mean_mono _ fun o _ => ind_mono fun e => ⟨e.1, (same _).2 hτ⟩)
          ((finish G hG τ a (fun i => (k i).1) F _ (r.centre _)).trans_eq ?_)
        simp only [endV, forgeryOf, hs, Option.elim_some]
        rfl
  refine le_trans (mean_mono _ fun k _ => mean_mono _ fun r hr => endL_split a _ r ?_) ?_
  · exact lawWith_inv (Inv := fun s : (LState G × Trace G) × TabL G => Sourced a s.1.1.s)
      (fun x s hs => mem_under (P := fun L => Sourced a L.s) (sources G a _ x s.1.1 hs)) _ (fun _ _ e => by cases e) r hr
  · simp only [mean_add]
    refine add_le_add ?_ le_rfl
    rcases isEmpty_or_nonempty (Fin G.U) with _ | ⟨⟨κ⟩⟩
    · exact (mean_le _ fun _ _ => mean_le _ fun r _ => endIn_empty a _ r).trans zero_le
    have h := cpl_keys hG.1 κ a (each G.N fun _ => G.Γ.keygen) _
      (fun k => mean (lawWith (under (hV a) (simHost a fun i => (k.1 i).2)) (𝒜 (a, fun i => (k.1 i).1)) (.empty, k.2))
        (endV a))
      (fun k => mean_le_one (lawWith (under roL (lHostT a fun i => (k.1 i).2)) (𝒜 (a, fun i => (k.1 i).1))
        ((.empty, []), k.2)) (endIn_le_one a fun i => (k.1 i).1)) fun k k' e => by
        rw [← e.1]; exact run κ k.1 k.2 k'.2 e.2
    rwa [one_mul, add_zero] at h
end Freshet.Dealing.LazyViews
