import ExactSeeds.Robust.Proof.ProgressServe
import ExactSeeds.Robust.Proof.ProgressLink
import ExactSeeds.Robust.Proof.ProgressRare
import ExactSeeds.Robust.Proof.ProgressTurned
import ExactSeeds.Robust.Proof.TopJoin
/-! Progress: the parts joined. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open scoped ENNReal

theorem ofReal_slack {Γ : Profile} (G : Engine Γ) (n : Counts) (Q : ℕ) : ENNReal.ofReal (G.slack n Q) = .ofReal (G.bound n) +
    ((Q : ℝ≥0∞) * ∑ c, 29 / (Fintype.card (G.K c) : ℝ≥0∞) + 5 * (Q : ℝ≥0∞) ^ 2 / Fintype.card G.Dg) := by
  have d : (0 : ℝ) < Fintype.card G.Dg := by exact_mod_cast Fintype.card_pos
  have k (c) : (0 : ℝ) < Fintype.card (G.K c) := by exact_mod_cast Fintype.card_pos
  have := bound_nonneg G n
  rw [slack, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add this (by positivity), add_assoc,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ENNReal.ofReal_div_of_pos d,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  simp only [ENNReal.ofReal_div_of_pos (k _), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
theorem slack_nonneg {Γ : Profile} (G : Engine Γ) (n : Counts) (Q : ℕ) : 0 ≤ G.slack n Q := by
  have := bound_nonneg G n
  unfold slack
  positivity

/-- An event has the chance of an event `D` on trace and parties, but for the terms, if it implies `D` wherever all reports stand. -/
theorem event_le (acc : HopAccounts) (box : HopBox) (step : Proof.Steps) (X : Setup) (E : Rho → Mat) {known key next runs}
    {A : X.G.Cheaters X.ρ} {n : Counts} {h k : ℕ} (able : X.G.Able X.cap X.s next runs)
    (count : Engine.Counted (beside X.H E A (chair X.H E X.pk known key next runs)) n h k) (P : Ends X.ρ (List X.G.Report) → Prop)
    (D : Trace X → Real X → Prop) {p : ℝ≥0∞} (hD : ∀ μ, mean (lawWith (ro X.G.uniform)
      ((traced X (planner X E A known key next runs)).serve (real X μ) (realStart X)) fun _ => none) (fun r => ind (D r.1.1.2 r.1.2)) ≤ p)
    (imp : ∀ μ drawn T calm l m (w : Desk ⟨X, E, μ, known, key, drawn, T, calm, able.most, able.serves⟩), l.length = runs →
      Stood (Y := ⟨X, E, μ, known, key, drawn, T, calm, able.most, able.serves⟩) next l m w → Base m w → w.L.Sure w.st.given w.st.values →
      P (l, w.st.signed, w.st.given, w.st.values) → D w.L (w.m, w.st, w.tl)) :
    ((World.plain X.H E).env.law (X.G.onPoints X.ρ _ X.cap X.a X.s (beside X.H E A (chair X.H E X.pk known key next runs)))).toOuterMeasure
      {y | P y} ≤ p + .ofReal (X.G.slack n (h + k * (X.Γ.N + X.G.depth + 4) : ℕ)) := by
  rw [← planner_forget X E A known key next runs] at count ⊢
  obtain ⟨hn, hh, hk⟩ := count
  have hn' : n.Bound (W := .plain X.H E) (traced X (planner X E A known key next runs)) := ⟨hn.1.of_map, hn.2.of_map, hn.3.of_map,
    hn.4.of_map, hn.5.of_map, hn.6.of_map, hn.7.of_map, hn.8.of_map, hn.9.of_map, hn.10.of_map⟩
  have sure := (mean_onPoints X E _ _).ge.trans (sure_rare acc box step X E _ n hn' able.short.1 able.short.2)
  rw [← mean_ind, ofReal_slack, add_left_comm]
  refine (mean_onPoints X E _ _).le.trans (le_trans ?_ (add_le_add sure le_rfl))
  rw [← mean_add_const]
  refine mean_mono _ fun μ _ => le_trans ?_ (add_le_add le_rfl (add_le_add (hD μ) (calm_rare X μ known (planner X E A known key next runs) h k
    (hh.of_map.of_le fun x => by rcases x with (_ | _) | _ <;> exact id) hk.of_map)))
  rw [← mean_add, ← mean_add]
  erw [serve_map, mean_lawWith_map]
  refine mean_mono _ fun r hr => le_trans (ind_mono fun bad => ?_) ((ind_or_le _ _).trans (add_le_add le_rfl (ind_or_le _ _)))
  by_contra no
  simp only [not_or, not_not] at no
  obtain ⟨sure, no, calm⟩ := no
  obtain ⟨⟨⟨l, L⟩, m, st, tl⟩, T⟩ := r
  let Y : Scene := ⟨X, E, μ, known, key, L.drawn, T, calm, able.most, able.serves⟩
  obtain ⟨y, w₀, m', fix, run⟩ := link Y A next runs (l := l) (w := ⟨m, st, tl, L⟩) hr rfl
  obtain ⟨R, count⟩ := fix_rest fix
  obtain ⟨R', stood, len⟩ := serving_spec (Y := Y) able.jobs run R (by rw [count]; simpa using able.room)
    ⟨rfl, by rw [fix.2.1]; exact nofun, fun _ p => nomatch p⟩
  exact no (imp μ _ T calm l m' ⟨m, st, tl, L⟩ (by simpa using len) stood R'.base sure bad)

theorem progress_of (acc : HopAccounts) (box : HopBox) (step : Proof.Steps) : Robust.Progress := by
  intro H E Γ G ρ cap a s known key next runs A n h k B able count
  have := event_le acc box step ⟨H, Γ, G, ρ, cap, a, s, able.fits⟩ E able count (fun y => ¬ (y.1.length = runs ∧ ∀ i (p : i < y.1.length),
    y.1[i].req.O = (next (y.1.take i)).O ∧ y.1[i].req.msg = (next (y.1.take i)).msg ∧ y.1[i].Fair H a s y.2.2.1 y.2.2.2)) (fun _ _ => False)
    (p := 0) (fun μ => by simp) fun μ _ T calm l m w len stood b sure bad => bad ⟨len, fun i p =>
      ⟨(stood.each i p).1, (stood.each i p).2.1, (stood.each i p).2.2.1.fair b sure able.short.1 able.short.2⟩⟩
  rw [zero_add] at this
  have e := ENNReal.toReal_le_of_le_ofReal (slack_nonneg G n _) this
  push_cast at e
  exact e
theorem refusals_of (acc : HopAccounts) (box : HopBox) (step : Proof.Steps) : Refusals := by
  intro H E Γ G ρ cap a s known key next runs A n h k B able count p i hp
  let X : Setup := ⟨H, Γ, G, ρ, cap, a, s, able.fits⟩
  have nonneg : 0 ≤ p := ENNReal.toReal_nonneg.trans (hp [])
  have := event_le acc box step X E able count (fun y => ∃ x ∈ y.1[i]?, x.fate matches .refused)
    (fun L s => Missed (2 * i) (Set.range fun l => (next l).msg) L s.1 s.2.1.values) (p := .ofReal p)
    (fun μ => missed_rare X μ (planner X E A known key next runs) (2 * i) (Set.range fun l => (next l).msg) (.ofReal p) fun _ hm => by
      obtain ⟨l, rfl⟩ := hm
      exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) nonneg).2 (hp l))
    fun μ _ T calm l m w len stood b sure bad => by
      obtain ⟨x, hx, f⟩ := bad
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hx
      obtain ⟨-, msg, filed, att, d, q, look⟩ := stood.each i lt
      have fair := (filed.fair b sure able.short.1 able.short.2).2
      obtain ⟨c, -, e, parts⟩ := filed.attempts
      obtain rfl : c = 2 * i := by simpa [att] using e.symm
      refine ⟨d, b.reqs ▸ q, _, ⟨_, msg.symm⟩, look, ?_⟩
      generalize l[i].fate = z at f fair
      cases z <;> simp at f
      rw [Request.name, att] at fair
      simpa only [List.getD_cons_zero, Held.nonce, parts, Turned, stock] using fair
  rw [← ENNReal.ofReal_add nonneg (slack_nonneg G n _)] at this
  have e := ENNReal.toReal_le_of_le_ofReal (add_nonneg nonneg (slack_nonneg G n _)) this
  push_cast at e
  exact e
end ExactSeeds.Robust.Proof.Progress
