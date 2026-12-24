import LowerBounds.Resharing.Joined.Statement
import LowerBounds.Resharing.Proof.Sim
import LowerBounds.Resharing.Bytes.Proof.Hidden
/-! # The copy runs the same program as the true system -/
noncomputable section
namespace LowerBounds.Resharing.Joined
open Classical Common Common.Ladder Common.Ladder.Sim Bytes
open scoped ENNReal
variable {Z : Type} {V : Z → Type} {f N : ℕ} {Old Data State Pub : Type}

variable (R : Steps V f (sorts N Old Data State Pub)) (pub : Pub)

theorem events_eq (A : Party N Old → Prop) (φ : Party N Old → Msg (sorts N Old Data State Pub) → Bool) :
    ∀ (ord : List (Ev (sorts N Old Data State Pub))) (c c' : Cfg (sorts N Old Data State Pub)),
      (∀ p pick oks, .act p pick oks ∈ ord → A p ∧ ∀ x : Msg _, pick x.src x.sent = true → φ p x = true) →
      (∀ q, A q → c.host q = c'.host q) → (∀ q, A q → (c.queue q).filter (φ q) = (c'.queue q).filter (φ q)) →
      c.board = c'.board → c.clock = c'.clock → c.out = c'.out → events R pub ord c = events R pub ord c'
  | [], _, _, _, _, _, _, _, ho => congrArg pure ho
  | e :: es, c, c', ho, hh, hq, hb, hc, hout => by
    have ho' := fun p pick oks h => ho p pick oks (List.mem_cons_of_mem _ h)
    cases e with
    | tick =>
      simp only [events, event, pure_bind]
      exact events_eq A φ es _ _ ho' hh hq hb (congrArg (· + 1) hc) hout
    | act p pick oks =>
      obtain ⟨hp, hφ⟩ := ho p pick oks List.mem_cons_self
      have hin : (c.queue p).filter (fun m => pick m.src m.sent) = (c'.queue p).filter fun m => pick m.src m.sent := by
        rw [filter_of_filter hφ, hq p hp, ← filter_of_filter hφ]
      simp only [events, event, bind_assoc, pure_bind, hh p hp, hin, hb, hc]
      refine congrArg _ (funext fun r => ?_)
      have ag := apply_agree (fun _ _ _ => r) pub (fun _ _ _ _ => ([], ())) _ ((), ()) A φ (fun _ _ => rfl)
        { c with minted := fun _ => [] } { c' with minted := fun _ => [] } ⟨hh, hq, fun _ _ => rfl, hb, rfl, hc, hout⟩
        (.act p pick oks) fun p' pick' oks' h => by cases h; exact ⟨hp, hφ⟩
      exact events_eq A φ es _ _ ho' ag.host ag.queue ag.board ag.clock ag.out

theorem late_leaves {Lt : Finset (Fin N)} {sch : Schedule (sorts N Old Data State Pub)} (hL : KeepsLate Lt sch)
    (s : Fin N → State) : ∀ (d : ℕ) (c : Cfg (sorts N Old Data State Pub)), (∀ i ∈ Lt, c.host (.new i) = s i) →
      Leaves (fun c' => ∀ i ∈ Lt, c'.host (.new i) = s i) (scheduled R pub sch d c)
  | 0, _, h => h
  | d + 1, c, h => by
    refine leaves_bind (P := fun c' => ∀ i ∈ Lt, c'.host (.new i) = s i) ?_ (late_leaves hL s d)
    have hl := hL c
    generalize sch.at c = e at hl
    cases e with
    | tick => exact h
    | act p pick oks =>
      exact leaves_bind (leaves_true _) fun r _ i hi =>
        (apply_other _ pub _ _ c _ _ (hl i hi)).1.trans (h i hi)

/-- Under the premises, the honest run on the copy succeeds with chance at least `p - δ`. -/
theorem played_le {ν : (z : Z) → PMF (V z)} {X : System V f N Old Data State Pub} {sch ord} {Lt F : Finset (Fin N)}
    {κ : PMF (OwnKeys f)} {L : ℕ} {m : Common.Bytes} {p δ : ℝ} (h : X.Premises ν sch ord Lt F κ L m p δ) :
    p - δ ≤ (World.romWith ν).env.Pr (Bytes.honest ν κ L (X.played sch ord (Lt ∪ F)ᶜ) m) := by
  obtain ⟨hord, h1, hL, h2, h3a, h3b⟩ := h
  let W := World.romWith ν
  have same : Bytes.honest ν κ L (X.played sch ord (Lt ∪ F)ᶜ) m = Prod.snd <$> X.honest ν sch ord κ L m := by
    simp only [Bytes.honest, System.honest, System.played, map_bind, map_pure, via_map, bind_map_left]
    refine congrArg _ (funext fun k => via_bind_congr (leaves_and (h3a (shown k))
      (P' := fun x => (∀ i ∈ Lt, x.2.2.host (.new i) = X.init (.new i)) ∧ x.2.2.out = none) ?_) _ fun x hx => ?_)
    · exact leaves_bind (h3b _) fun a ha => leaves_bind (late_leaves X.steps a.2.1 hL _ _ _ fun i hi => (ha i hi).1) fun c hc => ⟨hc, rfl⟩
    have hZ : ∀ i, i ∉ F → i ∉ (Lt ∪ F)ᶜ → i ∈ Lt := by intro i h1 h2; simpa [h1] using h2
    rw [events_eq X.steps _ (fun q => ∃ i ∉ F, q = .new i) (Delivers ord) ord (X.copy (held (Lt ∪ F)ᶜ x.2)) x.2.2
      (fun p pick oks h => ⟨hord p pick oks h, fun y hy => decide_eq_true ⟨pick, oks, h, hy⟩⟩) ?_ ?_ rfl rfl hx.2.2.symm]
    · rfl
    · rintro q ⟨i, hi, rfl⟩
      by_cases h : i ∈ (Lt ∪ F)ᶜ
      · simp only [System.copy, held, dif_pos h]
      · simp only [System.copy, held, dif_neg h]; exact (hx.2.1 i (hZ i hi h)).symm
    · rintro q ⟨i, hi, rfl⟩
      by_cases h : i ∈ (Lt ∪ F)ᶜ
      · simp only [System.copy, held, dif_pos h]
      · simp only [System.copy, held, dif_neg h]; exact filter_from (hx.1 i (hZ i hi h))
  have split : W.env.Pr (Prod.fst <$> X.honest ν sch ord κ L m) ≤ W.env.Pr (Prod.snd <$> X.honest ν sch ord κ L m) +
      W.env.Pr ((fun r => r.1 ∧ ¬ r.2) <$> X.honest ν sch ord κ L m) := by
    simp only [W, pr_eq_run, run_map]
    refine toReal_le_add (mean_ne_top _ fun _ => ind_le_one _) (mean_ne_top _ fun _ => ind_le_one _) ?_
    rw [← run_add]
    exact run_mono _ fun r _ => (ind_mono fun h => by by_cases h' : r.1.2 <;> simp [h, h']).trans (ind_or_le _ _)
  rw [same]
  linarith

theorem claim_holds : Claim := by
  intro Z V ν f N Old Data State Pub X sch ord Lt F κ L qh₀ qs₀ qh qs m p δ hs hA hm hR h
  linarith [Bytes.claim_holds Z V ν f _ κ L qh₀ qs₀ qh qs _ m hs hA hR hm, played_le h]

theorem claimUnused_holds : ClaimUnused := by
  intro Z V ν f N Old Data State Pub X sch ord Lt F L qh₀ qh qs m p δ R hm hH hR h
  linarith [Bytes.claimHidden_holds Z V ν f _ L qh₀ qh qs R m hH hR hm, played_le h]

end LowerBounds.Resharing.Joined
