-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.GapTop`.
import MoulinHelped.Adaptive.Static.Proof.Fast.GapVoid
open Common.Hop MoulinMajority MoulinHelped.Adaptive.Brief
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Gap
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss
open MoulinHelped.Adaptive.Brief (Caller Box boxL boxR)
open scoped ENNReal
variable {G : Setup} {α : Type} {g : Oracles} {w w' : World G} {s : State G} {ds : List (Due G)} {p : Entries G} {γ : Shift G} {b b' : Brief.Box G}

theorem val_le_alive {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (Rel : σ → τ → Prop) (Dead : σ → Prop) (dead : ∀ p s, Dead s → Hop.val h fin p s = 0)
    (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t) (step : ∀ x s t F F', Rel s t → ¬ Dead s → (∀ r s', Dead s' → F (r, s') = 0) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → Hop.val h fin p s ≤ Hop.val h' fin' p t := by
  induction p with
  | ret a => intro s t r; rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => intro s t r; rw [val_draw, val_draw]; exact Up.mean_mono _ fun b _ => ih b s t r
  | ask x k ih =>
    intro s t r
    by_cases d : Dead s
    · rw [dead _ s d]; exact zero_le
    · rw [val_ask, val_ask]; exact step x s t _ _ r d (fun r s' d => dead _ s' d) fun r s' t' => ih r s' t'
theorem ge_of_eq_of_ge {a b c : ℝ≥0∞} (e : b = c) (h : a ≤ c) : a ≤ b := e ▸ h
theorem Tied.passed (J : Tied g w s ds p γ b b') (e : w'.committed = w.committed) : Tied g w' s ds p γ b b' := by
  have c : w'.crowds ds = w.crowds ds := by simp only [World.crowds, World.of, e]
  exact ⟨e ▸ J.rids, c ▸ J.due, c ▸ J.plain, c ▸ J.batch, J.tables, J.keys, J.extra⟩
theorem seen_less (W : Well w g s ds) (J : Tied g w s ds p γ b b') : (less s γ).seen = s.seen := by
  simp only [State.seen, less, List.map_map, Prod.mk.injEq, true_and]
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨C, hC, F⟩ := W.tidy.runs a ha
  simp only [comp, lower, Prod.mk.injEq, true_and]
  have e : C.no = a.own.1 := (W.tidy.crowds.2 _ C hC).1
  refine if_ctx_congr Iff.rfl (fun m => ?_) fun _ => rfl
  rw [← e, J.plain C (List.mem_of_getElem? hC) (by rw [← F.under.1.t]; revert m; cases a.transcript.task <;> simp), Pi.zero_apply, sub_zero]
theorem lookup_rids {β γ : Type} [BEq β] [LawfulBEq β] (a : β) {x y : List (β × γ)} (h : x.map (·.1) = y.map (·.1)) :
    (x.lookup a).isSome = (y.lookup a).isSome := Bool.eq_iff_iff.2 (by rw [mem_keys, mem_keys, h])
theorem adds_eq (aim : Aim G) {a κ} (h : ∃ n ∈ w.index a.transcript, n < G.maxRuns) (Φ : (Party G → OutputShares) → ℝ≥0∞) :
    avg (adds aim w a κ) Φ = avg (aim w a κ) fun o => avg (unif (Table G)) fun π => Φ (w.added a κ o π) := by
  rw [adds, if_pos h, Up.mean_bind]
  exact congrArg _ (funext fun o => (Up.mean_bind ..).trans (congrArg _ (funext fun π => Up.mean_pure ..)))

theorem lands_le {o o' : Flying G ⊕ State G} {Φ Φ' : (Response G × State G) × Brief.Box G → ℝ≥0∞}
    (well : ∀ ρ, ∀ r ∈ (landing g (fixedPad ρ) o).support, Well w g r.2 ds)
    (calm : o.getLeft? = none → o'.getLeft? = none ∧ ∃ r s' γ', landing g (fixedPad none) o = .pure (r, s') ∧
      landing g (fixedPad none) o' = .pure (r, less s' γ') ∧ Tied g w s' ds p γ' b b')
    (send : ∀ F, o.getLeft? = some F → let F' : Flying G := { F with a := lower γ F.a, s := less F.s γ }
      o'.getLeft? = some F' ∧ (∀ r, F'.heard r = ((F.heard r).1, less (F.heard r).2 γ)) ∧
      ∀ Ψ Ψ' : Option Vals × Brief.Box G → ℝ≥0∞, (∀ r e e', Tied g w (F.heard r).2 ds p γ e e' → Ψ (r, e) ≤ Ψ' (r, e')) →
        avg (boxL (.inr (F.call false)) b) Ψ ≤ avg (boxR (.inr (F'.call true)) b') Ψ')
    (rel : ∀ r s' γ' e e', Well w g s' ds → Tied g w s' ds p γ' e e' → Φ ((r, s'), e) ≤ Φ' ((r, less s' γ'), e')) :
    avg (lawWith boxL (lands false o) b) Φ ≤ avg (lawWith boxR (lands true o') b') Φ' := by
  cases o with
  | inr s₁ =>
    obtain ⟨e, r, s', γ', e1, e2, J⟩ := calm rfl
    cases o' with
    | inl _ => cases e
    | inr s₂ =>
      have m {x y : Response G × State G} (e : PMF.pure x = PMF.pure y) : x = y :=
        (PMF.mem_support_pure_iff ..).1 (e ▸ (PMF.mem_support_pure_iff ..).2 rfl)
      rw [lands_right, lands_right, Up.mean_pure, Up.mean_pure, m e1, m e2]
      exact rel _ _ _ _ _ (well none _ (e1 ▸ (PMF.mem_support_pure_iff ..).2 rfl)) J
  | inl F =>
    obtain ⟨e, hd, le⟩ := send F rfl
    cases o' with
    | inr _ => cases e
    | inl F' =>
      obtain rfl := Option.some.inj e
      rw [lands_left, lands_left, Up.mean_map, Up.mean_map]
      refine le _ _ fun r e e' J => ?_
      rw [hd]
      exact rel _ _ _ _ _ (well r _ (by rw [landing_fixedPad]; exact (PMF.mem_support_pure_iff ..).2 rfl)) J

theorem moves_of (parts : Parts) (fronts : Fronts) (firsts : Firsts) (kept : Kept') (calm : Calm) (entering : Entering)
    (sending : Sending) (firstly : Firstly) : Moves := by
  intro G α g pay A hG fair
  rw [worth_caller, worth_caller]
  refine val_le_alive (Linked g) Dead (val_dead _ (fun a y d => fair.void a _ d) (dead_stays parts _)) ?_ ?_ A _ _
    ⟨[], [], 0, rfl, (kept G g hG).1, ⟨rfl, nofun, nofun, nofun, ⟨rfl, rfl⟩, fun _ _ => iff_of_false nofun nofun, rfl⟩, rfl⟩
  · rintro a ⟨⟨w, s, _⟩, b⟩ ⟨_, b'⟩ ⟨ds, p, γ, rfl, W, J, rfl⟩
    exact (fair.seen a _ _ _ (seen_less W J)).ge
  rintro x ⟨⟨w, s, _⟩, b⟩ ⟨_, b'⟩ F F' ⟨ds, p, γ, rfl, W, J, rfl⟩ live dead rel
  dsimp only at W J
  obtain ⟨k1, k2, k3, k4⟩ := (kept G g hG).2 w s ds W
  have enter {w₁ : World G} {ds p γ e e' a κ I} (f : Response G → x.Reply) (R : Ready w₁ g s ds a κ I) (J : Tied g w₁ s ds p γ e e') :
      avg (entersAt g mute a κ I f (w₁, s, false)) (fun r => F (r.1, r.2, e)) ≤
        avg (entersAt g mute a κ I f ({ w₁ with committed := p }, less s γ, false)) fun r => F' (r.1, r.2, e') := by
    rw [entersAt, entersAt, Up.mean_map, Up.mean_map]
    exact entering G g w₁ s ds p γ e e' a κ I _ _ hG R J fun r s' γ' m J' =>
      rel _ _ _ ⟨ds, p, γ', rfl, ((kept G g hG).2 w₁ _ ds R.well).2.2.1 a κ I _ _ R _ m, J', rfl⟩
  rw [kernel_eq, kernel_eq, show (less s γ).takes = s.takes from rfl, (parts G).2 w _ x p, Up.mean_bind, Up.mean_bind, Up.mean_map]
  refine Up.mean_mono _ fun y hy => ?_
  have fr := (fronts G w s.takes x hG W.sane).2 y hy
  rw [restOn, restOn, Up.mean_map, Up.mean_map]
  cases y with
  | said r w₁ =>
    refine (ret_mean ..).trans_le (ge_of_eq_of_ge (ret_mean ..) ?_)
    exact rel r _ _ ⟨ds, p, γ, rfl, k1 w₁ fr.1 fr.2.1, J.passed fr.2.1.passed, rfl⟩
  | late y f =>
    simp only [MoveOutcome.put, rest, Bool.false_eq_true, if_false]
    rw [lawWith_map, lawWith_map, Up.mean_map, Up.mean_map]
    have rel' (r : y.Reply) (s' γ' e e') (W' : Well w g s' ds) (J' : Tied g w s' ds p γ' e e') :
      F (f r, (w, s', false), e) ≤ F' (f r, ({ w with committed := p }, less s' γ', false), e') := rel _ _ _ ⟨ds, p, γ', rfl, W', J', rfl⟩
    have c := calm G g w s ds p γ b b' y hG W J
    have well (ρ) := k4 y (fun _ => drawWideMask) _ (fits_fixedPad g ρ)
    have send := fun F => sending G g w s ds p γ b b' y F hG W J
    have quiet (e : flightOf g s y = none) : avg ((fixed g (State.answer mute y s)).map (·, b)) (fun r => F (f r.1.1, (w, r.1.2, false), r.2)) ≤
        avg ((fixed g (State.answer mute y (less s γ))).map (·, b')) fun r => F' (f r.1.1, ({ w with committed := p }, r.1.2, false), r.2) := by
      obtain ⟨-, r, s', γ', e1, e2, J'⟩ := c e
      rw [e1, e2, Up.mean_map, Up.mean_map, Up.mean_pure, Up.mean_pure]
      exact rel' _ _ _ _ _ (well none _ (e1 ▸ (PMF.mem_support_pure_iff ..).2 rfl)) J'
    cases y with
    | fastSign n ts msg v =>
      exact lands_le (fun ρ => brief_lands g _ _ s .. ▸ well ρ) (by rw [← brief_lands, ← brief_lands]; exact c) send rel'
    | fastNext n r v =>
      exact lands_le (fun ρ => onward_lands g _ _ s .. ▸ well ρ) (by rw [← onward_lands, ← onward_lands]; exact c) send rel'
    | _ => exact quiet rfl
  | pass w₁ a κ f =>
    obtain ⟨I, ps⟩ := fr
    have R := k2 w₁ a κ I ps
    have sane := ps.sane
    have look : (p.lookup I).isSome = (w.committed.lookup I).isSome := lookup_rids I J.rids
    have len : p.length = w₁.committed.length := by simpa [ps.grows.passed] using congrArg List.length J.rids
    simp only [MoveOutcome.put, rest, ps.run.2.2, Option.elim, look, ps.grows.passed, firstLaw_eq, enters_eq, Bool.false_eq_true, false_or,
      show World.Sound Task.plan { w₁ with committed := p } a.transcript = w₁.Sound Task.plan a.transcript from rfl]
    by_cases c : (w.committed.lookup I).isSome
    · rw [if_pos c] at R
      rw [if_pos c, if_pos c, lawWith_sample, lawWith_sample, Up.mean_map, Up.mean_map]
      exact enter f R (J.passed ps.grows.passed)
    rw [if_neg c] at R sane
    rw [if_neg c, if_neg c]
    by_cases sd : w₁.Sound Task.plan a.transcript
    swap
    · rw [if_pos sd, lawWith_sample, Up.mean_map]
      exact le_of_eq_of_le ((Up.mean_congr _ fun r hr => dead _ _ (.inl (passes_lost (.inr sd) r hr))).trans (Up.mean_const ..)) zero_le
    have owes : w₁.Owes ds := by rw [World.Owes, ps.grows.passed]; exact W.owes.imp fun _ _ x => ⟨x.1, ps.grows.pays _ x.2⟩
    obtain ⟨-, -, index, -⟩ := firsts G w₁ ds a κ I s hG sane owes ps.run.1 ps.run.2.1 ps.run.2.2
    have ready (aim π) : Ready (w₁.with I (w₁.added a κ aim π)) g s (ds ++ [w₁.due a κ s]) a κ I := by
      have := R sd aim π 0
      rwa [show (fun j => Pi.single .wideMask ((0 : Party G → Vals) j) : Party G → OutputShares) = 0 from funext fun _ => Pi.single_zero _,
        add_zero] at this
    have side (h : Brief.Host G) (aim : Aim G) (w₂ : World G) (n) (s₂ : State G) (b₂) (Φ : (x.Reply × St G) × Brief.Box G → ℝ≥0∞)
        (sd : w₂.Sound Task.plan a.transcript) (ix : ∃ n ∈ w₂.index a.transcript, n < G.maxRuns) :
        avg (lawWith h (.ask (.inl n) fun _ => sample ((firstAt aim w₂ a κ I (s₂, false)).bind (entersAt g mute a κ I f)) : Brief.Caller G _) b₂) Φ =
          avg (h (.inl n) b₂) fun e => avg (aim w₂ a κ) fun o => avg (unif (Table G)) fun π =>
            avg (entersAt g mute a κ I f (w₂.with I (w₂.added a κ o π), s₂, false)) fun r => Φ (r, e.2) := by
      refine (Up.mean_bind ..).trans (congrArg _ (funext fun e => ?_))
      rw [lawWith_sample, Up.mean_map, Up.mean_bind, firstAt, if_pos sd, Up.mean_map, adds_eq _ ix]
    rw [if_neg (not_not.2 sd), if_neg (not_not.2 sd), ← ps.grows.passed, len, side _ _ _ _ _ _ _ sd index, side _ _ { w₁ with committed := p } _ _ _ _ sd index]
    refine firstly G g w w₁ s ds p γ b b' a κ I hG W J (fun t => live (.inr t)) ps (Option.not_isSome_iff_eq_none.1 c) sd ready
      (fun v e => avg (entersAt g mute a κ I f (w₁.with I v, s, false)) fun r => F (r.1, r.2, e))
      (fun v e => avg (entersAt g mute a κ I f (World.with { w₁ with committed := p } I v, less s γ, false)) fun r => F' (r.1, r.2, e))
      fun aim π v' e e' γ' J' same => ?_
    rw [← same]
    exact enter f (ready aim π) J'
end MoulinHelped.Adaptive.Gap
