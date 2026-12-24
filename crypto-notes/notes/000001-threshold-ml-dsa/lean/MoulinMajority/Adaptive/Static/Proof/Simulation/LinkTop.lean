-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.LinkTop`.
import Common.Hops.Proof.LawSim
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkFirst
import MoulinMajority.Adaptive.Static.Proof.Simulation.LinkLate
open Common.Hop
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common Shared.Gauss
open scoped ENNReal
variable {G : Setup} {g : Oracles}

theorem val_le_live {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (Rel : σ → τ → Prop) (Dead : σ → Prop) (zero : ∀ a s, Dead s → fin a s = 0)
    (stays : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → ¬ Dead s → (∀ r s', Dead s' → F (r, s') = 0) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → Hop.val h fin p s ≤ Hop.val h' fin' p t := by
  have dead (p : Prog Q R α) : ∀ s, Dead s → Hop.val h fin p s = 0 := by
    induction p with
    | ret a => intro s d; rw [val_ret, zero a s d]
    | draw q k ih => intro s d; rw [val_draw]; exact le_zero_iff.1 (Up.mean_le _ fun b _ => (ih b s d).le)
    | ask x k ih => intro s d; rw [val_ask]; exact le_zero_iff.1 (Up.mean_le _ fun r hr => (ih r.1 r.2 (stays x s d r hr)).le)
  induction p with
  | ret a => intro s t r; rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => intro s t r; rw [val_draw, val_draw]; exact Up.mean_mono _ fun b _ => ih b s t r
  | ask x k ih =>
    intro s t r
    by_cases d : Dead s
    · rw [dead _ s d]; exact zero_le
    · rw [val_ask, val_ask]; exact step x s t _ _ r d (fun r s' d => dead _ s' d) fun r s' t' => ih r s' t'

theorem link_mid_plain : (midMode (G := G) g).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem sim_plain : (simMode (G := G) g).Plain := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem mid_first_state (w : World G) (a κ) (z : State G × Bool) : ∀ r ∈ ((midMode g).firstCommit w a κ z).support,
    r.2 = if w.Sound Task.plan a.transcript then z else (z.1, true) := by
  intro r hr
  obtain ⟨⟨v, z₁⟩, h1, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨⟨u, z₂⟩, h2, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 h2
  obtain rfl : r = (_, z₂) := (PMF.mem_support_pure_iff ..).1 hr
  obtain rfl : z₁ = z₂ := congrArg Prod.snd e
  change (v, z₁) ∈ ((if true ∧ ¬ _ then _ else if _ then _ else _ : Laws (laterOn G g midWide) _) z).support at h1
  by_cases sd : w.Sound Task.plan a.transcript
  · rw [if_neg fun c => c.2 sd] at h1
    rw [if_pos sd]
    split_ifs at h1
    · obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 h1; exact (congrArg Prod.snd e).symm
    · exact congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h1)
  · rw [if_pos ⟨rfl, sd⟩] at h1
    rw [if_neg sd]
    exact congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 h1)
def Void (z : World G × State G × Bool) : Prop := z.2.2 = true ∨ z.2.1.Split
theorem void_enter {w : World G} {e : Entry G} {z : State G × Bool} (d : Void (w, z)) :
    ∀ r ∈ ((laterOn G g midWide).enter e z).support, Void (w, r.2) := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact d.imp_right (·.mono (recs_enter g _ e _ y hy))
theorem void_stays (parts : Parts) (x : Move G) (z : World G × State G × Bool) (d : Void z) :
    ∀ r ∈ (step Task.plan (midMode g) x z).support, Void r.2 := by
  intro r hr
  obtain ⟨w, z⟩ := z
  replace hr := (PMF.mem_support_bind_iff ..).1 ((parts G).1 _ (midMode g) x w z link_mid_plain ▸ hr)
  obtain ⟨y, -, hr⟩ := hr
  cases y with
  | said r w' => exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
  | late y f =>
    obtain ⟨r, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨y', hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
    exact d.imp_right (·.mono (recs_answer g _ y _ y' hy))
  | pass w' a κ f =>
    simp only [MoveOutcome.rest] at hr
    cases hI : a.transcript.sid with
    | none => rw [hI] at hr; exact (PMF.mem_support_pure_iff ..).1 hr ▸ d
    | some I =>
      rw [hI] at hr
      obtain ⟨z₁, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨r, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
      refine void_enter ?_ r h3
      split_ifs at h1
      · exact (PMF.mem_support_pure_iff ..).1 h1 ▸ d
      · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
        have := mid_first_state w' a κ z y hy
        split_ifs at this
        · exact this ▸ d
        · exact .inl (congrArg Prod.snd this)
theorem lookup_isSome_fst {α β : Type} [BEq α] [LawfulBEq α] (a : α) : ∀ {x y : List (α × β)}, x.map (·.1) = y.map (·.1) →
    (x.lookup a).isSome = (y.lookup a).isSome
  | [], [], _ => rfl
  | (b, _) :: x, (b', _) :: y, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    obtain rfl : b = b' := h.1
    rw [List.lookup_cons, List.lookup_cons]
    cases a == b
    exacts [lookup_isSome_fst a h.2, rfl]

theorem links_of (parts : Parts) (fronts : Fronts) (firsts : Firsts) (enters : Enters) (truth : Truth) (kept : Kept')
    (quiet : Says) (stores : Stores) (befores : Befores) (make : FirstMake) (batch : FirstBatch) (hand : FirstHand)
    (wins : Wins) : Links := by
  intro G g A hG
  refine val_le_live (UpLinked g) Void (fun _ _ d => if_pos d) (void_stays parts) (fun o z z' h => wins G g z z' o hG h) ?_ A _ _
    ⟨[], [], 0, rfl, (kept G g hG).1, ⟨rfl, nofun, nofun, rfl, nofun⟩, rfl, rfl⟩
  rintro x ⟨w, s, b⟩ ⟨w', s', l⟩ F F' ⟨ds, p, γ, e0, W, J, e1, e2⟩ live dead rel
  dsimp only at W J e0 e1 e2
  subst e0 e1 e2
  obtain ⟨k1, k2, k3, k4⟩ := (kept G g hG).2 w s ds W
  have enter {w₁ : World G} {ds p γ l a κ I} (f : Response G → x.Reply) (R : Ready w₁ g s ds a κ I) (J : Joined g w₁ s ds p γ l) :
      avg (((laterOn G g midWide).enter (w₁.entryAt I a κ) (s, false)).map fun r => (f r.1, w₁, r.2)) F ≤
      avg (((onSign G g).enter (World.entryAt { w₁ with committed := p } I a κ) (s.less γ l, l)).map
        fun r => (f r.1, { w₁ with committed := p }, r.2)) F' := by
    rw [Up.mean_map, Up.mean_map]
    refine (Up.mean_map ..).trans_le ((enter_link quiet stores befores hG J enters R _ _ fun r s γ l m J => ?_).trans_eq
      (Up.mean_map ..).symm)
    exact rel _ _ _ ⟨ds, p, γ, rfl, ((kept G g hG).2 w₁ _ ds R.well).2.2.1 a κ I _ R _ m, J, rfl, rfl⟩
  refine (congrArg (avg · F) ((parts G).1 _ (midMode g) x w (s, false) link_mid_plain)).trans_le (le_of_le_of_eq ?_
    (congrArg (avg · F') ((parts G).1 _ (simMode g) x { w with committed := p } (s.less γ l, l) sim_plain)).symm)
  rw [show (fun t j => (onSign G g).takes t j (s.less γ l, l)) = s.takes from less_takes, (parts G).2 w _ x p]
  refine (Up.mean_bind ..).trans_le (le_of_le_of_eq (Up.mean_mono _ fun y hy => ?_) ((Up.mean_bind ..).trans (Up.mean_map ..)).symm)
  have fr := (fronts G w s.takes x hG W.sane).2 y hy
  cases y with
  | said r w₁ =>
    exact (Up.mean_pure' ..).trans_le ((rel _ _ _ ⟨ds, p, γ, rfl, k1 w₁ fr.1 fr.2.1, J.goes fr.2.1, rfl, rfl⟩).trans_eq
      (Up.mean_pure' ..).symm)
  | late y f =>
    refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (Up.mean_map ..).symm)
    refine (Up.mean_map ..).trans_le ((answer_link quiet stores befores hG W J truth y _ _ fun r s γ l m J => ?_).trans_eq
      (Up.mean_map ..).symm)
    exact rel _ _ _ ⟨ds, p, γ, rfl, k4 y _ _ m, J, rfl, rfl⟩
  | pass w₁ a κ f =>
    obtain ⟨I, ps⟩ := fr
    have R := k2 w₁ a κ I ps
    have look : (p.lookup I).isSome = (w.committed.lookup I).isSome := lookup_isSome_fst I J.rids
    simp only [MoveOutcome.put, MoveOutcome.rest, ps.run.2.2, Option.elim, look, ps.grows.passed]
    refine (Up.mean_bind ..).trans_le (le_of_le_of_eq ?_ (Up.mean_bind ..).symm)
    split_ifs at R ⊢ with c
    · refine (Up.mean_pure' ..).trans_le (le_of_le_of_eq ?_ (Up.mean_pure' ..).symm)
      exact enter f R (J.goes ps.grows)
    · refine (Up.mean_map ..).trans_le (le_of_le_of_eq ?_ (Up.mean_map ..).symm)
      by_cases sd : w₁.Sound Task.plan a.transcript
      · have first : FirstOn g fun t => t = a.transcript.task := fun w₀ w s ds p γ l a' κ I W J h1 h2 h3 h4 h5 => by
          rcases ht : a'.transcript.task with _ | _ | _
          exacts [make firsts G g hG w₀ w s ds p γ l a' κ I W J h1 h2 h3 h4 (by rw [ht]),
            batch firsts G g hG w₀ w s ds p γ l a' κ I W J h1 h2 h3 h4 (by rw [ht]),
            hand firsts G g hG w₀ w s ds p γ l a' κ I W J h1 h2 h3 h4 (by rw [ht])]
        refine (Up.mean_congr _ fun r hr => ?_).trans_le ((first w w₁ s ds p γ l a κ I W J (fun h => live (.inr h)) ps
          (Option.not_isSome_iff_eq_none.1 c) sd rfl (R sd) (fun v => avg (((laterOn G g midWide).enter ((w₁.with I v).entryAt I a κ)
            (s, false)).map fun r => (f r.1, w₁.with I v, r.2)) F) _ fun v v' l' dr => ?_).trans_eq (Up.mean_map ..).symm)
        · obtain ⟨v, z⟩ := r
          obtain rfl : z = (s, false) := (mid_first_state w₁ a κ _ _ hr).trans (if_pos sd)
          rfl
        · obtain ⟨γ', J', e⟩ := joined_first hG W J ps.grows ps.run.2.2 dr
          obtain ⟨⟨aim, π, u, rfl⟩, -⟩ := dr
          have := enter f (R sd aim π u) J'
          rw [e] at this; exact this
      · refine le_of_eq_of_le (le_zero_iff.1 (Up.mean_le _ fun r hr => ?_)) zero_le
        obtain ⟨v, z⟩ := r
        obtain rfl : z = (s, true) := (mid_first_state w₁ a κ _ _ hr).trans (if_neg sd)
        exact (Up.mean_map ..).trans_le (Up.mean_le _ fun y hy => (dead _ _ (void_enter (.inl rfl) y hy)).le)
end MoulinMajority.Adaptive
