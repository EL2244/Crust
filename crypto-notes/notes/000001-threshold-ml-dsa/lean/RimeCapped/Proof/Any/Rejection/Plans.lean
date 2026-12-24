import RimeCapped.Proof.Any.Rejection.Claims
/-! # What plans tell, where they lead, and small facts on records in order -/
noncomputable section
namespace RimeCapped.Any.Teams
open Classical Finset Function Common Row
open Any.Core (Record Attempt Team Stage)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {t : Shared G}

theorem member_eq {β γ : Type} {s : Record G β γ} {n : Name G} {st : Stage} {x} : s.member n st = some x ↔
    s.attempts n = some x.1 ∧ x.1.stage = st ∧ (∃ m, x.1.team = some m ∧ s.teams m = some x.2.1) ∧ x.2.1.aim = some x.2.2.1 ∧ x.1.kept = some x.2.2.2 := by
  obtain ⟨u, T, y, v⟩ := x
  simp only [Record.member, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq, pure, Option.some.injEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨a, b⟩, _, c, _, d, _, e, rfl, rfl, rfl, rfl⟩; exact ⟨a, b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩; exact ⟨_, ⟨a, b⟩, _, c, _, d, _, e, rfl, rfl, rfl, rfl⟩
theorem aims_eq {β γ : Type} {s : Record G β γ} {n : Name G} {u aim z} : s.aims n u aim = some z ↔
    u.team = some z.1 ∧ s.teams z.1 = some z.2.1 ∧ aim = some z.2.2.1 ∧ (∃ k, u.kept = some k ∧ k.e = some z.2.2.2 ∧
      s.Others z.2.1.S z.2.1.num n.1 fun v => v.stage = .shown ∧ ∃ k' ∈ v.kept, k'.e = k.e ∧ k'.I = k.I) ∧
    z.2.2.1.mu.length = 64 ∧ z.2.1.aim = none := by
  obtain ⟨m, T, x, e⟩ := z
  simp only [Record.aims, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, a, _, b, _, c, k, d, _, f, ⟨h1, h2, h3⟩, rfl, rfl, rfl, rfl⟩; exact ⟨a, b, c, ⟨k, d, f, h3⟩, h1, h2⟩
  · rintro ⟨a, b, c, ⟨k, d, f, h3⟩, h1, h2⟩; exact ⟨_, a, _, b, _, c, k, d, _, f, ⟨h1, h2, h3⟩, rfl, rfl, rfl, rfl⟩
theorem valid (A : Mat) (key : Key G) (c : Core.Call G) (t : Shared G) : (plan A key c t).Valid A key t := by
  have idle {c : Core.Call G} (r : c.Reply) (k) : (Plan.calm r k t.books).Valid A key t := fun _ => ⟨rfl, rfl, fun _ => subset_rfl⟩
  have aimed {n st x} (h : t.log.member n st = some x) : t.Aimed n x.1 st x.2.1 x.2.2.1.1 x.2.2.1.2 ∧ x.1.kept = some x.2.2.2 := by
    obtain ⟨a, b, c, d, e⟩ := member_eq.1 h; exact ⟨⟨a, b, c, d, by simp [e]⟩, e⟩
  cases c with
  | hash => trivial
  | deal => simp only [plan]; split_ifs <;> exact idle ..
  | books => exact idle ..
  | slot i =>
    intro l
    split_ifs with h
    · by_cases e : l = i
      · subst e; rw [update_self]; exact ⟨rfl, rfl, fun m => absurd m h.1⟩
      · rw [update_of_ne e]; exact ⟨rfl, rfl, fun _ => subset_rfl⟩
    · exact ⟨rfl, rfl, fun _ => subset_rfl⟩
  | close i ℓ =>
    intro l
    by_cases e : l = i
    · subst e; rw [update_self]; exact ⟨rfl, rfl, fun _ => sdiff_subset⟩
    · rw [update_of_ne e]; exact ⟨rfl, rfl, fun _ => subset_rfl⟩
  | draw => simp only [plan]; split_ifs with h; exacts [h, idle ..]
  | refine n how =>
    simp only [plan]
    rcases hu : (t.log.attempts n).filter _ with _ | u
    · exact idle ..
    obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 hu
    rw [Option.elim_some]
    rcases hx : t.log.choose A u how with _ | _ | x
    exacts [idle .., ⟨a, of_decide_eq_true b⟩, ⟨a, of_decide_eq_true b, hx⟩]
  | reveal n aim =>
    simp only [plan]
    rcases hu : (t.log.attempts n).filter _ with _ | u
    · exact idle ..
    obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 hu
    rw [Option.elim_some]
    rcases hv : u.kept with _ | v
    exacts [⟨a, of_decide_eq_true b, hv⟩, ⟨a, of_decide_eq_true b, hv⟩]
  | flag n =>
    simp only [plan]
    rcases hx : t.log.member n .shown with _ | x
    · exact idle ..
    rw [Option.elim_some]
    split_ifs with h
    exacts [⟨(aimed hx).1, (aimed hx).2, h⟩, ⟨_, _, _, (aimed hx).1, .rfl, h⟩]
  | respond n =>
    simp only [plan]
    rcases hx : (t.log.member n .flagged).filter _ with _ | x
    · exact idle ..
    obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 hx
    rw [Option.elim_some]
    split_ifs with h
    exacts [⟨⟨_, (aimed a).1⟩, of_decide_eq_true b, h⟩, ⟨⟨_, (aimed a).1⟩, of_decide_eq_true b, h⟩]
theorem Engine.leads (E : Engine G.ρ) (a) {c : Core.Call G} (p : Plan G c) : ∀ r ∈ (E.act κ A g key t a p).support, p.Leads A key κ g t r.2.1 := by
  intro r hr
  cases p <;> simp only [Engine.act, PMF.mem_support_pure_iff, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  case draw => obtain ⟨_, -, _, -, rfl⟩ := hr; exact ⟨_, _, rfl⟩
  case reveal => obtain ⟨_, -, _, -, rfl⟩ := hr; exact ⟨_, _, _, rfl⟩
  case hash | refine | flag => obtain ⟨_, -, rfl⟩ := hr; exact ⟨_, rfl⟩
  case unkept | release => obtain ⟨_, -, rfl⟩ := hr; exact rfl
  all_goals subst hr; exact rfl
theorem Toss.leads (E : Toss G) (a b) {c : Core.Call G} (p : Plan G c) : ∀ r ∈ (E.act κ A g key t a b p).support, p.Leads A key κ g t r.2.1.1 := by
  intro r hr
  cases p <;> simp only [Toss.act, PMF.mem_support_pure_iff, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  case draw => obtain ⟨_, -, _, -, _, -, rfl⟩ := hr; exact ⟨_, _, rfl⟩
  case reveal =>
    generalize Option.filter _ _ = z at hr
    rcases z with _ | z
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨_, _, _, rfl⟩
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact ⟨_, _, _, rfl⟩
  case answer =>
    split_ifs at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact rfl
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact rfl
  case hash | refine | flag => obtain ⟨_, -, rfl⟩ := hr; exact ⟨_, rfl⟩
  case release => obtain ⟨_, -, rfl⟩ := hr; exact rfl
  all_goals subst hr; exact rfl
theorem Wf.start : Wf A key (Shared.start g : Shared G) := by
  constructor <;> simp [Shared.start, Record.empty, Books.empty]
theorem Engine.host_wf (K : Keeps) (E : Engine G.ρ) (c : Core.Call G) (s) (h : Wf A key s.1) :
    ∀ r ∈ (E.host κ A g key c s).support, Wf A key r.2.1 := fun r hr => K G κ A g key _ _ c _ h (valid ..) (E.leads _ _ r hr)
theorem Toss.host_wf (K : Keeps) (E : Toss G) (c : Core.Call G) (s) (h : Wf A key s.1.1) :
    ∀ r ∈ (E.host κ A g key c s).support, Wf A key r.2.1.1 := fun r hr => K G κ A g key _ _ c _ h (valid ..) (E.leads _ _ _ r hr)
/-- A lost game stays lost. -/
theorem Plan.Leads.lost {c : Core.Call G} {p : Plan G c} {t' : Shared G} (h : p.Leads A key κ g t t') :
    (t.old → t'.old) ∧ (t.long → t'.long) := by
  cases p
  case draw => obtain ⟨_, _, rfl⟩ := h; exact ⟨id, id⟩
  case reveal n aim u v =>
    obtain ⟨_, _, _, rfl⟩ := h
    unfold Shared.revealed
    rcases t.log.aims n u aim with _ | z
    · exact ⟨id, id⟩
    · simp only [Option.elim_some]; split_ifs; exacts [⟨fun _ => trivial, id⟩, ⟨id, id⟩]
  case hash | refine | flag => obtain ⟨_, rfl⟩ := h; exact ⟨id, id⟩
  case refuse => obtain rfl := h; exact ⟨id, .inl⟩
  all_goals obtain rfl := h; exact ⟨id, id⟩
end RimeCapped.Any.Teams
