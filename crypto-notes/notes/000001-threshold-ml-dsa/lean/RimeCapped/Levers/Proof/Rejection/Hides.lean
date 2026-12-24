import RimeCapped.Levers.Proof.Rejection.Claims
/-! # An engine that hides more gives the same law -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row} {E E' : Engine ρ} {post : View ρ → E'.H → PMF E.H} {Ok : View ρ → E'.H → Prop}

def Rec.view (v : Rec ρ) : View ρ := match v.stage with
  | .drawn | .dropped none => .fresh v.low
  | .dropped (some I) => .refined v.low I false
  | .kept _ I => .refined v.low I true
  | .aimed I w _ _ => .aimed I w
  | .flagged I w c => .flagged I w c
/-- The law of a record of E, given that of E'. -/
def lift (post : View ρ → E'.H → PMF E.H) (u : Option (Rec ρ × E'.H)) : PMF (Option (Rec ρ × E.H)) :=
  u.elim (.pure none) fun v => (post v.1.view v.2).map fun h => some (v.1, h)
def Allowed (Ok : View ρ → E'.H → Prop) (u : Option (Rec ρ × E'.H)) : Prop := ∀ v ∈ u, Ok v.1.view v.2
variable {κ : Choice} {A : Mat} {g : Seed → Out} {x : Pair}
theorem aimAt_view {t : Shared ρ} {v v' : Rec ρ} {aim e I k r o} (h : (aimAt g x t v aim e I k r o).2 = some v') :
    v'.view = .aimed I (point k + modq r) := by
  unfold aimAt at h
  rcases hf : aim.filter (·.mu.length = 64) with _ | a
  · simp [hf] at h
  · simp only [hf, Option.elim_some] at h
    split_ifs at h
    generalize picked _ _ _ _ _ _ = z at h
    rcases z with _ | z
    · cases h
    · simp only [Option.elim_some] at h
      split_ifs at h
      obtain rfl := Option.some.inj h; rfl
theorem step_keeps (H : Refines E E' post Ok) (c : Core.Call ρ) (t : Shared ρ) (u) (hu : Allowed Ok u) :
    ∀ r ∈ (step κ A g x E' c t u).support, Allowed Ok r.2.2 := by
  intro r hr
  have no : Allowed Ok none := fun _ h => nomatch h
  have yes {v : Rec ρ} {h : E'.H} (o : Ok v.view h) : Allowed Ok (some (v, h)) := fun _ e => Option.some.inj e ▸ o
  cases c with
  | hash y => obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact hu
  | deal rest => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; split_ifs <;> exact hu
  | books => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu
  | slot => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu
  | close => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu
  | draw ℓ base =>
    simp only [step] at hr
    split_ifs at hr
    · obtain ⟨v, hv, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨keys, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact yes (H.drawOk v hv)
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu
  | refine j e =>
    rcases u with _ | ⟨⟨ℓ, _ | base, keys, l, _ | _ | _ | _ | _⟩, h⟩ <;> simp only [step] at hr <;>
      (try generalize offer base.offsets (l + base.low) keys e = P at hr) <;> try (obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu)
    rcases P with _ | I
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact yes (hu _ rfl)
    · obtain ⟨⟨b, h'⟩, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      cases b <;> exact yes (H.refineOk l I.2 h (hu _ rfl) _ hv)
  | reveal j aim =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, _ | _ | ⟨e, I⟩ | _ | _⟩, h⟩ <;> simp only [step] at hr <;>
      try (obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu)
    all_goals obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · exact no
    · exact no
    · rcases hz : (aimAt g x t ⟨ℓ, base, keys, l, .kept e I⟩ aim e I v.1 v.2.1 v.2.2.1).2 with _ | v'
      · exact no
      · exact yes (aimAt_view hz ▸ H.revealOk l I _ h (hu _ rfl) v hv)
  | flag j =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, _ | _ | _ | ⟨I, w, y, c⟩ | _⟩, h⟩ <;> simp only [step] at hr <;>
      try (obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu)
    split_ifs at hr
    · obtain ⟨_ | h', hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exacts [no, yes (H.flagOk I w c h (hu _ rfl) h' hv)]
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact no
  | release j =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, _ | _ | _ | _ | ⟨I, w, c⟩⟩, h⟩ <;> simp only [step] at hr <;>
      try (obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu)
    split_ifs at hr
    · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact no
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hu
theorem step_lift (H : Refines E E' post Ok) (c : Core.Call ρ) (t : Shared ρ) (u) (hu : Allowed Ok u) :
    (lift post u).bind (step κ A g x E c t) = (step κ A g x E' c t u).bind fun r => (lift post r.2.2).map (r.1, r.2.1, ·) := by
  refine ext_mean fun φ => ?_
  cases c with
  | hash y => simp only [step, mean_bind, mean_map]; exact mean_comm ..
  | deal rest => simp only [step, mean_bind, mean_map, mean_pure]; split_ifs <;> rfl
  | books => simp only [step, mean_bind, mean_map, mean_pure]
  | slot => simp only [step, mean_bind, mean_map, mean_pure]
  | close => simp only [step, mean_bind, mean_map, mean_pure]
  | draw ℓ base =>
    simp only [step, mean_bind, mean_map]
    split_ifs
    · simp only [H.draw, mean_bind, mean_map, mean_const, lift, Option.elim]
      exact congrArg _ (funext fun r => mean_comm ..)
    · simp only [mean_pure]
  | refine j e =>
    rcases u with _ | ⟨⟨ℓ, _ | base, keys, l, _ | _ | _ | _ | _⟩, h⟩ <;>
      simp only [step, lift, Option.elim, mean_bind, mean_map, mean_pure]
    rcases offer base.offsets (l + base.low) keys e with _ | ⟨o, I⟩
    · simp only [mean_pure, mean_map]; rfl
    · have := congrArg (mean · fun r => φ (r.1, t.pay (κ.a * (2 ^ 22 * (κ.e1 - 1))),
        some (⟨ℓ, some base, keys, l, if r.1 then .kept o I else .dropped (some I)⟩, r.2))) (H.refine l I h (hu _ rfl))
      simp only [mean_bind, mean_map] at this ⊢
      refine this.trans (congrArg _ (funext fun r => ?_))
      rcases r with ⟨_ | _, h'⟩ <;> rfl
  | reveal j aim =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, _ | (_ | I) | ⟨e, I⟩ | _ | _⟩, h⟩ <;>
      simp only [step, lift, Option.elim, mean_bind, mean_map, mean_pure]
    · simpa only [mean_bind, mean_map, withRank, Rec.view] using congrArg (mean · fun k => mean (unif (Fin ρ.k)) fun n => φ (some (k, none, n), t, none))
        (H.shownFresh l h (hu _ rfl))
    · simpa only [mean_bind, mean_map, withRank, Rec.view] using congrArg (mean · fun k => mean (unif (Fin ρ.k)) fun n => φ (some (k, none, n), t, none))
        (H.shownFresh l h (hu _ rfl))
    · simpa only [mean_bind, mean_map, withRank, Rec.view] using congrArg (mean · fun k => mean (unif (Fin ρ.k)) fun n => φ (some (k, none, n), t, none))
        (H.shownDropped l I h (hu _ rfl))
    · have := congrArg (mean · fun r => let z := aimAt g x t ⟨ℓ, base, keys, l, .kept e I⟩ aim e I r.1 r.2.1 r.2.2.1
        φ (some (r.1, some (steps I r.2.1), r.2.2.1.2), z.1, z.2.map (·, r.2.2.2))) (H.reveal l I (scoreOf aim e I) h (hu _ rfl))
      simp only [mean_bind, mean_map] at this
      refine this.trans (congrArg _ (funext fun r => ?_))
      rcases hz : (aimAt g x t ⟨ℓ, base, keys, l, .kept e I⟩ aim e I r.1 r.2.1 r.2.2.1).2 with _ | v
      · simp only [Option.map, mean_const, mean_pure]
      · simp only [Option.map, mean_map, aimAt_view hz]
  | flag j =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, _ | _ | _ | ⟨I, w, y, c⟩ | _⟩, h⟩ <;>
      simp only [step, lift, Option.elim, mean_bind, mean_map, mean_pure]
    split_ifs
    · have := congrArg (mean · fun r => φ (r.isSome, { t with flagged := if r.isSome then y :: t.flagged else t.flagged }.pay
        (κ.flagCost ρ.M (nu I c (real x))), r.map (⟨ℓ, base, keys, l, .flagged I w c⟩, ·))) (H.flag I w c h (hu _ rfl))
      simp only [mean_bind, mean_map] at this ⊢
      refine this.trans (congrArg _ (funext fun r => ?_))
      rcases r with _ | h' <;> simp only [Option.elim, Option.map, mean_pure, mean_map] <;> rfl
    · simp only [mean_pure, mean_const]
  | release j =>
    rcases u with _ | ⟨⟨ℓ, base, keys, l, _ | _ | _ | _ | ⟨I, w, c⟩⟩, h⟩ <;>
      simp only [step, lift, Option.elim, mean_bind, mean_map, mean_pure]
    split_ifs
    · simpa only [mean_bind, mean_map, mean_pure, Rec.view] using congrArg (mean · fun z => φ (some z,
        { t with books := t.books.answered ℓ I c }.pay (κ.releaseCost ρ.M (nu I c (real x))), none)) (H.release I w c h (hu _ rfl))
    · simp only [mean_pure, mean_map]
theorem hides : Hides := fun _ _ _ _ _ _ _ post Ok H φ B =>
  atOne_late (post := lift post) (Ok := Allowed Ok) rfl (by simp [Allowed]) (step_lift H) (step_keeps H) φ B _
end RimeCapped.Levers.Reject
