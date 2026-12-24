import RimeCapped.Levers.Proof.Any.Rejection.Facts
import RimeCapped.Levers.Proof.Rejection.OldBlind
/-! # Attempts that may still aim a team, and the engine that holds laws in place of values -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams.Old
open Classical Finset Function Real Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open Reject.Old (Fresh Rare)
open scoped ENNReal
variable {ρ : Row} {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {t t' : Shared G}

/-! ## Counts -/
/-- The attempt is not yet drawn or not yet shown. -/
def Waits (o : Option (Try G)) : Prop := ∀ u ∈ o, u.stage ∈ [Stage.drawn, .dropped, .kept]
def left (t : Shared G) : ℕ := #{n ∈ names G | Waits (t.log.attempts n)}
theorem left_mono (h : ∀ n, Waits (t'.log.attempts n) → Waits (t.log.attempts n)) : left t' ≤ left t :=
  card_le_card fun n hn => mem_filter.2 ⟨(mem_filter.1 hn).1, h n (mem_filter.1 hn).2⟩
theorem waits_put {a : Name G → Option (Try G)} {n : Name G} {u : Try G} (h : u.stage ∈ [Stage.drawn, .dropped, .kept] → Waits (a n)) (m : Name G)
    (w : Waits (update a n (some u) m)) : Waits (a m) := by
  by_cases e : m = n
  · subst e; rw [update_self] at w; exact h (w u rfl)
  · rwa [update_of_ne e] at w
theorem revealed_cases (n u aim I k r o) : let z := t.revealed g n u aim I k r o
    z.log.attempts = update t.log.attempts n (some { u with stage := .shown, val := { u.val with w := point k + modq r } }) ∧
      z.met.length ≤ t.met.length + G.ρ.G ∧ (z.old → t.old ∨ ∃ x ∈ t.log.aims n u aim, ∃ j, asked x I k r j ∈ t.met) := by
  simp only [Shared.revealed]
  rcases t.log.aims n u aim with _ | x
  · exact ⟨rfl, Nat.le_add_right .., .inl⟩
  · simp only [Option.elim_some]
    split_ifs with c
    exacts [⟨rfl, Nat.le_add_right .., fun _ => .inr ⟨x, rfl, c⟩⟩, ⟨rfl, by simp [Shared.aimed, Shared.shown, add_comm], .inl⟩]
theorem left_revealed (W : Wf key t) {n u} (hu : t.log.attempts n = some u) (hs : u.stage ∈ [Stage.drawn, .dropped, .kept]) (aim I k r o) :
    left (t.revealed g n u aim I k r o) + 1 ≤ left t := by
  have e := (revealed_cases (g := g) (t := t) n u aim I k r o).1
  refine card_lt_card ⟨fun m hm => mem_filter.2 ⟨(mem_filter.1 hm).1, waits_put (by simp) m (e ▸ (mem_filter.1 hm).2)⟩, fun h => ?_⟩
  have := (mem_filter.1 (h (mem_filter.2 ⟨(W.named n u hu).1, fun v hv => by rw [hu] at hv; exact Option.some.inj hv ▸ hs⟩))).2
  rw [e, update_self] at this
  simpa using this _ rfl
/-- The plan shows a kept attempt. -/
def Shows : {c : Core.Call G} → Plan G c → Prop | _, .reveal .. => True | _, _ => False
theorem counts (W : Wf key t) {c : Core.Call G} {p : Plan G c} (v : p.Valid key t) (h : p.Leads key κ g t t') :
    left t' ≤ left t ∧ t'.met.length + G.ρ.G * left t' ≤ t.met.length + G.ρ.G * left t + c.isHash.toNat ∧ (Shows p ∨ (t'.old → t.old)) := by
  have calm (h : left t' ≤ left t) (hm : t'.met = t.met) (ho : t'.old = t.old) :
      left t' ≤ left t ∧ t'.met.length + G.ρ.G * left t' ≤ t.met.length + G.ρ.G * left t + c.isHash.toNat ∧ (Shows p ∨ (t'.old → t.old)) :=
    ⟨h, by have := Nat.mul_le_mul_left G.ρ.G h; rw [hm]; omega, .inr ho.mp⟩
  have was {n u} (hu : t.log.attempts n = some u) (hs : u.stage = .drawn) : Waits (t.log.attempts n) := fun v hv => by
    rw [hu] at hv; simp [← Option.some.inj hv, hs]
  cases p
  case calm => obtain rfl := h; exact calm le_rfl rfl rfl
  case hash => obtain ⟨T, rfl⟩ := h; exact ⟨le_rfl, show t.met.length + 1 + G.ρ.G * left t ≤ t.met.length + G.ρ.G * left t + 1 by omega, .inr id⟩
  case draw i s join =>
    obtain ⟨l, keys, rfl⟩ := h
    refine calm (left_mono fun m w => ?_) rfl rfl
    by_cases e : m = t.next i
    · rw [e, W.next_none]; exact fun _ h => nomatch h
    · intro u hu
      simp only [Shared.drawn, drawn_attempts, update_of_ne e, Option.mem_def.1 hu, Option.map_some] at w
      have := w _ rfl
      split_ifs at this <;> exact this
  case drop => obtain rfl := h; exact calm (left_mono (waits_put fun _ => was v.1 v.2)) rfl rfl
  case refine => obtain ⟨b, rfl⟩ := h; exact calm (left_mono (waits_put fun _ => was v.1 v.2.1)) rfl rfl
  case reveal n aim u k =>
    obtain ⟨k, r, o, rfl⟩ := h
    have a := left_revealed (g := g) W v.1 v.2.1 aim ‹Core.Kept G›.I k r o
    have b := (revealed_cases (g := g) (t := t) n u aim ‹Core.Kept G›.I k r o).2.1
    have := Nat.mul_le_mul_left G.ρ.G a
    rw [mul_add, mul_one] at this
    exact ⟨by omega, by omega, .inl trivial⟩
  case flag => obtain ⟨b, rfl⟩ := h; exact calm (left_mono (waits_put (by cases b <;> simp))) rfl rfl
  all_goals obtain rfl := h; exact calm (left_mono (waits_put (by simp))) rfl rfl

/-! ## The blind engine -/
variable (A) (accept : ℝ → PMF Bool)
/-- The hidden value is the law of index and refinement, given what was shown. -/
def blind : Engine ρ where
  H := PMF (Held ρ)
  nil := .pure 0
  draw := (Reject.Old.blind (Reject.exactReads A 0 accept)).draw
  refine := (Reject.Old.blind (Reject.exactReads A 0 accept)).refine
  shown _ _ h := h.map Prod.fst
  reveal _ _ h := h.map fun v => (v.1, v.2, .pure 0)
  flag I w c x h := ((exactReads A accept).flag I w c x).map fun b => if b then some h else none
  release I w c x _ := (exactReads A accept).release I w c x
def post : View ρ → PMF (Held ρ) → PMF (Held ρ) | .gone, _ => .pure 0 | _, h => h
theorem refines : Refines (exactReads (ρ := ρ) A accept).engine (blind A accept) post fun _ _ => True where
  gone _ := rfl
  goneOk _ := trivial
  draw := (Reject.Old.refines (Reject.exactReads A 0 accept)).draw
  drawOk _ _ := trivial
  refine l I h _ := (Reject.Old.refines (Reject.exactReads A 0 accept)).refine l I h trivial
  refineOk _ _ _ _ _ _ := trivial
  shownFresh _ _ _ := rfl
  shownDropped _ _ _ _ := rfl
  reveal _ _ (h : PMF (Held ρ)) _ := show (h.bind fun v => PMF.pure (v.1, v.2, (0 : Held ρ))) =
      (h.map fun v => (v.1, v.2, PMF.pure (0 : Held ρ))).bind fun r => r.2.2.map (r.1, r.2.1, ·) from ext_mean fun φ => by simp
  revealOk _ _ _ _ _ _ := trivial
  flag I w c x (h : PMF (Held ρ)) _ := show (h.bind fun v => ((exactReads A accept).flag I w c x).map fun b => if b then some v else none) =
      (((exactReads A accept).flag I w c x).map fun b => if b then some h else none).bind fun r => r.elim (.pure none) fun h' => h'.map some from
    ext_mean fun φ => by
      simp only [mean_bind, mean_map]
      rw [mean_comm]
      refine congrArg _ (funext fun b => ?_)
      cases b <;> simp
  flagOk _ _ _ _ _ _ _ _ := trivial
  release _ _ _ _ _ _ := PMF.bind_const ..
end RimeCapped.Levers.Any.Teams.Old
