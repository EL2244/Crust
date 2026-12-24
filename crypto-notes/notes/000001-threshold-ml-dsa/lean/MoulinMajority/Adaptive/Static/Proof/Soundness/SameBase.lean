-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.SameBase`.
import MoulinMajority.Adaptive.Static.Proof.FlowBase
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Stop
open Classical Finset
open scoped ENNReal
variable {G : Setup} {U : Above G}

theorem settle_fly_first (ρ : Task G → Plan) (aim : Aim G) (w : World G) (c : ℕ) (a : PrepRun G) (F : PreCommit G (PrepResult G))
    (hF : ∀ κ, F ≠ .done κ) : w.settle (mode' ρ U true aim 0) c a F = w.settle (mode' ρ U false aim 0) c a F := by
  cases F with
  | done κ => exact absurd rfl (hF κ)
  | fail => rfl
  | send s k => rfl
  | ask x k => exact x.elim
theorem settle_done_first (ρ : Task G → Plan) (aim : Aim G) (w : World G) (c : ℕ) (a : PrepRun G) (κ : PrepResult G)
    (hS : ∀ I ∈ a.transcript.sid, w.committed.lookup I = none →
      ({ w with runs := w.runs.set c { a with result := κ } } : World G).Sound ρ a.transcript) :
    w.settle (mode' ρ U true aim 0) c a (.done κ) = w.settle (mode' ρ U false aim 0) c a (.done κ) := by
  simp only [World.settle, World.commit]
  rcases hI : a.transcript.sid with _ | I
  · rfl
  · simp only [Option.elim]
    rcases hL : w.committed.lookup I with _ | v
    · have := hS I hI hL
      simp [mode', this]
    · simp [mode']
theorem take_inr {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {tags : List (Tag G)} {apart : Party G → Prop}
    {r : Broadcast G} {p : Private G} {F : PartySteps G O Q R β} (h : a.take tags apart r p = some (.inr F)) :
    ∃ k l, a.wait = some k ∧ F = k r l := by
  simp only [Run.take] at h
  rcases hk : a.wait with _ | k
  · simp [hk] at h
  rcases hs : a.log.head? with _ | ⟨s, b⟩
  · simp [hk, hs] at h
  simp only [hk, hs] at h
  change some _ = some _ at h
  simp only [Option.some.injEq] at h
  refine ⟨k, if s.spread then p.received false else r.list, rfl, ?_⟩
  generalize (if s.spread = true then p.received false else r.list) = l at h ⊢
  split_ifs at h with h0
  simp only [Option.elim] at h
  split at h <;> simp at h
  exact h.symm
theorem member_shape (P : Plan) (t : Task G) (i : Party G) : ∃ k₀, P.party t i = .send {} k₀ ∧
    ∀ r l, ∃ s k₁, k₀ r l = .send s k₁ ∧ ∀ r' l', ∃ s' k₂, k₁ r' l' = .send s' k₂ := by
  refine ⟨_, rfl, fun r l => ?_⟩
  by_cases hk : t.slots ≠ 0
  · simp only [PartySteps.bind, if_pos hk]
    exact ⟨_, _, rfl, fun r' l' => ⟨_, _, rfl⟩⟩
  simp only [PartySteps.bind, if_neg hk]
  refine ⟨_, _, rfl, fun r' l' => ?_⟩
  by_cases h : t.receivers = ∅
  · simp only [h, if_true]
    exact ⟨_, _, rfl⟩
  · simp only [h, if_false]
    exact ⟨_, _, rfl⟩

theorem find?_set_map {β γ : Type} (P : β → Bool) (g : β → γ) : ∀ (l : List β) (c : ℕ) (x y : β), l[c]? = some x →
    P y = P x → g y = g x → ((l.set c y).find? P).map g = (l.find? P).map g
  | [], c, x, y, h, _, _ => by simp at h
  | b :: l, 0, x, y, h, hp, hg => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.set_cons_zero, List.find?_cons, hp]
    split <;> simp [hg]
  | b :: l, c + 1, x, y, h, hp, hg => by
    simp only [List.set_cons_succ, List.find?_cons]
    split
    · rfl
    · exact find?_set_map P g l c x y (by simpa using h) hp hg
variable (ρ : Task G → Plan)
theorem holds_set (w : World G) (c : ℕ) (a a' : PrepRun G) (h : w.runs[c]? = some a) (hs : a'.party = a.party)
    (hr : a'.transcript.sid = a.transcript.sid) (ho : a'.own.1.named = a.own.1.named) (hh : a'.own.1.received = a.own.1.received)
    (h2 : a'.own.2 = a.own.2) (d : Transcript G) (j : Party G) :
    ({ w with runs := w.runs.set c a' } : World G).holds d j = w.holds d j := by
  have e : ∀ o : Option (PrepRun G), o.elim ⟨0, 0, 0⟩ w.own = (o.map w.own).getD ⟨0, 0, 0⟩ := fun o => by cases o <;> rfl
  have key := find?_set_map (fun b : PrepRun G => decide (b.party = j ∧ b.transcript.sid.isSome ∧ b.transcript.sid = d.sid)) w.own
    w.runs c a a' h (by simp [hs, hr]) (by simp [World.own, hs, hr, ho, hh, h2])
  show ((w.runs.set c a').find? _).elim ⟨0, 0, 0⟩ w.own = (w.runs.find? _).elim ⟨0, 0, 0⟩ w.own
  rw [e, e, key]
theorem sound_set (w : World G) (c : ℕ) (a a' : PrepRun G) (h : w.runs[c]? = some a) (hs : a'.party = a.party)
    (hr : a'.transcript.sid = a.transcript.sid) (ho : a'.own.1.named = a.own.1.named) (hh : a'.own.1.received = a.own.1.received)
    (h2 : a'.own.2 = a.own.2) (d : Transcript G) :
    ({ w with runs := w.runs.set c a' } : World G).Sound ρ d ↔ w.Sound ρ d := by
  have hp : ({ w with runs := w.runs.set c a' } : World G).points ρ d = w.points ρ d := by
    funext b j; simp only [World.points, holds_set w c a a' h hs hr ho hh h2]
  have hq : ({ w with runs := w.runs.set c a' } : World G).pointsK d = w.pointsK d := by
    funext b j; simp only [World.pointsK, holds_set w c a a' h hs hr ho hh h2]
  simp only [World.Sound, World.dealt, hp, hq]
end MoulinMajority.Adaptive.Stop
