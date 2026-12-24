import RimeCapped.Levers.Proof.Any.Rejection.Facts
import RimeCapped.Proof.Any.Rejection.KeepsPut
/-! # Changes of one record keep the records in order -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open RimeCapped.Any.Teams (update_some)
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {t t' : Shared G}

namespace Wf
variable (W : Wf key t)
include W
/-- A state with the same records. -/
theorem same (ha : t'.log.attempts = t.log.attempts) (hT : t'.log.teams = t.log.teams) (hk : t'.taken = t.taken)
    (hb : ∀ i, (t.books i).att ≤ (t'.books i).att ∧ (i ∈ G.C.1 → (t'.books i).slots ⊆ (t.books i).slots)) : Wf key t' where
  holder i hi := subset_empty.1 (W.holder i hi ▸ (hb i).2 hi)
  named n u h := by rw [ha] at h; exact ⟨(W.named n u h).1, (W.named n u h).2.trans_le (hb _).1⟩
  team := by rw [ha, hT]; exact W.team
  member := by rw [ha, hT]; exact W.member
  untried := by rw [ha]; exact W.untried
  unkept := by rw [ha]; exact W.unkept
  kept := by rw [ha]; exact W.kept
  offset := by rw [ha, hT]; exact W.offset
  aimed := by rw [ha, hT]; exact W.aimed
  fit := by rw [hT]; exact W.fit
  flagged := by unfold Shared.Aimed; rw [ha, hT]; exact W.flagged
  taken := by rw [ha, hT, hk]; exact W.taken
/-- The record of one attempt that has not answered changes, and its team stays. -/
theorem put {n : Name G} {u u' : Try G} (hu : t.log.attempts n = some u) (hs : u.stage ≠ .answered) (ht : u'.team = u.team)
    (h1 : u'.stage ≠ .drawn) (h2 : u'.stage = .dropped → u'.kept = none)
    (h3 : u'.stage ∈ [.kept, .shown, .flagged, .answered] → u'.kept.isSome)
    (h4 : ∀ v e m T, u'.kept = some v → v.e = some e → u.team = some m → t.log.teams m = some T → ∃ o, offer T.offsets T.x T.keys e = some (o, v.I))
    (h5 : ∀ m T I y, u.team = some m → t.log.teams m = some T → T.aim = some (I, y) →
      ∃ v, u'.kept = some v ∧ v.I = I ∧ u'.stage ∈ [.shown, .flagged, .answered, .done])
    (h6 : u'.stage ∈ [.flagged, .answered] → ∃ m T I y, u.team = some m ∧ t.log.teams m = some T ∧ T.aim = some (I, y) ∧ G.ρ.admits I T.val ∧
      nu I T.val (key.rest n.1 T.S) ≤ G.ρ.level G.ρ.Z ∧ u'.val.c = T.val ∧ u'.val.x = key.rest n.1 T.S) :
    Wf key { t with log := t.log.put n u' } where
  holder := W.holder
  named n' v h := by
    rcases update_some h with ⟨rfl, -⟩ | ⟨-, h⟩
    exacts [W.named _ _ hu, W.named _ _ h]
  team n' v m h e := by
    rcases update_some h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    exacts [W.team _ _ m hu (ht ▸ e), W.team _ _ m h e]
  member m T h := by
    obtain ⟨a, b, c⟩ := W.member m T h
    refine ⟨a, b, fun l hl => ?_⟩
    obtain ⟨v, p, q⟩ := c l hl
    by_cases e : (l, T.num l) = n
    · rw [e, hu] at p
      exact ⟨u', e ▸ update_self .., ht.trans (Option.some.inj p ▸ q)⟩
    · exact ⟨v, (update_of_ne e ..).trans p, q⟩
  untried n' v h s := by
    rcases update_some h with ⟨-, rfl⟩ | ⟨-, h⟩
    exacts [absurd s h1, W.untried _ _ h s]
  unkept n' v h s := by
    rcases update_some h with ⟨-, rfl⟩ | ⟨-, h⟩
    exacts [h2 ((List.mem_pair.1 s).resolve_left h1), W.unkept _ _ h s]
  kept n' v h s := by
    rcases update_some h with ⟨-, rfl⟩ | ⟨-, h⟩
    exacts [h3 s, W.kept _ _ h s]
  offset n' v k e m T h a b c d := by
    rcases update_some h with ⟨-, rfl⟩ | ⟨-, h⟩
    exacts [h4 k e m T a b (ht ▸ c) d, W.offset _ _ k e m T h a b c d]
  aimed m T I y h a l hl := by
    obtain ⟨v, k, p, q⟩ := W.aimed m T I y h a l hl
    by_cases e : (l, T.num l) = n
    · obtain ⟨v', p', q'⟩ := (W.member m T h).2.2 l hl
      rw [e, hu] at p'
      obtain ⟨k', z⟩ := h5 m T I y (Option.some.inj p' ▸ q') h a
      exact ⟨u', k', e ▸ update_self .., z⟩
    · exact ⟨v, k, (update_of_ne e ..).trans p, q⟩
  fit := W.fit
  flagged n' v h s := by
    rcases update_some h with ⟨rfl, rfl⟩ | ⟨-, h'⟩
    · obtain ⟨m, T, I, y, a, b, c, z⟩ := h6 s
      exact ⟨T, I, y, ⟨h, rfl, ⟨m, ht.trans a, b⟩, c, h3 (by rcases List.mem_pair.1 s with e | e <;> simp [e])⟩, z⟩
    · obtain ⟨T, I, y, ⟨-, z⟩, z'⟩ := W.flagged _ _ h' s
      exact ⟨T, I, y, ⟨h, z⟩, z'⟩
  taken n' h := by
    obtain ⟨v, m, T, a, b, c, d⟩ := W.taken n' h
    have e : n' ≠ n := fun e => W.not_taken hu hs (e ▸ h)
    refine ⟨v, m, T, (update_of_ne e ..).trans a, b, c, fun l hl => ?_⟩
    obtain ⟨v', p, q⟩ := d l hl
    have e' : (l, T.num l) ≠ n := fun e' => by rw [e', hu] at p; exact hs (Option.some.inj p ▸ q)
    exact ⟨v', (update_of_ne e' ..).trans p, q⟩
/-- The team of an attempt before Reveal is not aimed. -/
theorem unaimed {n u m T I y} (hu : t.log.attempts n = some u) (hs : u.stage ∈ [.drawn, .dropped, .kept]) (a : u.team = some m)
    (b : t.log.teams m = some T) : T.aim ≠ some (I, y) := fun c => by
  obtain ⟨T', b', p, q⟩ := W.team n u m hu a
  obtain rfl : T = T' := Option.some.inj (b.symm.trans b')
  obtain ⟨u', -, x, -, -, z⟩ := W.aimed m T I y b c _ p
  rw [q, hu] at x
  obtain rfl := Option.some.inj x
  revert hs z; cases u.stage <;> simp
/-- A team whose members are all shown on the set I is aimed. -/
theorem aim {m T mu I ys os y c} (hT : t.log.teams m = some T) (no : T.aim = none) (hc : G.ρ.Fits c)
    (all : ∀ l ∈ T.S.honest, ∃ u v, t.log.attempts (l, T.num l) = some u ∧ u.kept = some v ∧ v.I = I ∧ u.stage = .shown) :
    Wf key (t.aimed m T mu I ys os (some (y, c - G.ρ.fixed))) where
  holder := W.holder
  named := W.named
  team n u m' h e := by
    obtain ⟨T', a, b⟩ := W.team n u m' h e
    by_cases c : m' = m
    · subst c; obtain rfl : T = T' := Option.some.inj (hT.symm.trans a); exact ⟨_, update_self .., b⟩
    · exact ⟨T', (update_of_ne c ..).trans a, b⟩
  member m' T' h := by
    rcases update_some h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    exacts [W.member _ T hT, W.member _ _ h]
  untried := W.untried
  unkept := W.unkept
  kept := W.kept
  offset n u v e m' T' h a b c d := by
    rcases update_some d with ⟨rfl, rfl⟩ | ⟨-, d⟩
    exacts [W.offset n u v e _ T h a b c hT, W.offset n u v e _ _ h a b c d]
  aimed m' T' I' y' h a l hl := by
    rcases update_some h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj a)
      obtain ⟨u, v, p, q, r, s⟩ := all l hl
      exact ⟨u, v, p, q, r, by simp [s]⟩
    · exact W.aimed _ _ _ _ h a l hl
  fit m' T' h a := by
    rcases update_some h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    exacts [⟨c, hc, rfl⟩, W.fit _ _ h a]
  flagged n u h s := by
    obtain ⟨T', I', y', ⟨a, b, ⟨m', c, d⟩, e, f⟩, z⟩ := W.flagged n u h s
    have ne : m' ≠ m := fun x => by rw [x, hT] at d; rw [← Option.some.inj d, no] at e; cases e
    exact ⟨T', I', y', ⟨a, b, ⟨m', c, (update_of_ne ne ..).trans d⟩, e, f⟩, z⟩
  taken n h := by
    obtain ⟨u, m', T', a, b, c, d⟩ := W.taken n h
    by_cases e : m' = m
    · subst e; obtain rfl : T = T' := Option.some.inj (hT.symm.trans c); exact ⟨u, _, _, a, b, update_self .., d⟩
    · exact ⟨u, m', T', a, b, (update_of_ne e ..).trans c, d⟩
/-- The members of a team that has answered are taken. -/
theorem take {m T} (hT : t.log.teams m = some T) (all : ∀ l ∈ T.S.honest, ∃ u, t.log.attempts (l, T.num l) = some u ∧ u.stage = .answered) :
    Wf key { t with taken := members T ++ t.taken } := { W with
  taken := fun n h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨u, a, b⟩ := W.team_of hT h
      exact ⟨u, m, T, a, b, hT, all⟩
    · exact W.taken n h }
end Wf
end RimeCapped.Levers.Any.Teams
