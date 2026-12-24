import RimeCapped.Levers.Proof.Any.Rejection.Plans
/-! # Consequences of records in order, and counts of names -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} {A : Mat} {g : Seed → Out} {key : Key G} {t : Shared G}

theorem mem_names {n : Name G} : n ∈ names G ↔ n.1 ∉ G.C.1 ∧ n.2 < G.ρ.Qa := by simp [names]
theorem mem_members {T : Crew G} {n : Name G} : n ∈ members T ↔ n.1 ∈ T.S.honest ∧ T.num n.1 = n.2 := by
  simp only [members, List.mem_map, mem_toList]
  exact ⟨by rintro ⟨l, hl, rfl⟩; exact ⟨hl, rfl⟩, fun h => ⟨n.1, h.1, Prod.ext rfl h.2⟩⟩
theorem members_nodup (T : Crew G) : (members T).Nodup := (nodup_toList _).map fun _ _ e => congrArg Prod.fst e
theorem length_members (T : Crew G) : (members T).length = #T.S.honest := by simp [members]
theorem card_holders (F : Fit G κ ℓ) : #(univ \ G.C.1) = holders G := by
  rw [card_univ_sdiff, G.C.2, Fintype.card_fin, holders]; have := F.sizes; omega
theorem card_names (F : Fit G κ ℓ) : #(names G) = holders G * G.ρ.Qa := by rw [names, card_product, card_holders F, card_range]
theorem honest_nonempty (F : Fit G κ ℓ) (S : Signers G) : S.honest.Nonempty := by
  rw [Signers.honest, sdiff_nonempty]
  intro h; have := card_le_card h; rw [S.2, G.C.2] at this; have := F.sizes.1; omega
theorem card_honest (F : Fit G κ ℓ) (S : Signers G) : #S.honest ∈ Icc 1 (most G) :=
  mem_Icc.2 ⟨(honest_nonempty F S).card_pos, le_min ((card_le_card sdiff_subset).trans S.2.le)
    ((card_le_card (sdiff_subset_sdiff (subset_univ _) subset_rfl)).trans (card_holders F).le)⟩
section
variable {β γ : Type} (s : Record G β γ) (n : Name G) (slot : ℕ) (join : Option (Join G)) (l : G.ρ.Low) (keys : G.ρ.Keys) (v : β) (w : γ)
theorem drawn_attempts (m : Name G) : (s.drawn n slot join l keys v w).attempts m =
    (update s.attempts n (some ⟨slot, none, .drawn, none, v⟩) m).map fun u =>
      if ∃ x ∈ join, m.1 ∈ x.S.honest ∧ m.2 = x.num m.1 then { u with team := some n } else u := by
  cases join <;> simp [Record.drawn, Record.put]
theorem drawn_teams : (s.drawn n slot join l keys v w).teams =
    join.elim s.teams fun x => update s.teams n (some ⟨x.S, x.num, l + x.base, x.offsets, keys, none, w⟩) := by cases join <;> rfl
end

namespace Wf
variable (W : Wf key t)
include W
theorem next_none (i : Party G) : t.log.attempts (t.next i) = none := by
  rcases h : t.log.attempts (t.next i) with _ | u
  · rfl
  · exact absurd (W.named _ u h).2 (lt_irrefl _)
theorem leader {m T} (h : t.log.teams m = some T) : ∃ u, t.log.attempts m = some u ∧ u.team = some m := by
  obtain ⟨a, b, c⟩ := W.member m T h
  simpa only [b] using c _ a
theorem next_team (i : Party G) : t.log.teams (t.next i) = none := by
  rcases h : t.log.teams (t.next i) with _ | T
  · rfl
  · obtain ⟨u, hu, -⟩ := W.leader h; rw [W.next_none] at hu; cases hu
theorem next_not_taken (i : Party G) : t.next i ∉ t.taken := fun h => by
  obtain ⟨u, -, -, hu, -⟩ := W.taken _ h; rw [W.next_none] at hu; cases hu
theorem next_mem {i slot join} (h : t.MayDraw i slot join) : t.next i ∈ names G :=
  mem_names.2 ⟨fun c => by simpa [W.holder i c] using h.2.1.2, h.2.1.1⟩
theorem teams_mem {m T} (h : t.log.teams m = some T) : m ∈ names G := by obtain ⟨u, hu, -⟩ := W.leader h; exact (W.named _ u hu).1
theorem not_taken {n u} (h : t.log.attempts n = some u) (hs : u.stage ≠ .answered) : n ∉ t.taken := fun c => by
  obtain ⟨u', m, T, a, b, d, e⟩ := W.taken _ c
  obtain ⟨T', d', x, y⟩ := W.team n u' m a b
  obtain rfl : T = T' := Option.some.inj (d.symm.trans d')
  obtain ⟨u'', p, q⟩ := e _ x
  rw [y, h] at p
  exact hs (Option.some.inj p ▸ q)
theorem view_eq {n u} (h : t.log.attempts n = some u) (hs : u.stage ≠ .answered) : t.view n = Try.view u := by
  rw [Shared.view, if_neg (W.not_taken h hs), h]; rfl
/-- An attempt with a team is a member of this team alone. -/
theorem team_of {n m T} (h : t.log.teams m = some T) (hn : n ∈ members T) : ∃ u, t.log.attempts n = some u ∧ u.team = some m := by
  obtain ⟨a, b⟩ := mem_members.1 hn
  simpa only [b] using (W.member m T h).2.2 _ a
theorem aimed_self {n u s T I y} (h : t.Aimed n u s T I y) : n ∈ members T ∧ ∀ v, u.kept = some v → v.I = I := by
  obtain ⟨a, -, ⟨m, b, c⟩, d, -⟩ := h
  obtain ⟨T', c', x, z⟩ := W.team n u m a b
  obtain rfl : T = T' := Option.some.inj (c.symm.trans c')
  refine ⟨mem_members.2 ⟨x, z⟩, fun v hv => ?_⟩
  obtain ⟨u', v', p, q, r, -⟩ := W.aimed m T I y c d _ x
  rw [z, a] at p
  obtain rfl := Option.some.inj p
  exact Option.some.inj (hv.symm.trans q) ▸ r
/-- At the last response each member has its flag set and is not yet taken. -/
theorem release_view {n u T I} (h : (Plan.release n u T I).Valid key t) : ∀ l ∈ T.S.honest, ∃ u', t.log.attempts (l, T.num l) = some u' ∧
    u'.stage ∈ [.flagged, .answered] ∧ t.view (l, T.num l) = .flagged I u'.val.w T.val (key.rest l T.S) ∧ G.ρ.admits I T.val ∧
    nu I T.val (key.rest l T.S) ≤ G.ρ.level G.ρ.Z ∧ (l, T.num l) ∉ t.taken := by
  intro l hl
  obtain ⟨⟨y, am⟩, -, others⟩ := h
  have me := (W.aimed_self am).1
  obtain ⟨a, st, ⟨m, b, c⟩, d, -⟩ := am
  obtain ⟨u', p, q⟩ := (W.member m T c).2.2 l hl
  have s : u'.stage ∈ [.flagged, .answered] := by
    by_cases e : l = n.1
    · subst e; rw [(mem_members.1 me).2, a] at p; simp [← Option.some.inj p, st]
    · obtain ⟨u'', p', q'⟩ := others l (mem_erase.2 ⟨e, hl⟩)
      obtain rfl : u' = u'' := Option.some.inj (p.symm.trans p'); simp [q']
  have nt : (l, T.num l) ∉ t.taken := fun k => by
    obtain ⟨u₁, m₁, T₁, a₁, b₁, c₁, e₁⟩ := W.taken _ k
    obtain rfl : u' = u₁ := Option.some.inj (p.symm.trans a₁)
    obtain rfl : m = m₁ := Option.some.inj (q.symm.trans b₁)
    obtain rfl : T = T₁ := Option.some.inj (c.symm.trans c₁)
    obtain ⟨u₂, x, z⟩ := e₁ _ (mem_members.1 me).1
    rw [(mem_members.1 me).2, a] at x
    rw [← Option.some.inj x, st] at z; cases z
  obtain ⟨T', I', y', am', ad, sh, hc, hx⟩ := W.flagged _ u' p s
  have am'' := am'
  obtain ⟨-, -, ⟨m', b', c'⟩, d', k⟩ := am'
  obtain rfl : m = m' := Option.some.inj (q.symm.trans b')
  obtain rfl : T = T' := Option.some.inj (c.symm.trans c')
  obtain ⟨rfl, rfl⟩ : I = I' ∧ y = y' := Prod.mk.inj (Option.some.inj (d.symm.trans d'))
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 k
  refine ⟨u', p, s, ?_, ad, sh, nt⟩
  rw [Shared.view, if_neg nt, p, Option.elim_some, Try.view, hv, ← (W.aimed_self am'').2 v hv, ← hc, ← hx]
  rcases List.mem_pair.1 s with e | e <;> rw [e]
end Wf
end RimeCapped.Levers.Any.Teams
