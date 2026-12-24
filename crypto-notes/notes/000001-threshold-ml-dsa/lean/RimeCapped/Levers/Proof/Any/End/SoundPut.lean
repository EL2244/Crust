import RimeCapped.Levers.Proof.Any.End.Terms
import RimeCapped.Proof.End.Unwrite
/-! # Any T of N: a new stage of an attempt and the aim of a team keep the invariant -/
noncomputable section
namespace RimeCapped.Levers.Any.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro hro_some hro_none mem_hro Loaded ball)
open Levers.End (Tidy fill fill_off len_input ball_update)
open scoped ENNReal
variable {G : Sharing} {S : Source G} {u : Joint S} {T : Table}

theorem Grows.loaded {y T'} (h : Grows T y T') (l : Loaded T) : Loaded T' := by
  obtain rfl | ⟨-, o, rfl⟩ := h
  exacts [l, l.update _ _]
theorem Grows.table {y T'} (h : Grows T y T') {met : List Bytes} (l : ∀ z, z.length ≠ 48 → (T z).isSome → z ∈ met) :
    ∀ z, z.length ≠ 48 → (T' z).isSome → z ∈ y :: met := fun z hz hs => by
  by_cases e : z = y
  · exact e ▸ List.mem_cons_self
  · refine List.mem_cons_of_mem _ (l z hz ?_)
    obtain rfl | ⟨-, o, rfl⟩ := h
    exacts [hs, by simpa only [update_of_ne e] using hs]
theorem update_some {α β : Type} [DecidableEq α] {f : α → Option β} {n k : α} {v w : β} (h : update f n (some v) k = some w) :
    k = n ∧ w = v ∨ k ≠ n ∧ f k = some w := by
  by_cases e : k = n
  · subst e; rw [update_self] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [update_of_ne e] at h; exact .inr ⟨e, h⟩

/-- The attempt n moves to another stage, and the box keeps its counts, arms and leads. -/
theorem Sound.put (h : Sound (u, T)) {n : Name G} {v v' : Attempt G} {fl : List Bytes} {b : Box.State S}
    (hv : u.s.log.attempts n = some v) (ht : v'.team = v.team) (ha : v.stage ≠ .answered)
    (hb : ∀ i, (b.books i).att = (u.b.books i).att) (hsub : ∀ y ∈ u.s.log.flagged, y ∈ fl)
    (hfl : ∀ m t z, u.s.log.teams m = some t → t.aim = some z → Member t n → Sent v'.stage →
      (∀ n', Member t n' → n' ≠ n → ∃ w, u.s.log.attempts n' = some w ∧ Sent w.stage) → z.2 ∈ fl)
    (harm : ∀ m y, b.armed m = some y → ∃ y0, u.b.armed m = some y0 ∧ y.arm = y0.arm ∧ y.plan = y0.plan)
    (hent : ∀ k e, b.entries k = some e → ∃ e0, u.b.entries k = some e0 ∧ e.lead = e0.lead ∧
      (e.responded → e0.responded ∨ k = n ∧ v'.stage = .answered)) :
    Sound (⟨{ u.s with log := { u.s.log with attempts := update u.s.log.attempts n (some v'), flagged := fl } }, u.owner, b⟩, T) := by
  have back {k w} (hw : update u.s.log.attempts n (some v') k = some w) : ∃ w0, u.s.log.attempts k = some w0 ∧ w.team = w0.team := by
    obtain ⟨rfl, rfl⟩ | ⟨-, e⟩ := update_some hw
    exacts [⟨v, hv, ht⟩, ⟨w, e, rfl⟩]
  have forth {k w0} (hw : u.s.log.attempts k = some w0) : ∃ w, update u.s.log.attempts n (some v') k = some w ∧ w.team = w0.team := by
    by_cases e : k = n
    · subst e; cases hv.symm.trans hw; exact ⟨v', update_self .., ht⟩
    · exact ⟨w0, (update_of_ne e _ _).trans hw, rfl⟩
  refine ⟨h.loaded, h.table, fun k w hw => ?_, fun k w m hw e => ?_, fun m t e => ⟨(h.member m t e).1, fun k hk => ?_⟩,
    h.written, fun m t z h1 h2 all => ?_, fun m y e => ?_, fun k e m h1 h2 => ?_, fun m y e => ?_, fun k e h1 h2 => ?_⟩
  · obtain ⟨w0, h0, -⟩ := back hw
    exact (h.drawn k w0 h0).trans_eq (hb _).symm
  · obtain ⟨w0, h0, e0⟩ := back hw
    exact h.team k w0 m h0 (e0.symm.trans e)
  · obtain ⟨w0, h0, e0⟩ := (h.member m t e).2 k hk
    obtain ⟨w, hw, e'⟩ := forth h0
    exact ⟨w, hw, e'.trans e0⟩
  · have old (k) (hk : Member t k) (ne : k ≠ n) : ∃ w, u.s.log.attempts k = some w ∧ Sent w.stage := by
      obtain ⟨w, hw, s⟩ := all k hk
      exact ⟨w, (update_of_ne ne _ _).symm.trans hw, s⟩
    by_cases hn : Member t n
    · obtain ⟨w, hw, s⟩ := all n hn
      cases (update_self ..).symm.trans hw
      exact hfl m t z h1 h2 hn s old
    · exact hsub _ (h.flagged m t z h1 h2 fun k hk => old k hk fun e => hn (e ▸ hk))
  · obtain ⟨y0, h0, -, e0⟩ := harm m y e
    exact e0.trans (h.plan m y0 h0)
  · obtain ⟨e0, h0, l, -⟩ := hent k e h1
    obtain ⟨w0, hw, e1⟩ := h.lead k e0 m h0 (l.symm.trans h2)
    obtain ⟨w, hw, e'⟩ := forth hw
    exact ⟨w, hw, e'.trans e1⟩
  · obtain ⟨y0, h0, e0, -⟩ := harm m y e
    rw [e0]; exact h.armed m y0 h0
  · obtain ⟨e0, h0, -, r⟩ := hent k e h1
    obtain r' | ⟨rfl, r'⟩ := r h2
    · obtain ⟨w, hw, s⟩ := h.responded k e0 h0 r'
      have ne : k ≠ n := by rintro rfl; cases hv.symm.trans hw; exact ha s
      exact ⟨w, (update_of_ne ne _ _).trans hw, s⟩
    · exact ⟨v', update_self .., r'⟩

section Aimed
variable {n : Name G} {z : Aiming G} {t : Team G} {p : Option (Bytes × Out)} {y : Bytes}
theorem written_aimed (hp : ∀ w ∈ p, ∃ j, z.y j = w.1) (h : ∀ j, z.y j ≠ y) : (u.aimed n z t p).s.written y = u.s.written y := by
  rcases p with _ | w
  · rfl
  · obtain ⟨j, e⟩ := hp w rfl
    exact update_of_ne (e ▸ (h j).symm) _ _
theorem owner_off (h : ∀ j, z.y j ≠ y) : (u.aimed n z t p).owner y = u.owner y := if_neg fun ⟨j, e⟩ => h j e
theorem owner_on (j) : (u.aimed n z t p).owner (z.y j) = some z.m := if_pos ⟨j, rfl⟩
theorem owner_aimed {m} (hm : z.m ≠ m) (h : (u.aimed n z t p).owner y = some m) : (∀ j, z.y j ≠ y) ∧ u.owner y = some m := by
  have e (j) : z.y j ≠ y := by rintro rfl; exact hm (Option.some.inj ((owner_on j).symm.trans h))
  exact ⟨e, (owner_off e).symm.trans h⟩
theorem met_on (j) : z.y j ∈ (u.aimed n z t p).s.met := List.mem_append_left _ (List.mem_ofFn.2 ⟨j, rfl⟩)
theorem met_off (h : y ∈ u.s.met) : y ∈ (u.aimed n z t p).s.met := List.mem_append_right _ h
theorem member_team {q coins k} : Member (z.team q coins) k ↔ Member z.t k := by cases q <;> rfl
end Aimed
/-- The team is aimed, while the flag of its member n was not sent. -/
theorem Sound.aim (h : Sound (u, T)) {n aim z} (hz : aiming u.s.log n aim = some z) (q coins os) {p : Option (Bytes × Out)}
    (hp : ∀ w ∈ p, ∃ j, z.y j = w.1) : Sound (u.aimed n z (z.team q coins) p, fill T z.y os) := by
  obtain ⟨h1, h2, h3, ht, ha, len, -⟩ := aiming_some hz
  have s : ¬ Sent ({ z.v with stage := .shown } : Attempt G).stage := by simp [Sent]
  have h' := h.put (v' := { z.v with stage := .shown }) (b := u.b) h1 rfl (by intro e; simp [e] at h2) (fun _ => rfl) (fun _ => id)
    (fun _ _ _ _ _ _ f => (s f).elim) (fun _ y e => ⟨y, e, rfl, rfl⟩) fun _ e he => ⟨e, he, rfl, .inl⟩
  refine ⟨fun y hy => ?_, fun y hy hs => ?_, h'.drawn, fun k w m' hw e => ?_, fun k t' e => ?_, fun y hy => ?_, fun k t' x e1 e2 all => ?_,
    h.plan, h'.lead, fun k x e => ?_, h'.responded⟩
  · exact (congrArg Option.isSome (fill_off (fun j e => len_input len _ ((congrArg List.length e).trans hy)) T os)).trans (h.loaded y hy)
  · by_cases ey : ∃ j, z.y j = y
    · obtain ⟨j, rfl⟩ := ey; exact met_on (u := u) (t := z.t) (p := p) (n := n) j
    · exact List.mem_append_right _ (h.table y hy ((congrArg Option.isSome (fill_off (fun j e => ey ⟨j, e⟩) T os)).symm.trans hs))
  · obtain ⟨t', e1, e2⟩ := h'.team k w m' hw e
    by_cases e' : m' = z.m
    · subst e'; cases ht.symm.trans e1; exact ⟨_, update_self .., member_team.2 e2⟩
    · exact ⟨t', (update_of_ne e' _ _).trans e1, e2⟩
  · obtain ⟨rfl, rfl⟩ | ⟨-, e⟩ := update_some e
    exacts [⟨member_team.2 (h'.member _ z.t ht).1, fun k hk => (h'.member _ z.t ht).2 k (member_team.1 hk)⟩, h'.member k t' e]
  · by_cases ey : ∃ j, z.y j = y
    · obtain ⟨j, rfl⟩ := ey
      exact ⟨met_on j, by rw [owner_on]; rfl, z.x.mu, List.mem_cons_self, _, rfl⟩
    · have ne (j) (e : z.y j = y) := ey ⟨j, e⟩
      obtain ⟨e1, e2, mu, e3, e4⟩ := h.written y (written_aimed hp ne ▸ hy)
      exact ⟨met_off e1, (owner_off ne).symm ▸ e2, mu, List.mem_cons_of_mem _ e3, e4⟩
  · obtain ⟨rfl, rfl⟩ | ⟨-, e⟩ := update_some e1
    · obtain ⟨t', e3, e4⟩ := h.team n z.v _ h1 h3
      cases ht.symm.trans e3
      obtain ⟨w, hw, s'⟩ := all n (member_team.2 e4)
      cases (update_self ..).symm.trans hw; exact (s s').elim
    · exact h'.flagged k t' x e e2 all
  · obtain ⟨t', e1, e2⟩ := h.armed k x e
    by_cases e' : k = z.m
    · subst e'; cases ht.symm.trans e1; exact ⟨_, update_self .., fun k hk => e2 k (member_team.1 hk)⟩
    · exact ⟨t', (update_of_ne e' _ _).trans e1, e2⟩
end RimeCapped.Levers.Any.End
