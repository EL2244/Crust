import SeedEngine.Proof.Game.MidPlainKeep
/-! A run changes its private replies, its entries or its phase, and nothing else. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

/-- The run with other private replies and entries. -/
def Past.alter (h : Past G) (g : (p : G.Place) → Option (G.kind (G.sort p)).V) (en : ℕ → Option G.Entry) : Past G :=
  { h with L := { h.L with got := g }, entry := en }

namespace Plain

theorem set_self (k : Past G) : (Γ.set i n k).hist i n = some k := put_self _ _ _ _
theorem set_ne (k : Past G) (ne : ¬ (j = i ∧ n' = n)) : (Γ.set i n k).hist j n' = Γ.hist j n' := put_ne _ _ ne

theorem forth (hh : Γ.hist i n = some h) (g en) {k : Past G} (hk : Γ.hist j n' = some k) :
    ∃ g' en', (Γ.set i n (h.alter g en)).hist j n' = some (k.alter g' en') := by
  by_cases e : j = i ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := e
    rw [hh] at hk; cases hk
    exact ⟨g, en, set_self _⟩
  · exact ⟨k.L.got, k.entry, by rw [set_ne _ e, hk]; rfl⟩

theorem back (hh : Γ.hist i n = some h) {g en} {k' : Past G} (hk : (Γ.set i n (h.alter g en)).hist j n' = some k') :
    ∃ k g' en', Γ.hist j n' = some k ∧ k' = k.alter g' en' := by
  by_cases e : j = i ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := e
    rw [set_self] at hk; cases hk
    exact ⟨h, g, en, hh, rfl⟩
  · rw [set_ne _ e] at hk
    exact ⟨k', k'.L.got, k'.entry, hk, rfl⟩

/-- The state with a new phase of one run. -/
def moved (m : Mid G) (i : G.H) (n : ℕ) (c : G.Mirror) (st : G.Stand) (w : Option (G.Program × G.Dg)) : Mid G :=
  ({ m.1 with runs := put m.1.runs i n c },
    m.2.1.setF { m.2.1.F with stand := put m.2.1.F.stand i n st, went := put m.2.1.F.went i n w }, m.2.2)

theorem alter (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hno : m.1.runs i n ≠ .over) (g en c st w)
    (hp : pend = none ∨ pend = some (i, n))
    (hr : ∀ B T, m.2.1.F.records h.rid = some B → m.1.tracks h.rid = some T → RunOk X m none i n h B T →
      RunOk X (moved m i n c st w) pend i n (h.alter g en) B T) :
    Inv X M (moved m i n c st w) (Γ.set i n (h.alter g en)) pend := by
  have away {j n'} (e : ¬ (j = i ∧ n' = n)) : pend ≠ some (j, n') := by
    rcases hp with rfl | rfl
    · nofun
    · intro k; cases k; exact e ⟨rfl, rfl⟩
  have gone {j n'} (e : Γ.hist j n' = none) : (Γ.set i n (h.alter g en)).hist j n' = none := by
    rw [set_ne _ (by rintro ⟨rfl, rfl⟩; rw [hh] at e; cases e), e]
  have closed {rid y} (k : Closed m Γ rid y) : Closed (moved m i n c st w) (Γ.set i n (h.alter g en)) rid y := by
    obtain ⟨j, n', k, a, b⟩ := k
    obtain ⟨g', en', a'⟩ := forth hh g en a
    exact ⟨j, n', _, a', b⟩
  refine ⟨{ hs.base with salt := fun j a e => ?_, once := fun j n₁ n₂ k₁ k₂ e₁ e₂ e => ?_ }, fun j n' k hk => ?_,
    fun j n' hk => ?_, fun rid B hB => ?_, hs.blank, fun r d j => (hs.sent r d j).trans ⟨?_, ?_⟩,
    fun d j => (hs.told d j).trans ⟨?_, ?_⟩, hs.made, hs.holds⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs.base.salt j a e
    refine ⟨a1, a2, a3, a4, gone a5, fun n' k hk => ?_⟩
    obtain ⟨k, g', en', b, rfl⟩ := back hh hk
    exact a6 n' k b
  · obtain ⟨k₁, _, _, b₁, rfl⟩ := back hh e₁
    obtain ⟨k₂, _, _, b₂, rfl⟩ := back hh e₂
    exact hs.base.once j n₁ n₂ k₁ k₂ b₁ b₂ e
  · by_cases e : j = i ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := e
      rw [set_self] at hk; cases hk
      obtain ⟨B, T, hB, hT, k⟩ := hs.run _ _ h hh
      exact ⟨B, T, hB, hT, hr B T hB hT k⟩
    · rw [set_ne _ e] at hk
      obtain ⟨B, T, hB, hT, b⟩ := hs.run _ _ k hk
      refine ⟨B, T, hB, hT, { b with
        count := ?_
        joined := fun a => b.joined (a.imp_right fun a => absurd a (away e))
        state := ?_
        went := ?_ }⟩
      · rw [if_neg (away e)]; simpa using b.count
      · have := b.state
        simp only [moved, put_ne _ _ e, away e]
        simpa using this
      · simp only [moved, put_ne _ _ e]; exact b.went
  · have e : ¬ (j = i ∧ n' = n) := by rintro ⟨rfl, rfl⟩; rw [set_self] at hk; cases hk
    rw [set_ne _ e] at hk
    obtain ⟨a1, a2, a3, -⟩ := hs.idle j n' hk
    simp only [moved, put_ne _ _ e]
    exact ⟨a1, a2, a3, away e⟩
  · obtain ⟨T, hT, k⟩ := hs.name rid B hB
    refine ⟨T, hT, { k with
      started := fun j => ⟨(k.started j).1.trans ⟨?_, ?_⟩, (k.started j).2⟩
      stage := ⟨k.stage.1, k.stage.2.1, k.stage.2.2.1, k.stage.2.2.2.1, k.stage.2.2.2.2.imp_right ?_⟩
      main := k.main.imp_right ?_
      doom := fun a => (k.doom a).imp_left ?_
      recorded := fun y b a => (k.recorded y b a).imp_right (Or.imp_left closed)
      first := fun d ys e => ?_ }⟩
    · rintro ⟨n', u, a, b⟩
      obtain ⟨g', en', a'⟩ := forth hh g en a
      exact ⟨n', _, a', b⟩
    · rintro ⟨n', u, a, b⟩
      obtain ⟨u, _, _, a', rfl⟩ := back hh a
      exact ⟨n', u, a', b⟩
    · rintro ⟨j, n', u, a, b⟩
      obtain ⟨g', en', a'⟩ := forth hh g en a
      exact ⟨j, n', _, a', b⟩
    · rintro ⟨j, n', u, a, b⟩
      obtain ⟨g', en', a'⟩ := forth hh g en a
      exact ⟨j, n', _, a', b⟩
    · rintro ⟨j, n', u, r, a, b⟩
      obtain ⟨g', en', a'⟩ := forth hh g en a
      exact ⟨j, n', _, r, a', b⟩
    · obtain ⟨v, a1, a2, a3, a4, a5, a6, ⟨j, n', u, out, b1, b2, b3, b4⟩, a8⟩ := k.first d ys e
      have ne : ¬ (j = i ∧ n' = n) := by rintro ⟨rfl, rfl⟩; exact hno b3
      exact ⟨v, a1, a2, a3, a4, a5, a6, ⟨j, n', u, out, by rw [set_ne _ ne]; exact b1, b2,
        by simp only [moved, put_ne _ _ ne]; exact b3, by simp only [moved, put_ne _ _ ne]; exact b4⟩, a8⟩
  · rintro ⟨n', u, a, b⟩
    obtain ⟨g', en', a'⟩ := forth hh g en a
    exact ⟨n', _, a', b⟩
  · rintro ⟨n', u, a, b⟩
    obtain ⟨u, _, _, a', rfl⟩ := back hh a
    exact ⟨n', u, a', b⟩
  · rintro ⟨n', u, a, b⟩
    obtain ⟨g', en', a'⟩ := forth hh g en a
    exact ⟨n', _, a', b⟩
  · rintro ⟨n', u, a, b⟩
    obtain ⟨u, _, _, a', rfl⟩ := back hh a
    exact ⟨n', u, a', b⟩

theorem alter_matches (hh : Γ.hist i n = some h) (g en c st w) (he : ∀ r, r ≠ 0 → r ≤ h.sent → en r = h.entry r) (u : G.Table) :
    Matches X (moved m i n c st w) (Γ.set i n (h.alter g en)) u ↔ Matches X m Γ u := by
  constructor
  · intro k j n' a ha
    by_cases e : j = i ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := e
      rw [hh] at ha; cases ha
      obtain ⟨k1, k2, k3⟩ := k j n' _ (set_self _)
      exact ⟨k1, fun b B hB y x c1 c2 c3 c4 => k2 b B hB y x c1 c2 c3 ((he _ c1 c2).trans c4), k3⟩
    · exact k j n' a (by rw [set_ne _ e]; exact ha)
  · intro k j n' a ha
    by_cases e : j = i ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := e
      rw [set_self] at ha; cases ha
      obtain ⟨k1, k2, k3⟩ := k j n' _ hh
      exact ⟨k1, fun b B hB y x c1 c2 c3 c4 => k2 b B hB y x c1 c2 c3 ((he _ c1 c2).symm.trans c4), k3⟩
    · exact k j n' a (by rw [set_ne _ e] at ha; exact ha)

theorem realRun_moved (k : Past G) (c : G.Copy) (st w) :
    realRun (moved m i n (.live c) st w) (Γ.set i n k) = put (realRun m Γ) i n (.live k.L) := by
  funext j n'
  by_cases e : j = i ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := e
    simp only [realRun, moved, put_self, set_self]
  · simp only [realRun, moved, put_ne _ _ e, set_ne _ e]

theorem put_same {β : Type} (s : G.H → ℕ → β) (i : G.H) (n : ℕ) : put s i n (s i n) = s := by simp [put]

end Plain

end SeedEngine.Proof.Game
