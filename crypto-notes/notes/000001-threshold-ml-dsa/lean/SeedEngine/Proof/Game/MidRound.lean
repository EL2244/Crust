import SeedEngine.Proof.Game.MidRoundEq
import SeedEngine.Proof.Game.MidRoundOwn
import SeedEngine.Proof.Game.MidRoundOther
import SeedEngine.Proof.Game.MidRoundName
/-! A preparer sends a round: the invariant. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {n : ℕ} {h : Past G} {B : G.Record} {T : G.Track} {y : G.Entry}
  {hit : Bool → Prop} {u' : G.Msg} {w : G.Replies} {z : ℕ → G.K.Λ} {pt : ℕ → G.K.Λ × G.K.Λ}

/-- Each run after the round comes from a run before it, with the same request and view. -/
theorem new_hist_back {j : G.H} {k : ℕ} {g : Past G} (_hh : Γ.hist i n = some h)
    (e : (newGhost m Γ i n h B T y u' w pt).hist j k = some g) :
    (j = i ∧ k = n ∧ g = h.after (.round (newMsg m i h B T y u' w pt))) ∨ (¬ (j = i ∧ k = n) ∧ Γ.hist j k = some g) := by
  rw [new_hist] at e
  split_ifs at e with a
  · exact .inl ⟨a.1, a.2, (Option.some.inj e).symm⟩
  · exact .inr ⟨a, e⟩

theorem new_base (c : At X M m Γ i n h B T y) :
    Base X (newMid m i n h B T hit y u' w z pt m.2.2) (newGhost m Γ i n h B T y u' w pt) := by
  have b := c.hs.base
  have back : ∀ j k g, (newGhost m Γ i n h B T y u' w pt).hist j k = some g →
      ∃ g', Γ.hist j k = some g' ∧ g'.L.req = g.L.req := fun j k g e => by
    rcases new_hist_back c.hh e with ⟨rfl, rfl, rfl⟩ | ⟨-, e⟩
    exacts [⟨h, c.hh, rfl⟩, ⟨g, e, rfl⟩]
  refine ⟨b.good, b.fit, b.fair, ?_, ?_, fun j a e => ?_, fun j k k' g g' e e' s => ?_, ?_, ?_⟩
  · rw [new_F, rFunc_known]; exact b.known
  · rw [new_streams]; exact b.marked
  · rw [new_F, rFunc_salt] at e
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := b.salt j a e
    refine ⟨h1, h2, h3, h4, ?_, fun k g e => ?_⟩
    · rw [new_F, rFunc_count, new_hist, if_neg, h5]
      rintro ⟨rfl, e'⟩
      rw [e', c.hh] at h5; cases h5
    · obtain ⟨g', e', s⟩ := back _ _ _ e
      rw [← s]; exact h6 k g' e'
  · obtain ⟨a, ea, sa⟩ := back _ _ _ e
    obtain ⟨a', ea', sa'⟩ := back _ _ _ e'
    exact b.once j k k' a a' ea ea' (by rw [sa, sa']; exact s)
  · rw [new_F, rFunc_store]; exact b.store
  · rw [new_F, rFunc_store, rFunc_stood, rFunc_salt]; exact b.stood

theorem round_after_label (o : G.Sent) (r : ℕ) : (h.after o).label r = h.label r := by cases o <;> rfl

theorem round_label_now : h.label (h.v.len + 1) = h.v.now := by
  simp [Past.label, View.upto, View.len]

/-- **The invariant after the round,** for all draws. -/
theorem inv_newMid (c : At X M m Γ i n h B T y) (t : Treed m i h B z pt) :
    Inv X M (newMid m i n h B T hit y u' w z pt m.2.2) (newGhost m Γ i n h B T y u' w pt) none := by
  have hs := c.hs
  refine ⟨new_base c, fun j k g e => ?_, fun j k e => ?_, fun rid B' e => ?_, fun rid e => ?_, fun r g j => ?_,
    fun g j => ?_, fun g e => ?_, fun j g => ?_⟩
  · rcases new_hist_back c.hh e with ⟨rfl, rfl, rfl⟩ | ⟨ne, e⟩
    · exact ⟨_, _, by rw [new_F, rFunc_records c.hB]; exact if_pos rfl, by rw [new_tracks]; exact if_pos rfl, run_own c t⟩
    · by_cases r : g.rid = h.rid
      · exact ⟨_, _, by rw [new_F, rFunc_records c.hB, if_pos r], by rw [new_tracks, if_pos r],
          run_same c t e (fun a => ne (Prod.mk.inj a)) r⟩
      · obtain ⟨B', T', a, b, o⟩ := hs.run j k g e
        exact ⟨B', T', by rw [new_F, rFunc_records c.hB, if_neg r, a], by rw [new_tracks, if_neg r, b], run_apart c e r o⟩
  · rw [new_hist] at e
    split_ifs at e with a
    obtain ⟨h1, h2, h3, -⟩ := hs.idle j k e
    exact ⟨by rw [new_runs, if_neg a, h1], by rw [new_F, rFunc_stand, if_neg fun b => a ⟨b.1, b.2.1⟩, h2],
      by rw [new_F, rFunc_went, h3], nofun⟩
  · rw [new_F, rFunc_records c.hB] at e
    split_ifs at e with a
    · cases e; subst a
      exact ⟨_, by rw [new_tracks]; exact if_pos rfl, name_same c t⟩
    · obtain ⟨T', b, o⟩ := hs.name rid B' e
      exact ⟨T', by rw [new_tracks, if_neg a, b], name_apart c a e o⟩
  · rw [new_F, rFunc_records c.hB] at e
    split_ifs at e with a
    obtain ⟨h1, h2, h3, h4⟩ := hs.blank rid e
    exact ⟨by rw [new_tracks, if_neg a, h1], by rw [new_log_ne a]; exact h2, h3, h4⟩
  · rw [new_sent]
    constructor
    · intro e
      split_ifs at e with a
      · obtain ⟨rfl, rfl, rfl⟩ := a
        exact ⟨n, h.after (.round (newMsg m j h B T y u' w pt)), by rw [new_hist]; exact if_pos ⟨rfl, rfl⟩, c.hp, by omega,
          by simp [Past.after, c.sent], c.lt, by rw [round_after_label, round_label_now]⟩
      · obtain ⟨k, g', e', h1, h2, h3, h4, h5⟩ := (hs.sent r g j).1 e
        by_cases o : j = i ∧ k = n
        · obtain ⟨rfl, rfl⟩ := o
          rw [c.hh] at e'; cases e'
          exact ⟨k, h.after (.round (newMsg m j h B T y u' w pt)), by rw [new_hist]; exact if_pos ⟨rfl, rfl⟩, h1, h2,
            Nat.le_succ_of_le h3, h4, by rw [round_after_label, h5]⟩
        · exact ⟨k, g', by rw [new_hist, if_neg o, e'], h1, h2, h3, h4, h5⟩
    · rintro ⟨k, g', e', h1, h2, h3, h4, h5⟩
      split_ifs with a
      · rfl
      · rcases new_hist_back c.hh e' with ⟨rfl, rfl, rfl⟩ | ⟨-, e'⟩
        · refine (hs.sent r g j).2 ⟨k, h, c.hh, h1, h2, ?_, h4, by rw [h5, round_after_label]⟩
          have : r ≠ h.v.len + 1 := fun o => a ⟨o, by rw [h5, round_after_label, o, round_label_now], rfl⟩
          have s := c.sent
          change r ≤ h.sent + 1 at h3
          omega
        · exact (hs.sent r g j).2 ⟨k, g', e', h1, h2, h3, h4, h5⟩
  · rw [new_told, hs.told]
    have s := c.sent
    have lt := c.lt
    constructor
    · rintro ⟨k, g', e', h1, h2, h3⟩
      refine ⟨k, g', ?_, h1, h2, h3⟩
      rw [new_hist, if_neg, e']
      rintro ⟨rfl, rfl⟩
      rw [c.hh] at e'; cases e'; omega
    · rintro ⟨k, g', e', h1, h2, h3⟩
      rcases new_hist_back c.hh e' with ⟨rfl, rfl, rfl⟩ | ⟨-, e'⟩
      · change h.sent + 1 = h.P.last + 1 at h2; omega
      · exact ⟨k, g', e', h1, h2, h3⟩
  · rw [new_F, rFunc_made] at e
    obtain ⟨rid, B', ys, a, b⟩ := hs.made g e
    by_cases r : rid = h.rid
    · subst r
      rw [c.hB] at a; cases a
      exact ⟨_, _, ys, by rw [new_F, rFunc_records c.hB]; exact if_pos rfl, by rw [rEnter_same.2.2.2.2.2.2.2.2, b]⟩
    · exact ⟨rid, B', ys, by rw [new_F, rFunc_records c.hB, if_neg r, a], b⟩
  · rw [new_F, rFunc_holds, rFunc_made]; exact hs.holds j g

/-- The facts on a pending preparer. -/
theorem At.of (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hT : m.1.tracks h.rid = some T) (lt : h.v.len < h.P.last) (hp : i ∈ h.P.preparers) :
    ∃ B y, At X M m Γ i n h B T y := by
  obtain ⟨B, T', a, -, r⟩ := hs.run i n h hh
  have k := r.count
  rw [if_pos rfl] at k
  obtain ⟨-, ⟨f, -, e⟩, -⟩ := k
  exact ⟨B, _, ok, hX, hs, hh, a, hT, lt, hp, e⟩

/-- Calls of the tree keep these facts, and leave the tree in the table. -/
theorem At.treed (c : At X M m Γ i n h B T y) {g} (hg : g ∈ (lawWith (tape X) (lift (rTree m i h B)) m.2.2).support)
    (hb : ¬ g.2.bad) : At X M (m.1, m.2.1, g.2) Γ i n h B T y ∧ Treed (m.1, m.2.1, g.2) i h B g.1.2.1 g.1.2.2 :=
  have k := mem_grow hg
  ⟨⟨c.ok, c.hX, c.hs.hashes _ g hg hb, c.hh, c.hB, c.hT, c.lt, c.hp, c.hy⟩, ⟨_, k.1⟩, fun a e => (k.2.1 a e).1, k.2.2⟩

theorem inv_round (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hT : m.1.tracks h.rid = some T) (lt : h.v.len < h.P.last) (hp : i ∈ h.P.preparers) :
    ∀ r ∈ (sendRight X M m i n h T).support, ¬ r.2.2.2.bad → Inv X M r.2 (Γ.set i n (h.after r.1)) none := by
  obtain ⟨B, y, c⟩ := At.of ok hX hs hh hT lt hp
  rw [round_law ok hX hs hh c.hB hT lt hp c.hy]
  intro r hr hb
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨u', -, w, -, g, hg, rfl⟩ := hr
  obtain ⟨c', t⟩ := c.treed hg hb
  exact inv_newMid c' t

end SeedEngine.Proof.Game
