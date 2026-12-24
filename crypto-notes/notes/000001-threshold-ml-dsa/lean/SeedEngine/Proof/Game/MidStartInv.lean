import SeedEngine.Proof.Game.MidStartBlank
/-! A start keeps the invariant. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {x : G.Name} {priv : G.Priv} {y : G.Request} {rid : G.Dg}

namespace Start
variable {a : G.H → G.Mac}

theorem put_self {β : Type} (s : G.H → ℕ → β) (i : G.H) (n : ℕ) (b : β) : put s i n b i n = b := by simp [put]

theorem put_ne {β : Type} (s : G.H → ℕ → β) {i i' : G.H} {n n' : ℕ} (b : β) (ne : ¬ (i' = i ∧ n' = n)) :
    put s i n b i' n' = s i' n' := by
  unfold put
  by_cases hi : i' = i
  · subst hi
    rw [update_self, update_of_ne (fun e => ne ⟨rfl, e⟩)]
  · rw [update_of_ne hi]

theorem after_records (rid' : G.Dg) : (after M m i x priv y rid a).2.1.F.records rid' =
    if rid' = rid then some (newB m.2.1.F i x priv y rid) else m.2.1.F.records rid' := by
  simp only [after, repin, newF, Func.note, update_apply]

theorem after_tracks (rid' : G.Dg) : (after M m i x priv y rid a).1.tracks rid' =
    if rid' = rid then some (newT m.1 i y rid a) else m.1.tracks rid' := by
  simp only [after, newS, Sim.note, update_apply]

theorem hist_set {n : ℕ} {h₀ : Past G} (free : Γ.hist i n = none) {j : G.H} {k : ℕ} {h : Past G} :
    (Γ.set i n h₀).hist j k = some h ↔ (j = i ∧ k = n ∧ h = h₀) ∨ Γ.hist j k = some h := by
  simp only [Ghost.set]
  by_cases e : j = i ∧ k = n
  · obtain ⟨rfl, rfl⟩ := e
    simp [put_self, free, eq_comm]
  · rw [put_ne _ _ e]
    exact ⟨.inr, fun c => c.resolve_left fun c' => e ⟨c'.1, c'.2.1⟩⟩

section
variable (hs : Inv X M m Γ none) (hf : y.Fits i (m.2.1.F.salt i) priv (addr m.2.1.F i) (m.2.1.F.stood i))
include hs hf

theorem free : Γ.hist i (m.2.1.F.count i) = none := (hs.base.salt i _ hf.2.1).2.2.2.2.1

theorem old_ne {j : G.H} {k : ℕ} {h : Past G} (hh : Γ.hist j k = some h) : ¬ (j = i ∧ k = m.2.1.F.count i) := by
  rintro ⟨rfl, rfl⟩
  rw [free hs hf] at hh; cases hh

theorem base_after : Base X (after M m i x priv y rid a) (Γ.set i (m.2.1.F.count i) (past m Γ i x priv y rid)) :=
  { hs.base with
    fair := by simpa [after, repin] using hs.base.fair
    salt := fun j b hb => by
      have ne : j ≠ i := by rintro rfl; simp [after, repin, newF, Func.note] at hb
      have hb' : m.2.1.F.salt j = some b := by simpa [after, repin, newF, Func.note, update_of_ne ne] using hb
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs.base.salt j b hb'
      refine ⟨h1, h2, h3, h4, ?_, fun n h hh => ?_⟩
      · exact (put_ne _ _ fun c => ne c.1).trans h5
      · exact h6 n h (((hist_set (free hs hf)).1 hh).resolve_left fun c => ne c.1)
    once := fun j n n' h h' hh hh' e => by
      have old := (hs.base.salt i _ hf.2.1).2.2.2.2.2
      rcases (hist_set (free hs hf)).1 hh with ⟨e1, e2, e3⟩ | h1 <;>
        rcases (hist_set (free hs hf)).1 hh' with ⟨e4, e5, e6⟩ | h2
      · exact e2.trans e5.symm
      · subst e1 e3; exact absurd e.symm (old n' h' h2)
      · subst e4 e6; exact absurd e (old n h h1)
      · exact hs.base.once j n n' h h' h1 h2 e
    stood := fun j s l w e => ⟨(hs.base.stood j s l w e).1, fun b z hb => by
      have ne : j ≠ i := by rintro rfl; simp [after, repin, newF, Func.note] at hb
      exact (hs.base.stood j s l w e).2 b z (by simpa [after, repin, newF, Func.note, update_of_ne ne] using hb)⟩ }

/-- A run on another name. -/
theorem run_other {j : G.H} {k : ℕ} {h : Past G} {B : G.Record} {T : G.Track} (hh : Γ.hist j k = some h)
    (hr : RunOk X m none j k h B T) : RunOk X (after M m i x priv y rid a) none j k h B T :=
  { hr with
    count := by simpa using hr.count
    state := by
      have := hr.state
      simp only [after, newS, repin, newF, put_ne _ _ (old_ne hs hf hh)]
      exact this }

/-- An older run on this name. -/
theorem run_same (hb : Blank X M m Γ i x y rid (recordOf m.2.1.F x y rid) (trackOf m.1 y rid)) {j : G.H} {k : ℕ} {h : Past G}
    (hh : Γ.hist j k = some h) (e : h.rid = rid) (hr : RunOk X m none j k h (recordOf m.2.1.F x y rid) (trackOf m.1 y rid)) :
    RunOk X (after M m i x priv y rid a) none j k h (newB m.2.1.F i x priv y rid) (newT m.1 i y rid a) := by
  have ne : j ≠ i := by
    rintro rfl
    have := hr.record.2.2.1
    rw [hb.free.1] at this; cases this
  have s0 := (hb.quiet j k h hh e).1
  exact { run_other (x := x) (rid := rid) (a := a) hs hf hh hr with
    record := ⟨hr.record.1, hr.record.2.1, by simp only [newB, update_of_ne ne]; exact hr.record.2.2.1,
      by simp only [newT, update_of_ne ne]; exact hr.record.2.2.2⟩
    joined := fun c => by simp [s0] at c }

theorem run_new (hX : X.Ok M) (hy : X.parse x = some y) (hr : m.2.2.tab (.name x) = some rid)
    (hb : Blank X M m Γ i x y rid (recordOf m.2.1.F x y rid) (trackOf m.1 y rid)) :
    RunOk X (after M m i x priv y rid a) none i (m.2.1.F.count i) (past m Γ i x priv y rid) (newB m.2.1.F i x priv y rid)
      (newT m.1 i y rid a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs.base.salt i _ hf.2.1
  have hP := (hX.good x y hy).1.shape
  refine
    { honest := ⟨h1, h2, hf.1, hf.2.2.1⟩
      name := ⟨hy, hr, fun c => h4 x c ⟨y, hy, mem_union_left _ (mem_image_of_mem _ hf.1)⟩⟩
      salt := ⟨h3, le_rfl⟩
      leads := .base
      clear := fun _ c k _ hk => by simp [past, live, View.seen] at hk
      tests := fun r h1 h2 => by simp [past, live, View.len] at h2; omega
      record := ⟨hb.name.1, hb.name.2, by simp [newB, past, live], by simp [newT]⟩
      count := by simp [past, live, View.len]
      joined := fun c => by simp [past] at c
      entries := fun r h1 h2 => by simp [past] at h2; omega
      state := by simp only [after, newS, repin, newF, put_self]; exact ⟨rfl, rfl, rfl⟩
      went := fun z hz => by
        have := (hs.idle i _ h5).2.2.1
        exact absurd (this.symm.trans hz) (by simp)
      car := fun s c => ?_
      las := fun s l hl => ?_
      last := by simp [past, live]
      stands := fun z _ h1 h2 => by simp [past, live, View.len] at h2; exact absurd h2 h1
      given := fun _ r h1 h2 => by simp [past] at h2; omega
      terms := fun _ p hp _ => by
        have := sum_round hP hp
        exact (if_neg (show ¬ y.prog.round p ≤ 0 by omega)).mpr (hb.terms p i)
      zero := fun _ r z h1 h2 => by simp [past] at h2; omega
      lists := fun _ r h1 h2 => by simp [past] at h2; omega
      own := fun p b _ e => absurd ((hb.own p).symm.trans e) (by simp)
      done := fun _ z h1 h2 => by simp [past] at h2; exact absurd h2 h1
      main := fun _ => ⟨by simp [past, live, View.len], fun _ => by
        simp only [newT, hb.main]; exact ⟨rfl, le_rfl⟩⟩
      first := fun c => absurd c (by simp [newB, hb.first]) }
  · simp only [Past.P, past, live, Program.knows, newB, newT]
    rcases Option.eq_none_or_eq_some (y.prog.reads s c) with ha | ⟨b, ha⟩
    · simp [ha]
    · obtain ⟨val, ys, e1, ⟨w, e2, e3⟩, e4, -⟩ := held_of hX hs (hf.2.2.2.2.1 s c b ha)
      obtain ⟨⟨w', b', e5, e6⟩, e7⟩ := hb.source s c (by rw [ha]; rfl)
      rw [e2] at e5; cases e5
      rw [e3] at e6; cases e6
      simp only [ha, Option.bind_some, e1, Option.map_some, Option.getD_some]
      exact ⟨fill_congr _ _ _ _ (fun l hl => ((e7 l hl).trans (e4 l hl)).symm) _, trivial⟩
  · obtain ⟨w, hw⟩ := hb.las s l hl
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 (hf.2.2.2.1 s l hl)
    obtain ⟨k1, k2⟩ := hs.base.stood i s l w' hw'
    refine ⟨w, hw, by simp [past, live, Store.at, hw], ?_⟩
    exact (k2 _ x hf.2.1 (.inr ⟨y, hy, mem_union_left _ (mem_image_of_mem _ hf.1)⟩)).trans
      (congrArg Prod.fst (Option.some.inj (k1.symm.trans hw)))

theorem closed_after {rid' : G.Dg} {z : G.Spot} (hc : Closed m Γ rid' z) :
    Closed (after M m i x priv y rid a) (Γ.set i (m.2.1.F.count i) (past m Γ i x priv y rid)) rid' z := by
  obtain ⟨j, n, h, hh, r⟩ := hc
  exact ⟨j, n, h, (hist_set (free hs hf)).2 (.inr hh), r⟩

theorem name_other {rid' : G.Dg} (ne : rid' ≠ rid) {B : G.Record} {T : G.Track}
    (hn : NameOk X M m Γ rid' B T) :
    NameOk X M (after M m i x priv y rid a) (Γ.set i (m.2.1.F.count i) (past m Γ i x priv y rid)) rid' B T := by
  have up {j k h} (hh : Γ.hist j k = some h) :
      (Γ.set i (m.2.1.F.count i) (past m Γ i x priv y rid)).hist j k = some h := (hist_set (free hs hf)).2 (.inr hh)
  exact { hn with
    started := fun j => ⟨(hn.started j).1.trans ⟨fun ⟨n, h, hh, e⟩ => ⟨n, h, up hh, e⟩, fun ⟨n, h, hh, e⟩ => by
      rcases (hist_set (free hs hf)).1 hh with ⟨-, -, rfl⟩ | hh
      · exact absurd e.symm ne
      · exact ⟨n, h, hh, e⟩⟩, (hn.started j).2⟩
    pin := by simp only [after, repin, hn.pin, Option.some_or]; rfl
    stage := ⟨hn.stage.1, hn.stage.2.1, hn.stage.2.2.1, hn.stage.2.2.2.1,
      hn.stage.2.2.2.2.imp_right fun ⟨j, n, h, hh, r⟩ => ⟨j, n, h, up hh, r⟩⟩
    main := hn.main.imp_right fun ⟨j, n, h, hh, r⟩ => ⟨j, n, h, up hh, r⟩
    doom := fun hd => (hn.doom hd).imp_left fun ⟨j, n, h, r, hh, e⟩ => ⟨j, n, h, r, up hh, e⟩
    spoil := by
      have := hn.spoil
      cases e : T.spoil with
      | none => rw [e] at this; exact this
      | some W =>
        rw [e] at this
        obtain ⟨h1, h2, h3, h4, h5, b, h6, h7, h8⟩ := this
        refine ⟨h1, h2, h3, h4, h5, b, h6, h7, ?_⟩
        simp only [worlds, if_true] at h8 ⊢
        intro B' hB'
        rw [after_records, if_neg ne] at hB'
        exact h8 B' hB'
    recorded := fun z b e => ⟨(hn.recorded z b e).1, (hn.recorded z b e).2.imp_left (closed_after hs hf)⟩
    first := fun g ys e => by
      obtain ⟨v, a1, a2, a3, a4, a5, a6, ⟨j, n, h, out, b1, b2, b3, b4⟩, a8⟩ := hn.first g ys e
      refine ⟨v, a1, a2, a3, a4, a5, a6, ⟨j, n, h, out, up b1, b2, ?_, ?_⟩, a8⟩
      · exact (put_ne _ _ (old_ne hs hf b1)).trans b3
      · exact (put_ne _ _ (old_ne hs hf b1)).trans b4 }

theorem name_new (hX : X.Ok M) (hy : X.parse x = some y)
    (hb : Blank X M m Γ i x y rid (recordOf m.2.1.F x y rid) (trackOf m.1 y rid)) :
    NameOk X M (after M m i x priv y rid a) (Γ.set i (m.2.1.F.count i) (past m Γ i x priv y rid)) rid
      (newB m.2.1.F i x priv y rid) (newT m.1 i y rid a) := by
  have hP := (hX.good x y hy).1.shape
  have ex : (newB m.2.1.F i x priv y rid).x = x := hb.name.1
  have ey : (newB m.2.1.F i x priv y rid).req = y := hb.name.2
  have st : (newB m.2.1.F i x priv y rid).stage = 0 := hb.stage.1
  have nm : (newB m.2.1.F i x priv y rid).named = 0 := hb.stage.2.2.1
  have mn : (newT m.1 i y rid a).main = ⟨rid, []⟩ := hb.main
  have rc : ∀ z, (newT m.1 i y rid a).record z = none := hb.record
  have fs : (newB m.2.1.F i x priv y rid).first = none := hb.first
  exact
    { carries := by rw [ex, ey]; exact hb.carries
      values := by rw [ey]; exact hb.values
      started := fun j => by
        by_cases e : j = i
        · subst e
          simp only [newB, newT, update_self, Option.isSome_some, true_iff, and_true]
          exact ⟨_, _, (hist_set (free hs hf)).2 (.inl ⟨rfl, rfl, rfl⟩), rfl⟩
        · simp only [newB, newT, update_of_ne e]
          refine ⟨(hb.started j).1.trans ⟨fun ⟨n, h, hh, e'⟩ => ⟨n, h, (hist_set (free hs hf)).2 (.inr hh), e'⟩,
            fun ⟨n, h, hh, e'⟩ => ⟨n, h, ((hist_set (free hs hf)).1 hh).resolve_left fun c => e c.1, e'⟩⟩, (hb.started j).2⟩
      one := ⟨i, priv, by simp [newB]⟩
      quiet := fun p j c => absurd c (by simp [newB, hb.terms])
      owned := fun p c => absurd c (by simp [newB, hb.own])
      track := by rw [ey]; exact hb.track
      source := by rw [ey]; exact hb.source
      pin := by
        have := hb.pin
        simp only [after, repin, newF, Func.note, update_self, Option.map_some, ey]
        exact this
      stage := ⟨hb.stage.2.1.trans st.symm, hb.stage.2.2.2.trans nm.symm, by rw [st]; exact Nat.zero_le _,
        fun p _ => by rw [nm]; rfl, .inl st⟩
      main := .inl mn
      calm := fun _ => ⟨by rw [st, mn]; simp [View.len], fun p _ => by
          rw [nm, mn]; simp [Program.replies, Program.reply, View.seen, Seen.step],
        fun p c => absurd c (by simp [after, repin, hb.log]), fun _ p hp hl => by
          rw [ey] at hp hl
          have := formed_round hP hp
          rw [mn] at hl; simp [View.len] at hl; omega⟩
      doom := fun c => absurd c hb.calm
      spoil := by
        have : (newT m.1 i y rid a).spoil = none := hb.spoil.1
        rw [this]
        exact ⟨hb.spoil.2.1, hb.spoil.2.2, fun c => absurd c hb.calm⟩
      recorded := fun z b e => absurd ((rc z).symm.trans e) (by simp)
      truths := fun _ _ p b _ e => absurd ((rc _).symm.trans e) (by simp)
      logged := fun z l e => absurd ((hb.log z).symm.trans e) (by simp)
      matched := fun _ p b _ e => absurd ((rc _).symm.trans e) (by simp)
      first := fun g ys e => absurd (fs.symm.trans e) (by simp)
      peak := fun g ys e => absurd (fs.symm.trans e) (by simp)
      unborn := hb.unborn }
end

theorem inv_after (hX : X.Ok M) (hs : Inv X M m Γ none) (hy : X.parse x = some y) (hr : m.2.2.tab (.name x) = some rid)
    (hf : y.Fits i (m.2.1.F.salt i) priv (addr m.2.1.F i) (m.2.1.F.stood i)) (a : G.H → G.Mac) :
    Inv X M (after M m i x priv y rid a) (Γ.set i (m.2.1.F.count i) (past m Γ i x priv y rid)) none := by
  have hb := blank hX hs hy hr hf
  have fr := free hs hf
  refine ⟨base_after hs hf, fun j k h hh => ?_, fun j k hn => ?_, fun rid' B hB => ?_, fun rid' hB => ?_, fun r g j => ?_,
    fun g j => ?_, fun g hg => ?_, hs.holds⟩
  · rcases (hist_set fr).1 hh with ⟨rfl, rfl, rfl⟩ | hh
    · exact ⟨_, _, (after_records _).trans (if_pos rfl), (after_tracks _).trans (if_pos rfl), run_new hs hf hX hy hr hb⟩
    · obtain ⟨B, T, hB, hT, hr'⟩ := hs.run j k h hh
      by_cases e : h.rid = rid
      · obtain ⟨-, -, e1, e2⟩ := hb.quiet j k h hh e
        rw [e, e1] at hB; rw [e, e2] at hT; cases hB; cases hT
        exact ⟨_, _, (after_records _).trans (if_pos e), (after_tracks _).trans (if_pos e), run_same hs hf hb hh e hr'⟩
      · exact ⟨B, T, ((after_records _).trans (if_neg e)).trans hB, ((after_tracks _).trans (if_neg e)).trans hT,
          run_other hs hf hh hr'⟩
  · have ne : ¬ (j = i ∧ k = m.2.1.F.count i) := by
      rintro ⟨rfl, rfl⟩
      simp [Ghost.set, put_self] at hn
    have hn' : Γ.hist j k = none := (put_ne _ _ ne).symm.trans hn
    obtain ⟨h1, h2, h3, h4⟩ := hs.idle j k hn'
    exact ⟨(put_ne _ _ ne).trans h1, (put_ne _ _ ne).trans h2, h3, h4⟩
  · rw [after_records] at hB
    rw [after_tracks]
    split_ifs at hB ⊢ with e
    · subst e; cases hB
      exact ⟨_, rfl, name_new hs hf hX hy hb⟩
    · obtain ⟨T, hT, hn⟩ := hs.name rid' B hB
      exact ⟨T, hT, name_other hs hf e hn⟩
  · have hB' := hB
    rw [after_records] at hB
    rw [after_tracks]
    split_ifs at hB ⊢ with e
    obtain ⟨h1, h2, h3, h4⟩ := hs.blank rid' hB
    refine ⟨h1, h2, ?_, h4⟩
    simp only [after, repin, h3, Option.none_or]
    exact Option.map_eq_none_iff.2 hB'
  · refine (hs.sent r g j).trans ⟨fun ⟨n, h, hh, e⟩ => ⟨n, h, (hist_set fr).2 (.inr hh), e⟩, fun ⟨n, h, hh, e⟩ => ?_⟩
    rcases (hist_set fr).1 hh with ⟨-, -, rfl⟩ | hh
    · have := e.2.2.1; simp only [past] at this; omega
    · exact ⟨n, h, hh, e⟩
  · refine (hs.told g j).trans ⟨fun ⟨n, h, hh, e⟩ => ⟨n, h, (hist_set fr).2 (.inr hh), e⟩, fun ⟨n, h, hh, e⟩ => ?_⟩
    rcases (hist_set fr).1 hh with ⟨-, -, rfl⟩ | hh
    · have := e.2.1; simp only [past] at this; omega
    · exact ⟨n, h, hh, e⟩
  · obtain ⟨rid', B, ys, hB, hfi⟩ := hs.made g hg
    have ne : rid' ≠ rid := by
      rintro rfl
      have : recordOf m.2.1.F x y rid' = B := by simp [recordOf, hB]
      rw [← this, hb.first] at hfi; cases hfi
    exact ⟨rid', B, ys, ((after_records _).trans (if_neg ne)).trans hB, hfi⟩

end Start

end SeedEngine.Proof.Game
