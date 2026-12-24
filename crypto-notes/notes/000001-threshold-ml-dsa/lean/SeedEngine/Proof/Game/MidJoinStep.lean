import SeedEngine.Proof.Game.MidJoinTest
/-! The test of Join, up to the message that follows it. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Plain

/-- The state after an entry is handed in. -/
def handed (m : Mid G) (i : G.H) (n : ℕ) (f : G.Read → G.Entry) : Mid G :=
  (m.1, m.2.1.setF { m.2.1.F with entry := put m.2.1.F.entry i n (some f) }, m.2.2)

/-- The entry for round 1. -/
def opening (m : Mid G) (i : G.H) (h : Past G) (f : G.Read → G.Entry) : G.Entry :=
  f (h.P.early i (Program.held i (m.2.1.F.streams h.P h.rid)))

/-- The state and the run after the test has passed. -/
def gone (m : Mid G) (i : G.H) (n : ℕ) (h : Past G) (f : G.Read → G.Entry) : Mid G :=
  moved (handed m i n f) i n (.live (copy h.L)) (.going h.rid 1) (some (h.P, h.rid))
def ready (m : Mid G) (i : G.H) (h : Past G) (f : G.Read → G.Entry) : Past G :=
  h.alter h.L.got (update h.entry 1 (some (opening m i h f)))

/-- The test of the simulator. -/
def Meets (m : Mid G) (i : G.H) (h : Past G) (T : G.Track) (y : G.Mac) : Prop :=
  Others h.P.targets i T.macs ∧ y = ∑ j ∈ h.P.targets.erase i,
    if j ∈ G.corrupt then (m.1.table h.P).join h.rid j i else ((T.macs j).map (· i)).getD 0

variable {y : G.Mac} {f : G.Read → G.Entry}

theorem joining (hs : Inv X M m Γ none) {c : G.Copy} (hc : m.1.runs i n = .joining c) : ∃ h B T, Γ.hist i n = some h ∧
    m.2.1.F.records h.rid = some B ∧ m.1.tracks h.rid = some T ∧ m.1.runs i n = .joining (copy h.L) ∧ h.sent = 0 ∧
    m.2.1.F.stand i n = .joined h.rid := by
  obtain ⟨h, hh⟩ := hist_of hs (by rw [hc]; nofun)
  obtain ⟨B, T, hB, hT, k⟩ := hs.run i n h hh
  have st := k.state
  rw [hc] at st
  obtain ⟨rfl, st⟩ := st
  exact ⟨h, B, T, hh, hB, hT, hc, st⟩

theorem all_joined (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hB : m.2.1.F.records h.rid = some B)
    (hT : m.1.tracks h.rid = some T) (ho : Others h.P.targets i T.macs) : B.Joined ∧ B.req = h.L.req := by
  obtain ⟨B', T', hB', -, k⟩ := hs.run i n h hh
  rw [hB] at hB'; cases hB'
  obtain ⟨T'', hT'', kn⟩ := hs.name _ B hB
  rw [hT] at hT''; cases hT''
  refine ⟨fun j hj hc => ?_, k.record.2.1⟩
  by_cases e : j = i
  · rw [e, k.record.2.2.1]; rfl
  · rw [k.record.2.1] at hj
    exact (kn.started j).2.1 (ho j (by simp only [mem_erase, mem_sdiff]; exact ⟨e, hj, hc⟩))

theorem inv_gone (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hT : m.1.tracks h.rid = some T)
    (hc : m.1.runs i n = .joining (copy h.L)) (h0 : h.sent = 0) (ho : Others h.P.targets i T.macs) :
    Inv X M (gone m i n h f) (Γ.set i n (ready m i h f)) (some (i, n)) := by
  refine alter (m := handed m i n f) (give hs (some f)) hh (by show m.1.runs i n ≠ _; rw [hc]; nofun) _ _ _ _ _ (.inr rfl)
    fun B T' hB hT' k => { k with count := ?_, joined := fun _ => (all_joined hs hh hB hT ho).1, entries := ?_, state := ?_,
                                  went := ?_, terms := ?_ }
  · have := k.count
    rw [if_neg nofun] at this
    rw [if_pos rfl]
    refine ⟨show h.sent = h.v.len by omega, ⟨f, put_self _ _ _ _, ?_⟩, _, put_self _ _ _ _⟩
    show update h.entry 1 _ (h.sent + 1) = _
    rw [h0, update_self]; rfl
  · intro r a b
    have : r ≤ h.sent := b
    omega
  · simp only [moved, put_self]
    refine ⟨rfl, .inr trivial, ?_⟩
    show _ = Stand.going h.rid (if i ∈ h.P.preparers then min h.sent (h.P.depth + 1) + 1 else 1)
    rw [h0]; simp
  · simp only [moved, put_self]
    intro z e; cases e; rfl
  · intro a p b c
    have := k.terms a p b c
    by_cases e : h.P.round p ≤ h.sent
    · rw [if_pos e] at this
      refine (if_pos e).mpr ?_
      obtain ⟨z, d, e₁, e₂⟩ := this
      refine ⟨z, d, ?_, e₂⟩
      show update h.entry 1 _ (h.P.round p) = _
      rw [update_of_ne (by omega), e₁]
    · rw [if_neg e] at this
      exact (if_neg e).mpr this

theorem mid_pass (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hB : m.2.1.F.records h.rid = some B)
    (hT : m.1.tracks h.rid = some T) (hc : m.1.runs i n = .joining (copy h.L)) (st : m.2.1.F.stand i n = .joined h.rid)
    (hy : Meets m i h T y) : mid X M true (.join i n y f) m = sendRight X M (gone m i n h f) i n (ready m i h f) T := by
  obtain ⟨hj, hq⟩ := all_joined hs hh hB hT hy.1
  have hT' : m.1.tracks (copy h.L).view.rid = some T := hT
  rw [mid_join hs.pinned]
  simp only [simulator₀, hc, hT']
  rw [if_pos (by exact hy), onInner_congr (seq_go i n _), goF_eq (rid := h.rid) (B := B) (by exact st) (by exact hB) hj, hq]
  exact congrArg (onInner X M · _) (sends_runs _ _ _ _ _).symm

theorem mid_fail (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hT : m.1.tracks h.rid = some T)
    (hc : m.1.runs i n = .joining (copy h.L)) (hy : ¬ Meets m i h T y) :
    mid X M true (.join i n y f) m = .pure (.stop, { m.1 with runs := put m.1.runs i n .over },
      { (handed m i n f).2.1 with F := { (handed m i n f).2.1.F with stand := put m.2.1.F.stand i n .over } }, m.2.2) := by
  have hT' : m.1.tracks (copy h.L).view.rid = some T := hT
  rw [mid_join hs.pinned]
  simp only [simulator₀, hc, hT']
  rw [if_neg (by exact hy), onInner_map]
  exact (congrArg (PMF.map _) (fails_law (m := handed m i n f) (give hs (some f)) hh
    (by show m.1.runs i n ≠ _; rw [hc]; nofun))).trans (PMF.pure_map _ _)

theorem mid_void (hs : Inv X M m Γ none) (hc : ∀ c, m.1.runs i n ≠ .joining c) :
    mid X M true (.join i n y f) m = .pure (.stop, handed m i n f) := by
  rw [mid_join hs.pinned]
  rcases e : m.1.runs i n with _ | L | L | _
  case joining => exact absurd e (hc L)
  all_goals simp only [simulator₀, e]; exact onInner_pure _ _ _

theorem real_join (hh : Γ.hist i n = some h) {c : G.Copy} (hc : m.1.runs i n = .joining c) (u : G.Table) :
    realHost X (.join i n y f) (realOf m Γ u) = if y = macSum m i h u then
      onTape X ((fun o => (o.1, { (realOf m Γ u).1 with
        runs := put (realRun m Γ) i n (.live o.2), joined := put m.2.1.F.went i n (some (h.P, h.rid)) })) <$>
          h.L.send X (tbl m u h.P) i (f (h.P.early i (Program.held i ((tbl m u h.P).src h.rid))))) m.2.2
    else .pure (.stop, { (realOf m Γ u).1 with runs := put (realRun m Γ) i n .stopped }, m.2.2) := by
  have : (realOf m Γ u).1.runs i n = .joining h.L := realRun_joining hh hc
  rw [real_eq (c := .join i n y f) (fun _ h => nomatch h) (fun _ h => nomatch h)]
  simp only [engine, this]
  by_cases e : y = macSum m i h u
  · rw [if_pos (by exact e), if_pos e]; rfl
  · rw [if_neg (by exact e), if_neg e]; exact onTape_pure _ _ _

end Plain
open Plain

theorem keeps_join_of (send : ∀ {m : Mid G} {Γ : Ghost G} {h : Past G} {T : G.Track}, Inv X M m Γ (some (i, n)) →
      Γ.hist i n = some h → m.1.tracks h.rid = some T → Keeps X M (sendRight X M m i n h T)) (hs : Inv X M m Γ none) (y : G.Mac) (f : G.Read → G.Entry) :
    Keeps X M (mid X M true (.join i n y f) m) := by
  by_cases hl : ∃ c, m.1.runs i n = .joining c
  · obtain ⟨c, hc⟩ := hl
    obtain ⟨h, B, T, hh, hB, hT, hc, h0, st⟩ := joining hs hc
    by_cases hy : Plain.Meets m i h T y
    · rw [mid_pass hs hh hB hT hc st hy]
      exact send (inv_gone hs hh hT hc h0 hy.1) (set_self _) hT
    · exact keeps_pure (mid_fail hs hh hT hc hy)
        (ended (m := handed m i n f) (give hs (some f)) hh (by show m.1.runs i n ≠ _; rw [hc]; nofun))
  · exact keeps_pure (mid_void hs fun c e => hl ⟨c, e⟩) (give hs (some f))

theorem links_join_of (send : ∀ {m : Mid G} {Γ : Ghost G} {h : Past G} {T : G.Track} {y : G.Entry},
      Backed X M m Γ (some (i, n)) → Γ.hist i n = some h → m.1.tracks h.rid = some T → h.entry (h.sent + 1) = some y →
        Linked X M m Γ (sendLeft X m Γ i n h y) (sendRight X M m i n h T) 0) (hs : Backed X M m Γ none) (y : G.Mac) (f : G.Read → G.Entry) :
    Linked X M m Γ (fun u => realHost X (.join i n y f) (realOf m Γ u)) (mid X M true (.join i n y f) m)
      (1 / Fintype.card G.Mac) := by
  by_cases hl : ∃ c, m.1.runs i n = .joining c
  · obtain ⟨c, hc⟩ := hl
    obtain ⟨h, B, T, hh, hB, hT, hc, h0, st⟩ := joining hs.1 hc
    by_cases hy : Plain.Meets m i h T y
    · have same (u) : Matches X (gone m i n h f) (Γ.set i n (ready m i h f)) u ↔ Matches X m Γ u :=
        alter_matches (m := handed m i n f) hh _ _ _ _ _ (fun r a b => by omega) u
      obtain ⟨_, _, -, -, k⟩ := hs.1.run i n h hh
      rw [mid_pass hs.1 hh hB hT hc st hy]
      refine Linked.le (Linked.congr_left hs.2 (Linked.move (send (y := opening m i h f)
        ⟨inv_gone hs.1 hh hT hc h0 hy.1, hs.2.imp fun u a => (same u).2 a⟩ (set_self _) hT ?_) same)
        fun u hu => ?_) zero_le
      · show update h.entry 1 _ (h.sent + 1) = _
        rw [h0, update_self]
      · rw [real_join hh hc, if_pos (hy.2.trans (macSum_eq hs.1 hh hT hy.1 hu).symm), table_src hs.1 k.honest.2.1]
        simp only [sendLeft, realOf, gone, ready, realRun_moved, put_put]
        rfl
    · have := Linked.test (left := fun u => realHost X (.join i n y f) (realOf m Γ u)) (guess hs hh hT hy)
        (Plain.same hs.2 .stop _ Γ (left := fun u => .pure (Sent.stop, { (realOf m Γ u).1 with
            runs := put (realRun m Γ) i n .stopped }, m.2.2)) (fun u _ => by
          rw [← realRun_over hh]; rfl) (mid_fail (f := f) hs.1 hh hT hc hy)
          (ended (m := handed m i n f) (give hs.1 (some f)) hh (by show m.1.runs i n ≠ _; rw [hc]; nofun)) fun _ => Iff.rfl)
        fun u _ e => by rw [real_join hh hc, if_neg e]
      rwa [zero_add] at this
  · have hl' : ∀ c, m.1.runs i n ≠ .joining c := fun c e => hl ⟨c, e⟩
    refine Linked.le (Plain.same hs.2 .stop (handed m i n f) Γ (fun u _ => realHost_pure ?_) (mid_void hs.1 hl')
      (give hs.1 (some f)) fun _ => Iff.rfl) zero_le
    show lift (engine X (.join i n y f) (realOf m Γ u).1) = _
    rcases e : (realOf m Γ u).1.runs i n with _ | L | L | _ | ⟨_, _⟩
    case joining => exact absurd e (realRun_not_joining hl' L)
    all_goals simp only [engine, e]; rfl

end SeedEngine.Proof.Game
