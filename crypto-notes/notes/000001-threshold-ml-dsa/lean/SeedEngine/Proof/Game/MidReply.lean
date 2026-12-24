import SeedEngine.Proof.Game.MidSend
import SeedEngine.Proof.Game.MidFollow
/-! The reply to a round. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

namespace Reply
variable {e : G.Str} {y : G.Entry} {v : G.View}

/-- The state after the entry is handed in, with the tape `Tp`. -/
abbrev given (m : Mid G) (i : G.H) (n : ℕ) (y : G.Entry) (Tp : Tape G) : Mid G :=
  (m.1, { m.2.1 with F := { m.2.1.F with entry := put m.2.1.F.entry i n (some fun _ => y) } }, Tp)

/-- The state after the run has failed. -/
abbrev failed (m : Mid G) (i : G.H) (n : ℕ) : Mid G :=
  ({ m.1 with runs := put m.1.runs i n .over }, { m.2.1 with F := { m.2.1.F with stand := put m.2.1.F.stand i n .over } }, m.2.2)

/-- The calls of the hash for a reply. -/
def hashes (X : G.Profile) (m : Mid G) (i : G.H) (h : Past G) (e : G.Str) : PMF (Option G.View × Tape G) :=
  lawWith (tape X) (lift (advance call X h.P i h.v h.L.sent e)) m.2.2

/-- The simulator follows the view. -/
def follow (M : G.Program → G.Matching) (m : Mid G) (i : G.H) (h : Past G) (T : G.Track) (v : G.View) : Plays G G.Track :=
  if i ∈ h.P.preparers then follows₀ h.P v T >>= spoils₀ (M h.P) h.P (m.1.table h.P) v.rid else pure T

/-- What the simulator does after the calls of the hash. -/
def rest (X : G.Profile) (M : G.Program → G.Matching) (m : Mid G) (i : G.H) (n : ℕ) (h : Past G) (T : G.Track) (y : G.Entry) :
    Option G.View → Plays G (G.Sent × G.Sim)
  | none => (.stop, ·) <$> plain (fails m.1 i n)
  | some v => follow M m i h T v >>= fun T' => sends₀ X (M h.P) m.1 i n (copy (h.took v y).L) T'

theorem sends_pending (N : G.Matching) (s : G.Sim) (L : G.Copy) (T : G.Track) :
    sends₀ X N (pending s i n L T) i n L T = sends₀ X N s i n L T := by
  unfold sends₀ sends pending Sim.note
  simp only [put, update_idem, update_self]
  rfl

theorem live (hs : Inv X M m Γ none) {c : G.Copy} (hc : m.1.runs i n = .live c) : ∃ h B T, Γ.hist i n = some h ∧
    m.2.1.F.records h.rid = some B ∧ m.1.tracks h.rid = some T ∧ m.1.runs i n = .live (copy h.L) ∧ h.sent = h.v.len + 1 := by
  obtain ⟨h, hh⟩ := Plain.hist_of hs (by rw [hc]; nofun)
  obtain ⟨B, T, hB, hT, k⟩ := hs.run i n h hh
  have st := k.state
  rw [hc] at st
  have s0 : h.sent ≠ 0 := by simpa using st.2.1
  exact ⟨h, B, T, hh, hB, hT, st.1 ▸ hc, by simpa [s0] using k.count⟩

theorem mid_void (hs : Inv X M m Γ none) (hc : ∀ c, m.1.runs i n ≠ .live c) :
    mid X M true (.reply i n e y) m = .pure (.stop, given m i n y m.2.2) := by
  rw [mid_reply hs.pinned]
  rcases q : m.1.runs i n with _ | L | L | _
  case live => exact absurd q (hc L)
  all_goals simp only [simulator₀, q]; exact onInner_pure _ _ _

theorem fail_law (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hc : m.1.runs i n = .live (copy h.L)) :
    onInner X M (((Sent.stop : G.Sent), ·) <$> plain (fails m.1 i n)) m.2 = .pure (.stop, failed m i n) := by
  rw [onInner_map, (hs.fails hh (by rw [hc]; nofun)).1, PMF.pure_map]

theorem mid_late (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hT : m.1.tracks h.rid = some T)
    (hc : m.1.runs i n = .live (copy h.L)) (lt : ¬ h.v.len < h.P.last) :
    mid X M true (.reply i n e y) m = .pure (.stop, failed (given m i n y m.2.2) i n) := by
  have hT' : m.1.tracks (copy h.L).view.rid = some T := hT
  rw [mid_reply hs.pinned]
  simp only [simulator₀, hc, hT']
  rw [if_neg (by exact lt)]
  exact fail_law (m := given m i n y m.2.2) (hs.give _) hh hc

theorem mid_live (hs : Inv X M m Γ none) (hT : m.1.tracks h.rid = some T) (hc : m.1.runs i n = .live (copy h.L))
    (lt : h.v.len < h.P.last) : mid X M true (.reply i n e y) m =
      (hashes X m i h e).bind fun r => onInner X M (rest X M m i n h T y r.1) (given m i n y r.2).2 := by
  have hT' : m.1.tracks (copy h.L).view.rid = some T := hT
  rw [mid_reply hs.pinned]
  simp only [simulator₀, hc, hT']
  rw [if_pos (by exact lt), onInner_bind, advance_via, inner_hash, PMF.bind_map]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨_ | v, Tp⟩
  · rfl
  · refine congrArg (onInner X M · _) ?_
    simp only [rest, follow]
    by_cases hp : i ∈ h.P.preparers
    · rw [if_pos hp, if_pos (by exact hp)]; rfl
    · rw [if_neg hp, if_neg (by exact hp)]; rfl

theorem rest_some (w : Vault G × Tape G) : onInner X M (rest X M m i n h T y (some v)) w =
    (lawWith (inner X M true) (follow M m i h T v) w).bind fun r =>
      sendRight X M (pending m.1 i n (copy (h.took v y).L) r.1, r.2) i n (h.took v y) r.1 := by
  rw [rest, onInner_bind]
  exact congrArg _ (funext fun r => congrArg (onInner X M · _) (sends_pending _ _ _ _).symm)

theorem real_live (hh : Γ.hist i n = some h) (hc : m.1.runs i n = .live (copy h.L)) (u : G.Table) :
    realHost X (.reply i n e y) (realOf m Γ u) =
      if h.v.len < h.P.last then (hashes X m i h e).bind fun r => match r.1 with
        | none => .pure (.stop, { (realOf m Γ u).1 with runs := put (realRun m Γ) i n .stopped }, r.2)
        | some v => onTape X ((fun o => (o.1, { (realOf m Γ u).1 with runs := put (realRun m Γ) i n (.live o.2) })) <$>
            (h.took v y).L.send X (tbl m u h.P) i y) r.2
      else .pure (.stop, { (realOf m Γ u).1 with runs := put (realRun m Γ) i n .stopped }, m.2.2) := by
  have : (realOf m Γ u).1.runs i n = .live h.L := Plain.realRun_live hh hc
  rw [real_eq (c := .reply i n e y) (fun _ h => nomatch h) (fun _ h => nomatch h)]
  simp only [engine, this]
  by_cases lt : h.v.len < h.P.last
  · rw [if_pos (by exact lt), if_pos lt, onTape_bind]
    refine congrArg _ (funext fun r => ?_)
    rcases r with ⟨_ | v, Tp⟩
    · exact onTape_pure _ _ _
    · rfl
  · rw [if_neg (by exact lt), if_neg lt]; exact onTape_pure _ _ _

theorem matches_took (hh : Γ.hist i n = some h) (t : Took h v) (sent : h.sent = h.v.len + 1) (lt : h.v.len < h.P.last)
    (u : G.Table) : Matches X m (Γ.set i n (h.took v y)) u ↔ Matches X m Γ u := by
  have hr : (h.took v y).rid = h.rid := t.rid
  constructor
  · intro k j n' h' hj
    by_cases q : (j, n') = (i, n)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
      obtain rfl : h = h' := Option.some.inj (hh.symm.trans hj)
      obtain ⟨a, b, -⟩ := k j n' _ (set_self ..)
      rw [hr] at a b
      refine ⟨a, fun hp B hB z x h1 h2 h3 h4 => ?_, fun _ g => by omega⟩
      have := b hp B hB z x h1 h2 h3 (by rw [t.entry (by exact h2.trans sent.le)]; exact h4)
      rwa [t.label (by exact h2.trans sent.le), t.at_round (by exact h2.trans sent.le)] at this
    · exact k j n' h' (by rw [set_ne _ _ q, hj])
  · intro k j n' h' hj
    rcases took_cases hj with ⟨rfl, rfl, rfl⟩ | ⟨-, hj⟩
    · obtain ⟨a, b, -⟩ := k j n' h hh
      rw [hr]
      refine ⟨a, fun hp B hB z x h1 h2 h3 h4 => ?_, fun _ g => ?_⟩
      · rw [t.label (by exact h2.trans sent.le), t.at_round (by exact h2.trans sent.le)]
        exact b hp B hB z x h1 h2 h3 (by rw [t.entry (by exact h2.trans sent.le)] at h4; exact h4)
      · have : h.sent = h.P.last + 1 := g
        omega
    · exact k j n' h' hj

theorem put_realRun {m' : Mid G} {c : G.Copy} {T₀ : G.Track} (h₀ : Past G) (e₁ : m'.1 = pending m.1 i n c T₀)
    (e₂ : m'.2.1.F.stand = m.2.1.F.stand) (x : G.Run) :
    put (realRun m' (Γ.set i n h₀)) i n x = put (realRun m Γ) i n x := by
  funext j n'
  by_cases q : j = i ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := q
    rw [Plain.put_self, Plain.put_self]
  · have ne : (j, n') ≠ (i, n) := fun z => q (Prod.mk.inj z)
    rw [Plain.put_ne _ _ q, Plain.put_ne _ _ q]
    unfold realRun
    rw [e₁, e₂, pending_runs_ne _ _ _ ne, set_ne _ _ ne]

/-- After the calls of the hash, off a clash, the run is pending on its new view. -/
theorem followed (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ none) (hh : Γ.hist i n = some h) (hT : m.1.tracks h.rid = some T)
    (hc : m.1.runs i n = .live (copy h.L)) (lt : h.v.len < h.P.last) {Tp : Tape G} (hr : (some v, Tp) ∈ (hashes X m i h e).support)
    (hb : ¬ Tp.bad) : Took h v ∧ ∀ r ∈ (lawWith (inner X M true) (follow M m i h T v) (given m i n y Tp).2).support,
      r.2.2 = Tp ∧ r.1.macs = T.macs ∧ r.2.1.F.hid = m.2.1.F.hid ∧ r.2.1.side = m.2.1.side ∧
      (r.2.1.F.store = m.2.1.F.store ∧ r.2.1.F.stood = m.2.1.F.stood) ∧ r.2.1.F.count = m.2.1.F.count ∧ r.2.1.F.salt = m.2.1.F.salt ∧
      r.2.1.F.stand = m.2.1.F.stand ∧ r.2.1.F.went = m.2.1.F.went ∧
      (∀ rid', (r.2.1.F.records rid').map (·.terms) = (m.2.1.F.records rid').map (·.terms) ∧
        (r.2.1.F.records rid').map (·.req) = (m.2.1.F.records rid').map (·.req)) ∧
      Inv X M (pending m.1 i n (copy (h.took v y).L) r.1, r.2) (Γ.set i n (h.took v y)) (some (i, n)) := by
  obtain ⟨_, _, -, -, k⟩ := hs.run i n h hh
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := mem_advance k.leads lt hr
  exact ⟨⟨a2, a3, a4⟩, inv_follow (m := given m i n y Tp) ok hX ((hs.give _).hashes _ _ hr hb) hh hc hT lt
    (Plain.put_self _ _ _ _) a1 a2 a3 a4 a5 a6 fun hp => a7 hp (k.clear hp)⟩

theorem track_pending (s : G.Sim) (T₀ : G.Track) : (pending s i n (copy (h.took v y).L) T₀).tracks (h.took v y).rid = some T₀ := by
  simp only [pending, Sim.note]
  exact update_self ..
end Reply
open Reply

theorem keeps_reply (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ none) (e : G.Str) (y : G.Entry) :
    Keeps X M (mid X M true (.reply i n e y) m) := by
  by_cases hl : ∃ c, m.1.runs i n = .live c
  · obtain ⟨c, hc⟩ := hl
    obtain ⟨h, B, T, hh, hB, hT, hc, sent⟩ := live hs hc
    by_cases lt : h.v.len < h.P.last
    · rw [mid_live hs hT hc lt]
      refine Keeps.bind _ fun ⟨o, Tp⟩ hr => ?_
      by_cases hb : Tp.bad
      · exact Keeps.of_bad (clash_onInner hb _)
      rcases o with _ | v
      · have k : Inv X M (given m i n y Tp) Γ none := (hs.give _).hashes _ _ hr hb
        exact Plain.keeps_pure (fail_law k hh hc) (k.fails hh (by rw [hc]; nofun)).2
      · rw [rest_some]
        exact Keeps.bind _ fun r hr' => keeps_send ok hX ((followed ok hX hs hh hT hc lt hr hb).2 r hr').2.2.2.2.2.2.2.2.2.2
          (set_self ..) (track_pending _ _)
    · exact Plain.keeps_pure (mid_late hs hh hT hc lt) ((hs.give _).fails hh (by rw [hc]; nofun)).2
  · exact Plain.keeps_pure (mid_void hs fun c q => hl ⟨c, q⟩) (hs.give _)

theorem links_reply (ok : G.Ok) (hX : X.Ok M) (hs : Backed X M m Γ none) (e : G.Str) (y : G.Entry) :
    Linked X M m Γ (fun u => realHost X (.reply i n e y) (realOf m Γ u)) (mid X M true (.reply i n e y) m) 0 := by
  by_cases hl : ∃ c, m.1.runs i n = .live c
  · obtain ⟨c, hc⟩ := hl
    obtain ⟨h, B, T, hh, hB, hT, hc, sent⟩ := live hs.1 hc
    have stop : ∀ Tp, Inv X M (given m i n y Tp) Γ none → Linked X M m Γ
        (fun u => .pure ((Sent.stop : G.Sent), { (realOf m Γ u).1 with runs := put (realRun m Γ) i n .stopped }, Tp))
        (.pure (.stop, failed (given m i n y Tp) i n)) 0 := fun Tp k =>
      Linked.pure hs.2 (k.fails hh (by rw [hc]; nofun)).2 (fun _ => Iff.rfl) fun u _ => by
        rw [show realRun m Γ = realRun (given m i n y Tp) Γ from rfl, ← Plain.realRun_over hh]; rfl
    by_cases lt : h.v.len < h.P.last
    · simp only [real_live hh hc, if_pos lt]
      rw [mid_live hs.1 hT hc lt]
      refine Linked.bind _ fun ⟨o, Tp⟩ hr => ?_
      by_cases hb : Tp.bad
      · exact Linked.of_bad fun r hr' => .inl (clash_onInner hb _ r hr')
      rcases o with _ | v
      · have k : Inv X M (given m i n y Tp) Γ none := (hs.1.give _).hashes _ _ hr hb
        rw [show onInner X M (rest X M m i n h T y none) (given m i n y Tp).2 = _ from fail_law k hh hc]
        exact stop Tp k
      · rw [rest_some]
        obtain ⟨t, f⟩ := followed (y := y) ok hX hs.1 hh hT hc lt hr hb
        refine Linked.bind_right _ fun r hr' => ?_
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, k⟩ := f r hr'
        have same (u) : Matches X (pending m.1 i n (copy (h.took v y).L) r.1, r.2) (Γ.set i n (h.took v y)) u ↔ Matches X m Γ u := by
          refine (matches_congr (m := m) (m' := (pending m.1 i n (copy (h.took v y).L) r.1, r.2)) (Γ := Γ.set i n (h.took v y)) a3 a4 rfl (fun rid => ?_) (fun rid => (a10 rid).1) rfl rfl rfl u).trans
            (matches_took hh t sent lt u)
          show (update m.1.tracks v.rid _ rid).map _ = _
          rw [t.rid]
          by_cases q : rid = h.rid
          · rw [q, update_self, hT, Option.map_some, Option.map_some, a2]
          · rw [update_of_ne q]
        refine Linked.congr_left hs.2 (Linked.move (links_send (y := y) ok hX ⟨k, hs.2.imp fun u a => (same u).2 a⟩ (set_self ..)
          (track_pending _ _) ?_) same) fun u _ => ?_
        · show update h.entry (v.len + 1) _ (h.sent + 1) = _
          rw [sent, ← t.len, update_self]
        · have e₁ : tbl (pending m.1 i n (copy (h.took v y).L) r.1, r.2) u = tbl m u :=
            tbl_congr (m' := (pending m.1 i n (copy (h.took v y).L) r.1, r.2)) a3 a4 rfl u
          have e₂ := put_realRun (Γ := Γ) (m := m) (m' := (pending m.1 i n (copy (h.took v y).L) r.1, r.2)) (h.took v y) rfl a8
          simp only [sendLeft, realOf, e₁, e₂, glue, a1, a3, a4, a5.1, a5.2, a6, a7, a9]
          rfl
    · simp only [real_live hh hc, if_neg lt]
      rw [mid_late hs.1 hh hT hc lt]
      exact stop _ (hs.1.give _)
  · have hl' : ∀ c, m.1.runs i n ≠ .live c := fun c q => hl ⟨c, q⟩
    refine Plain.same hs.2 .stop (given m i n y m.2.2) Γ (fun u _ => Plain.realHost_pure ?_) (mid_void hs.1 hl') (hs.1.give _)
      fun _ => Iff.rfl
    show lift (engine X (.reply i n e y) (realOf m Γ u).1) = _
    rcases q : (realOf m Γ u).1.runs i n with _ | L | L | _ | ⟨_, _⟩
    case live => exact absurd q (Plain.realRun_not_live hl' L)
    all_goals simp only [engine, q]; rfl

end SeedEngine.Proof.Game
