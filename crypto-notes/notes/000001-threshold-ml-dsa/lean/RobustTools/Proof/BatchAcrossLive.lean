import RobustTools.Proof.BatchAcrossPlain
/-! The steps in which a run goes on, takes a reply, or takes its outputs. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]
variable {X : G.Profile} {M : G.Program → G.Matching} {m : Mid G} {Γ : Ghost G} {i j : G.H} {n : ℕ} {h : Past G} {B : G.Record}
  {T : G.Track} {P : G.Program} {rid : G.Dg}
variable {y₀ : G.Entry} {a : Aux G} {e : G.Str}

/-- The run in the protocol, from the run in the middle game. -/
theorem real_of (hs : Inv X M m Γ none) (u : G.Table) (i : G.H) (n : ℕ) :
    (∀ L, (realOf m Γ u).1.runs i n = .joining L → m.1.runs i n = .joining (copy L)) ∧
    ∀ L, (realOf m Γ u).1.runs i n = .live L → m.1.runs i n = .live (copy L) := by
  constructor <;> intro L q <;> rw [← mirror_real hs, show realRun m Γ i n = _ from q] <;> rfl

/-! ## Join -/

theorem shadow_enter (hc : m.1.runs i n = .joining (copy h.L)) :
    shadow y₀ X M (.enter i n) m a = if ¬ a.spoiled h.rid ∧ AllIn m.1.runs h.P h.rid ∧ m.1.tracks h.rid ≠ none then
      (mid X M true (.join i n (macs m.1 i (copy h.L)) fun _ => y₀) m).map fun r => ((spoken r.1 (r.2.1.runs i n), a), r.2)
    else .pure ((none, a), m) := by
  split_ifs with k
  · exact shadow_map (c := .enter i n) nofun (fun b s => spoken b (s.runs i n)) (by simp only [plusMid, hc]; exact if_pos k)
  · exact shadow_pure (c := .enter i n) nofun (by simp only [plusMid, hc]; exact if_neg k)

theorem shadow_enter_void (hc : ∀ c, m.1.runs i n ≠ .joining c) : shadow y₀ X M (.enter i n) m a = .pure ((none, a), m) :=
  shadow_pure (c := .enter i n) nofun (by
    rcases q : m.1.runs i n with _ | L | L | _
    case joining => exact absurd q (hc L)
    all_goals simp only [plusMid, q])

theorem links_enter (sure : Sure X M) (hs : Backed X M m Γ none) :
    Linked X M m Γ (fun u => leftOf y₀ X M (.enter i n) a (realOf m Γ u)) (shadow y₀ X M (.enter i n) m a) 0 := by
  by_cases hl : ∃ c, m.1.runs i n = .joining c
  · obtain ⟨c, hc⟩ := hl
    obtain ⟨h, B, T, hh, hB, hT, hc, h0, st⟩ := Plain.joining hs.1 hc
    have q (u) : (realOf m Γ u).1.runs i n = .joining h.L := Plain.realRun_joining hh hc
    by_cases k : ¬ a.spoiled h.rid ∧ AllIn m.1.runs h.P h.rid
    · obtain ⟨B', T', w⟩ := here hs.1 k.2
      obtain rfl : T = T' := Option.some.inj (hT.symm.trans w.track)
      have hy : Plain.Meets m i h T (macs m.1 i (copy h.L)) := ⟨fun l hl => by
        rw [(w.robust sure hs.1).2.1] at hl
        obtain ⟨n', h', a', b', -⟩ := w.runs l (mem_of_mem_erase hl)
        exact (w.run hs.1 a' b').record.2.2.2, by simp only [macs, show (copy h.L).view.rid = h.rid from rfl, hT]; rfl⟩
      have same (u) : Matches X (Plain.gone m i n h fun _ => y₀) (Γ.set i n (Plain.ready m i h fun _ => y₀)) u ↔ Matches X m Γ u :=
        Plain.alter_matches (m := Plain.handed m i n fun _ => y₀) hh _ _ _ _ _ (fun r a b => by omega) u
      rw [shadow_enter hc, if_pos ⟨k.1, k.2, by rw [hT]; nofun⟩, Plain.mid_pass hs.1 hh hB hT hc st hy]
      refine Linked.congr_left hs.2 (linked_state (Linked.move (links_send (y := y₀) sure.ok sure.profile
        ⟨Plain.inv_gone hs.1 hh hT hc h0 hy.1, hs.2.imp fun u a => (same u).2 a⟩ (set_self ..) hT ?_) same)
        (fun b s => (spoken b (mirror (s.1.runs i n)), a)) (fun b m' => (spoken b (m'.1.runs i n), a))
        fun b m' Γ' u k' => by rw [← mirror_real k']; rfl) fun u hu => ?_
      · show update h.entry 1 _ (h.sent + 1) = _
        rw [h0, update_self]; rfl
      · simp only [leftOf, plusReal, q, mirrors_real hs.1]
        rw [if_pos (by exact k), PMF.map_comp, Plain.real_join hh hc, if_pos (by rfl)]
        simp only [sendLeft, realOf, Plain.gone, Plain.ready, Plain.realRun_moved, Plain.put_put]
        rfl
    · refine links_read hs (c := .enter i n) (by rw [shadow_enter hc, if_neg fun z => k ⟨z.1, z.2.1⟩]) fun u _ => ?_
      simp only [plusReal, q, mirrors_real hs.1]
      exact if_neg k
  · refine links_read hs (c := .enter i n) (shadow_enter_void fun c q => hl ⟨c, q⟩) fun u _ => ?_
    rcases q : (realOf m Γ u).1.runs i n with _ | L | L | _ | ⟨_, _⟩
    case joining => exact absurd ⟨_, (real_of hs.1 u i n).1 L q⟩ hl
    all_goals simp only [plusReal, q]

theorem keeps_enter (sure : Sure X M) (hs : Inv X M m Γ none) : Keeps X M (shadow y₀ X M (.enter i n) m a) := by
  by_cases hl : ∃ c, m.1.runs i n = .joining c
  · obtain ⟨c, hc⟩ := hl
    obtain ⟨h, B, T, hh, hB, hT, hc, -⟩ := Plain.joining hs hc
    rw [shadow_enter hc]
    split_ifs
    · intro r hr
      obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact keeps_join sure.ok sure.profile hs _ _ w hw
    · exact Keeps.pure fun _ => ⟨_, hs⟩
  · rw [shadow_enter_void fun c q => hl ⟨c, q⟩]
    exact Keeps.pure fun _ => ⟨_, hs⟩

/-! ## Replies -/

/-- What follows the calls of the hash. -/
def after (X : G.Profile) (M : G.Program → G.Matching) (m : Mid G) (i : G.H) (n : ℕ) (h : Past G) (T : G.Track) (y : G.Entry)
    (r : Option G.View × Tape G) : PMF (G.Sent × Mid G) :=
  match r.1 with
  | none => .pure (.stop, Reply.given m i n y r.2)
  | some v => onInner X M (Reply.rest X M m i n h T y (some v)) (Reply.given m i n y r.2).2

theorem shadow_hear (hs : Inv X M m Γ none) (hT : m.1.tracks h.rid = some T) (hc : m.1.runs i n = .live (copy h.L))
    (k : ¬ a.spoiled h.rid) : shadow y₀ X M (.hear i n e) m a = PMF.map (fun r => ((spoken r.1 (r.2.1.runs i n), a), r.2))
      (if h.v.len < h.P.last then (Reply.hashes X m i h e).bind (after X M m i n h T y₀) else .pure (.stop, Reply.given m i n y₀ m.2.2)) := by
  have hT' : m.1.tracks (copy h.L).view.rid = some T := hT
  rw [shadow_map (c := .hear i n e) nofun (p := usr (.give i n fun _ => y₀) >>= fun _ => takes₀ X M m.1 i n (copy h.L) e)
    (fun b s => spoken b (s.runs i n)) (by simp only [plusMid, hc]; rw [if_pos (by exact k), map_bind]),
    onInner_congr (seq_give hs.pinned i n _ _)]
  refine congrArg _ ?_
  simp only [takes₀, hT']
  by_cases lt : h.v.len < h.P.last
  · rw [if_pos (by exact lt), if_pos lt, onInner_bind, advance_via, inner_hash, PMF.bind_map]
    refine congrArg _ (funext fun r => ?_)
    rcases r with ⟨_ | v, Tp⟩
    · exact onInner_pure _ _ _
    · refine congrArg (onInner X M · _) ?_
      simp only [Reply.rest, Reply.follow]
      by_cases hp : i ∈ h.P.preparers
      · rw [if_pos hp, if_pos (by exact hp)]; rfl
      · rw [if_neg hp, if_neg (by exact hp)]; rfl
  · rw [if_neg (by exact lt), if_neg lt]; exact onInner_pure _ _ _

theorem shadow_hear_void (hc : ∀ c, m.1.runs i n = .live c → a.spoiled c.view.rid) : shadow y₀ X M (.hear i n e) m a = .pure ((none, a), m) :=
  shadow_pure (c := .hear i n e) nofun (by
    rcases q : m.1.runs i n with _ | L | L | _
    case live => simp only [plusMid, q]; exact if_neg (not_not.2 (hc L q))
    all_goals simp only [plusMid, q])

theorem keeps_hear (sure : Sure X M) (hs : Inv X M m Γ none) : Keeps X M (shadow y₀ X M (.hear i n e) m a) := by
  by_cases hl : ∃ c, m.1.runs i n = .live c ∧ ¬ a.spoiled c.view.rid
  · obtain ⟨c, hc, k⟩ := hl
    obtain ⟨h, B, T, hh, hB, hT, hc', sent⟩ := Reply.live hs hc
    obtain rfl : c = copy h.L := by rw [hc] at hc'; cases hc'; rfl
    rw [shadow_hear hs hT hc k]
    refine fun r hr => ?_
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine (?_ : Keeps X M _) w hw
    split_ifs with lt
    · refine Keeps.bind _ fun ⟨o, Tp⟩ hr => ?_
      rcases o with _ | v
      · exact Keeps.pure fun hb => ⟨_, (hs.give _).hashes _ _ hr hb⟩
      · by_cases hb : Tp.bad
        · exact Keeps.of_bad (clash_onInner hb _)
        simp only [after]
        rw [Reply.rest_some]
        exact Keeps.bind _ fun r hr' => keeps_send sure.ok sure.profile
          ((Reply.followed sure.ok sure.profile hs hh hT hc lt hr hb).2 r hr').2.2.2.2.2.2.2.2.2.2 (set_self ..) (Reply.track_pending _ _)
    · exact Keeps.pure fun _ => ⟨_, hs.give _⟩
  · rw [shadow_hear_void fun c q => not_not.1 fun z => hl ⟨c, q, z⟩]
    exact Keeps.pure fun _ => ⟨_, hs⟩

theorem links_hear (sure : Sure X M) (hs : Backed X M m Γ none) :
    Linked X M m Γ (fun u => leftOf y₀ X M (.hear i n e) a (realOf m Γ u)) (shadow y₀ X M (.hear i n e) m a) 0 := by
  by_cases hl : ∃ c, m.1.runs i n = .live c ∧ ¬ a.spoiled c.view.rid
  · obtain ⟨c, hc, k⟩ := hl
    obtain ⟨h, B, T, hh, hB, hT, hc', sent⟩ := Reply.live hs.1 hc
    obtain rfl : c = copy h.L := by rw [hc] at hc'; cases hc'; rfl
    have q (u) : (realOf m Γ u).1.runs i n = .live h.L := Plain.realRun_live hh hc
    rw [shadow_hear hs.1 hT hc k]
    refine Linked.congr_left hs.2 (linked_state (left := fun u => if h.v.len < h.P.last then (Reply.hashes X m i h e).bind fun r =>
        match r.1 with
        | none => .pure (.stop, (realOf m Γ u).1, r.2)
        | some v => onTape X ((fun o => (o.1, { (realOf m Γ u).1 with runs := put (realRun m Γ) i n (.live o.2) })) <$>
            (h.took v y₀).L.send X (tbl m u h.P) i y₀) r.2
      else .pure (.stop, realOf m Γ u)) ?_
      (fun b s => (spoken b (mirror (s.1.runs i n)), a)) (fun b m' => (spoken b (m'.1.runs i n), a))
      fun b m' Γ' u k' => by rw [← mirror_real k']; rfl) fun u _ => ?_
    · by_cases lt : h.v.len < h.P.last
      · simp only [if_pos lt]
        refine Linked.bind _ fun ⟨o, Tp⟩ hr => ?_
        rcases o with _ | v
        · exact Linked.pure' hs.2 fun hb => ⟨Γ, (hs.1.give _).hashes _ _ hr hb, fun _ => Iff.rfl, fun _ _ => rfl⟩
        by_cases hb : Tp.bad
        · exact Linked.of_bad fun r hr' => .inl (clash_onInner hb _ r hr')
        simp only [after]
        rw [Reply.rest_some]
        obtain ⟨t, f⟩ := Reply.followed (y := y₀) sure.ok sure.profile hs.1 hh hT hc lt hr hb
        refine Linked.bind_right _ fun r hr' => ?_
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, k⟩ := f r hr'
        have same (u) : Matches X (pending m.1 i n (copy (h.took v y₀).L) r.1, r.2) (Γ.set i n (h.took v y₀)) u ↔ Matches X m Γ u := by
          refine (matches_congr (m := m) (m' := (pending m.1 i n (copy (h.took v y₀).L) r.1, r.2)) (Γ := Γ.set i n (h.took v y₀))
            a3 a4 rfl (fun rid => ?_) (fun rid => (a10 rid).1) rfl rfl rfl u).trans (Reply.matches_took hh t sent lt u)
          show (update m.1.tracks v.rid _ rid).map _ = _
          rw [t.rid]
          by_cases q : rid = h.rid
          · rw [q, update_self, hT, Option.map_some, Option.map_some, a2]
          · rw [update_of_ne q]
        refine Linked.congr_left hs.2 (Linked.move (links_send (y := y₀) sure.ok sure.profile ⟨k, hs.2.imp fun u a => (same u).2 a⟩
          (set_self ..) (Reply.track_pending _ _) ?_) same) fun u _ => ?_
        · show update h.entry (v.len + 1) _ (h.sent + 1) = _
          rw [sent, ← t.len, update_self]
        · have e₁ : tbl (pending m.1 i n (copy (h.took v y₀).L) r.1, r.2) u = tbl m u :=
            tbl_congr (m' := (pending m.1 i n (copy (h.took v y₀).L) r.1, r.2)) a3 a4 rfl u
          have e₂ := Reply.put_realRun (Γ := Γ) (m := m) (m' := (pending m.1 i n (copy (h.took v y₀).L) r.1, r.2)) (h.took v y₀) rfl a8
          simp only [sendLeft, realOf, e₁, e₂, glue, a1, a3, a4, a5.1, a5.2, a6, a7, a9]
          rfl
      · simp only [if_neg lt]
        exact Linked.pure hs.2 (hs.1.give _) (fun _ => Iff.rfl) fun _ _ => rfl
    · simp only [leftOf, plusReal, q]
      rw [if_pos (by exact k), PMF.map_comp, Reply.real_live hh hc]
      split_ifs
      · rw [PMF.map_bind, PMF.map_bind]
        refine congrArg _ (funext fun r => ?_)
        rcases r with ⟨_ | v, Tp⟩
        · simp only [PMF.pure_map, Function.comp, Plain.put_self, if_true]; rfl
        · simp only [onTape_map, PMF.map_comp]
          refine congrArg (PMF.map · _) (funext fun o => ?_)
          simp only [Function.comp, Plain.put_self, reduceCtorEq, if_false]
      · simp only [PMF.pure_map, Function.comp, Plain.put_self, if_true]; rfl
  · refine links_read hs (c := .hear i n e) (shadow_hear_void fun c q => not_not.1 fun z => hl ⟨c, q, z⟩) fun u _ => ?_
    rcases q : (realOf m Γ u).1.runs i n with _ | L | L | _ | ⟨_, _⟩
    case live => simp only [plusReal, q]; exact if_neg fun z => hl ⟨_, (real_of hs.1 u i n).2 L q, z⟩
    all_goals simp only [plusReal, q]

end RobustTools.Proof.Batch
