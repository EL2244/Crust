import MoulinHelped.Adaptive.Proof.CheckOnB
/-! # A reply to the crew, in the game and in the view -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}
variable {b : PrepRun G} {i j : Party G} {u : ℕ → Pair}

namespace Reply
theorem seen_transcript (seat : S.Seat c a) (h : Takes z S.I c r p a k) : (seen S z c a).transcript = a.transcript ∧ (seen S z c a).party = a.party := by
  by_cases hp : a.transcript.past = []
  · have ns : a.transcript.sid ≠ some S.I := by simp [Transcript.sid, hp]
    simp only [seen, if_pos seat, if_neg ns, idle, ← seat.2.1, ← hp, and_self]
  · simp only [seen, if_pos seat, if_pos (sid_old h hp), mask, and_self]
/-- The view takes the reply too. -/
theorem hears_view (hS : S.Ok) (ht : Tame z) (hl : Live S z) (ha : a.party ∈ S.crew) (h : Takes z S.I c r p a k)
    (he : ∀ y ∈ a.log, y.1.echo ⊆ S.I.1.parties) :
    (letI := Bad.of S.C; (view S z).hears c r (priv S z c r p a)) = some (.inr k) := by
  have seat := takes_seat ht ha h
  obtain ⟨tr, pa⟩ := seen_transcript seat h
  obtain ⟨a', e, hy, hn⟩ := (@hears_inr (Bad.of z.fallen) _ _ _ _ _ _).1 h.2.2
  cases h.1.symm.trans e
  obtain ⟨k₀, s, b₀, hw, hlog, ⟨c1, c2⟩, hk⟩ := (@take_inr (Bad.of z.fallen) _ _ _ _ _ _ _ _ _ _ _ _).1 hy
  rw [takes_names hS h] at c1 c2 hk
  let := Bad.of S.C
  refine hears_inr.2 ⟨_, view_get.2 ⟨a, h.1, rfl⟩, take_inr.2 ⟨k₀, s, b₀, ?_, ?_, ⟨by rw [pa]; exact c1, fun j hj => ⟨notMem_empty _, fun hC => ?_⟩⟩, hk⟩,
    by rw [tr, pa]; simpa only [view, List.length_mapIdx] using hn⟩
  · unfold seen
    rw [if_pos seat]
    split_ifs with h1 h2
    · exact hw
    · exact hw
    · exact absurd (sid_old h h2) h1
  · unfold seen
    rw [if_pos seat]
    split_ifs with h1 h2
    · exact hlog
    · rw [← hlog, ((ht c a h.1).2.2 h2).1]; rfl
    · exact absurd (sid_old h h2) h1
  rw [pa] at hj
  rw [corrupt_of] at hC
  have hp : a.transcript.past ≠ [] := fun hp => by
    rw [((ht c a h.1).2.2 hp).1] at hlog
    cases hlog
    simp at hj
  have hs := sid_old h hp
  have hjc : j ∈ S.crew := mem_sdiff.2 ⟨he _ (List.mem_of_mem_head? hlog) (mem_of_mem_erase hj), hC⟩
  obtain ⟨far, τ, hτ, t1, t2, t3⟩ := (c2 j hj).2 (by rw [corrupt_of]; exact fun m => disjoint_left.1 hl.1 m hjc)
  refine ⟨fun ⟨n2, d⟩ => far ⟨tr ▸ n2, ?_⟩, τ, List.mem_filter.2 ⟨hτ, by simp [t1, t2, hjc, hs]⟩, t1, t2.trans tr.symm, by rw [pa]; exact t3⟩
  have m : seen S z c a = mask S z a := by simp only [seen, if_pos seat, if_pos hs]
  rw [m] at d
  rcases d with d | ⟨b', hb', d⟩
  · exact .inl (by simpa only [mask, if_neg hC, if_pos (mem_sdiff.1 hjc).1] using d)
  · have hx := List.find?_some hb'
    simp only [decide_eq_true_eq] at hx
    obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hb')
    obtain ⟨b, hb, sb, hsb, rfl⟩ := view_in hc' (hx.2.2.trans hs)
    refine .inr ⟨b, ?_, by simpa only [mask, if_neg (mem_sdiff.1 ha).2, if_pos (mem_sdiff.1 ha).1] using d⟩
    unfold World.peerRun
    generalize e : List.find? _ z.w.runs = o
    rcases o with _ | x
    · have := List.find?_eq_none.1 e b (List.mem_of_getElem? hb)
      simp [hsb, hs, show b.party = j from hx.1] at this
    · have hx' := List.find?_some e
      simp only [decide_eq_true_eq] at hx'
      obtain ⟨c'', hc''⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some e)
      obtain rfl := tame_one ht sb.2.2 hc'' (hx'.1.trans hx.1.symm) (hx'.2.2.trans hs)
      exact hc''.symm.trans hb

theorem own_got (ht : Tame z) (hl : Live S z) (ha : a.party ∈ S.crew) (h : Takes z S.I c r p a k) :
    (letI := Bad.of S.C; (S.settab V (tab S z c r p a)).own (mask S z (got z c r p a u))) = owned z (got z c r p a u) := by
  have seat := takes_seat ht ha h
  refine own_mask (z := put z c (got z c r p a u) []) hl.1 ha (got_sid h) ?_ ?_
  · rw [keys_put ht seat h.1 (b := got z c r p a u) rfl (got_sid h), if_pos (show (got z c r p a u).party = a.party from rfl)]; rfl
  · rw [table_put (b := got z c r p a u) ht ha h rfl (got_sid h) (got_streams h)]; rfl
theorem feeds_view (hS : S.Ok) (ht : Tame z) (hl : Live S z) (ha : a.party ∈ S.crew) (h : Takes z S.I c r p a k)
    (he : ∀ y ∈ a.log, y.1.echo ⊆ S.I.1.parties) : S.Feeds (view S z) (tab S z c r p a) c r (priv S z c r p a) (seen S z c a) k := by
  have seat := takes_seat ht ha h
  refine ⟨view_get.2 ⟨a, h.1, rfl⟩, by rw [(seen_transcript seat h).1]; exact h.2.1, hears_view hS ht hl ha h he, ?_, fun b' hb' hs => ?_⟩
  · simp only [Spot.Lone, view]
    split_ifs
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 hb'
  obtain ⟨b, hb, sb, hsb, rfl⟩ := view_in hc' hs
  refine Eq.trans (b := owned z b) (own_mask (z := put z c (got z c r p a 0) []) hl.1 sb.1 hsb ?_ rfl) (own_mask hl.1 sb.1 hsb (tame_keys ht hb hsb) ?_).symm
  · rw [keys_put ht seat h.1 (b := got z c r p a 0) rfl (got_sid h)]
    split_ifs with e
    · obtain rfl := tame_one ht seat.2.2 hb e hsb
      cases h.1.symm.trans hb
      exact got_old h fun hp => by simp [Transcript.sid, hp] at hsb
    · exact tame_keys ht hb hsb
  · exact if_pos ⟨b, List.mem_of_getElem? hb, sb.1, hsb⟩
theorem view_put (ht : Tame z) (ha : a.party ∈ S.crew) (h : Takes z S.I c r p a k) (hb : b.party = a.party) (hk : b.transcript.task = a.transcript.task)
    (hs : b.transcript.sid = some S.I) (e : (owned z b).streams = (owned z (got z c r p a 0)).streams) (τ : List (Tag G)) :
    view S (put z c b τ) = ⟨(view S z).runs.set c (mask S z b), τ.filter fun τ => τ.1 ∈ S.crew ∧ τ.2.1.sid = some S.I, [(S.I, tab S z c r p a)], []⟩ := by
  have seat := takes_seat ht ha h
  have hlt := (List.getElem?_eq_some_iff.1 h.1).1
  have sb : S.Seat c b := ⟨hb ▸ ha, hk.trans seat.2.1, hb ▸ seat.2.2⟩
  simp only [view]
  congr 1
  · refine List.ext_getElem? fun n => ?_
    simp only [put, List.getElem?_mapIdx, List.getElem?_set, List.length_mapIdx]
    split_ifs with e
    · subst e
      simp only [Option.map_some, seen, if_pos sb, if_pos hs]; rfl
    · rfl
  · rw [if_pos ⟨b, List.mem_of_getElem? (List.getElem?_set_self hlt), sb.1, hs⟩, table_put ht ha h hb hs e]
theorem went_view (hS : S.Ok) (ht : Tame z) (hl : Live S z) (ha : a.party ∈ S.crew) (h : Takes z S.I c r p a k) (u : ℕ → Pair) :
    (went z c r p a k u).1 = (S.went (S.settab (view S z) (tab S z c r p a)) c r (priv S z c r p a) (seen S z c a) k u).1 ∧
    view S (went z c r p a k u).2 = (S.went (S.settab (view S z) (tab S z c r p a)) c r (priv S z c r p a) (seen S z c a) k u).2 := by
  have o := own_got (V := view S z) (u := u) ht hl ha h
  unfold Spot.went
  rw [heard_seen hS ht hl ha h]
  have rest : view S (put z c (got z c r p a u) z.w.tags) = { S.settab (view S z) (tab S z c r p a) with
      runs := (view S z).runs.set c (mask S z (got z c r p a u)) } := view_put (b := got z c r p a u) ht ha h rfl rfl (got_sid h) (got_streams h) _
  cases k with
  | send s K =>
    simp only [go, World.flown, o]
    refine ⟨rfl, ?_⟩
    have sid : (got z c r p a u).transcript.sid = some S.I := got_sid h
    refine (view_put (b := { got z c r p a u with wait := some K, log := (s, s.body (owned z (got z c r p a u))) :: a.log }) ht ha h rfl rfl sid
      (got_streams h) (if a.party ∈ s.echo then (a.party, (got z c r p a u).transcript, (s.body (owned z (got z c r p a u))).entry) :: z.w.tags
        else z.w.tags)).trans ?_
    simp only [Spot.settab]
    congr 1
    show _ = if a.party ∈ s.echo then _ else _
    split_ifs
    · rw [List.filter_cons_of_pos (by simp [ha, sid])]; rfl
    · rfl
  | done κ => exact ⟨rfl, rest⟩
  | fail => exact ⟨rfl, rest⟩
  | ask y _ => exact y.elim
end Reply

/-- The reply is a reply in the view, with the same answer. -/
theorem view_on (hS : S.Ok) (ht : Tame z) (hl : Live S z) (hv : S.Sane (view S z)) (hT : (z.w.tables.lookup S.I).isSome)
    (ha : a.party ∈ S.crew) (h : Takes z S.I c r p a k) : ∃ (a' : PrepRun G) (p' : Private G) (T : Table G), dith a' = dith a ∧
    a'.transcript = a.transcript ∧ ∀ D, S.Inner D → S.Feeds ((view S z).bump S.I D) (T + D) c r p' a' k ∧ ∀ u,
      (went (bump z S.I D) c r p a k u).1 = (S.went (S.settab (view S z) (T + D)) c r p' a' k u).1 ∧
      view S (went (bump z S.I D) c r p a k u).2 = (S.went (S.settab (view S z) (T + D)) c r p' a' k u).2 := by
  have seat := Reply.takes_seat ht ha h
  obtain ⟨tr, pa⟩ := Reply.seen_transcript seat h
  have he : ∀ y ∈ a.log, y.1.echo ⊆ S.I.1.parties := by
    by_cases hp : a.transcript.past = []
    · rw [((ht c a h.1).2.2 hp).1]; simp
    · have := echo_sub hv (Reply.view_get.2 ⟨a, h.1, rfl⟩) (by rw [tr, seat.2.1]; exact hS.plain)
      rw [tr, seat.2.1] at this
      simpa only [seen, if_pos seat, if_pos (Reply.sid_old h hp), mask] using this
  refine ⟨seen S z c a, Reply.priv S z c r p a, Reply.tab S z c r p a, ?_, tr, fun D hD => ?_⟩
  · have o : (seen S z c a).own.2 = a.own.2 := by
      by_cases hp : a.transcript.past = []
      · have ns : a.transcript.sid ≠ some S.I := by simp [Transcript.sid, hp]
        simp only [seen, if_pos seat, if_neg ns, idle, ((ht c a h.1).2.2 hp).2.2.1]
      · simp only [seen, if_pos seat, if_pos (Reply.sid_old h hp), mask]
    simp only [dith, Draws, tr, pa, o]
  have h' : Takes (bump z S.I D) S.I c r p a k := h
  have e1 : seen S (bump z S.I D) c a = seen S z c a := by
    by_cases h2 : a.transcript.sid = some S.I
    · simp only [seen, if_pos seat, if_pos h2, Reply.mask_bump hD h2]
    · simp only [seen, if_pos seat, if_neg h2]
  have e2 : Reply.priv S (bump z S.I D) c r p a = Reply.priv S z c r p a :=
    congrArg (fun b : PrepRun G => (⟨b.own.1.named, p.received, ∅⟩ : Private G)) (Reply.mask_bump (b := Reply.got z c r p a 0) hD (Reply.got_sid h))
  have e3 : Reply.tab S (bump z S.I D) c r p a = Reply.tab S z c r p a + D := Reply.table_bump (z := Reply.put z c (Reply.got z c r p a 0) []) hT hD
  have f := Reply.feeds_view hS (tame_bump ht) (z := bump z S.I D) hl ha h' he
  have w := Reply.went_view hS (tame_bump ht) (z := bump z S.I D) hl ha h'
  rw [e1, e2, e3, view_bump hT hD] at f w
  exact ⟨f, w⟩
/-- Where the answers agree, the states differ in the table alone. -/
theorem went_bump {u} (e : (went (bump z I D) c r p a k u).1 = (went z c r p a k u).1) :
    (went (bump z I D) c r p a k u).2 = bump (went z c r p a k u).2 I D := by
  cases k with
  | send s K =>
    have e' := Response.sent.inj e
    simp only [went, go, World.flown] at e' ⊢
    rw [e']; rfl
  | _ => rfl
end MoulinHelped.Adaptive.Chk
