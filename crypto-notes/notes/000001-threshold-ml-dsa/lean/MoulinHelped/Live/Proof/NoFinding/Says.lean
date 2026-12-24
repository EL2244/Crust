import MoulinHelped.Live.Proof.NoFinding.Clean
import MoulinHelped.Proof.Findings.Clean
open MoulinMajority
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped MoulinMajority
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {g : Oracles} {D : Driver G} {m : CoordRuns G} {t : Task G} {h : RoundLog G}
  {s₀ s s' : FaithfulState G} {i : Party G} {v : View G} {w : Party G → Response G}

theorem says_start (hp : s.phase = .early i) (hv : s.views = none) (hs : Says g D s v w s') :
    ∃ T, s' = { s with T := T, views := some [] } ∧ w = fun j => firstMessage (s'.holds [] j) (s'.stepsAfter [] j) := by
  unfold Says FaithfulState.step at hs
  simp only [hp, hv] at hs
  rw [Hop.fixed_map, PMF.mem_support_map_iff] at hs
  obtain ⟨T, -, e⟩ := hs
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  subst e2
  exact ⟨T, by rw [← hp], e1.symm⟩
theorem says_stop {l} (hp : s.phase = .early i) (hv : s.views = some l) (hx : ∃ j k d, v.said j = .disclosed k d) (hs : Says g D s v w s') :
    w = (fun j => .disclosed (s.holds l j).streams (s.holds l j).dither) ∧ s' = s.batchOver (some {}) := by
  unfold Says FaithfulState.step at hs
  simp only [hp, hv] at hs
  rw [if_pos (by obtain ⟨j, k, d, e⟩ := hx; exact ⟨j, by rw [e]⟩)] at hs
  exact Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 hs)
theorem says_reply {l f k} (hp : s.phase = .early i) (hv : s.views = some l) (hx : ∀ j k d, v.said j ≠ .disclosed k d)
    (fly : s.stepsAfter (l ++ [{ v with said := fun _ => .quiet }]) i = .send f k) (hs : Says g D s v w s') :
    let l' := l ++ [{ v with said := fun _ => .quiet }]
    w = (fun j => firstMessage (s.holds l' j) (s.stepsAfter l' j)) ∧ s' = { s with views := some l' } := by
  unfold Says FaithfulState.step at hs
  simp only [hp, hv] at hs
  rw [if_neg (by
    rintro ⟨j, e⟩
    have := hx j
    revert e this
    cases v.said j <;> simp), if_neg (by rw [fly]; simp)] at hs
  have := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 hs)
  exact ⟨this.1, this.2.trans (by rw [← hp])⟩
theorem next_views (hf : s.t = t) (j : Party G) : s.stepsAfter (views h) j = (t.plan.party t j).after h.gots := by
  simp only [FaithfulState.stepsAfter, hf, views, RoundLog.gots, List.map_map]
  rfl
theorem says_hand {x : Party G → Response G} (hf : Follows t s₀ h s) (hp : s₀.phase = .early i) (ht : s₀.t = t)
    (fly : ∃ f k, (t.plan.party t i).after h.gots = .send f k) (hx : ∀ j k d, x j ≠ .disclosed k d)
    (hs : Says g D s { h.last with said := x } w s') : (h.rounds ≠ [] → s'.T = s.T) ∧
      s' = { s₀ with T := s'.T, views := some (views h) } ∧ w = fun j => firstMessage (s'.holds (views h) j) (s'.stepsAfter (views h) j) := by
  have ph : s.phase = .early i := by rw [hf.same]; exact hp
  by_cases e : h.rounds = []
  · obtain ⟨T, e1, e2⟩ := says_start ph (by rw [hf.same]; exact if_pos e) hs
    have : views h = [] := by simp [views, e]
    rw [this]
    refine ⟨fun n => absurd e n, ?_, e2⟩
    rw [e1, hf.same]
  obtain ⟨l, y, e'⟩ := (List.eq_nil_or_concat' _).resolve_left e
  have last : h.last = y.2 := (digest_gots (t := t) e').2.2.2
  have bare : ({ ({ h.last with said := x } : View G) with said := fun _ => .quiet } : View G) = y.2 := by
    rw [last, ← (hf.plain y (by simp [e'])).1]
  have hl : (views h).dropLast ++ [y.2] = views h := by simp [views, e']
  obtain ⟨f, k, fly⟩ := fly
  have := says_reply (l := (views h).dropLast) (f := f) (k := k) ph (by rw [hf.same]; exact if_neg e) hx
    (by rw [bare, hl, next_views (hf.task ht), fly]) hs
  dsimp only at this
  rw [bare, hl] at this
  obtain ⟨e1, e2⟩ := this
  subst e2
  refine ⟨fun _ => rfl, ?_, e1⟩
  rw [hf.same]

theorem Opens.cases (hb : Opens t) : (∃ ρ, t = .keygen ρ) ∨ t.Batch := by
  cases t with
  | keygen ρ => exact .inl ⟨ρ, rfl⟩
  | batch S key K => exact .inr ⟨hb.1, S, key, K, rfl⟩
  | reshare S key ρ => exact absurd hb.2 hb.1.2.2.2.2.2.ne_empty
theorem Opens.tries_le (hb : Opens t) : t.attempts ≤ 32 := by
  rcases hb.cases with ⟨ρ, rfl⟩ | ⟨ht, S, key, K, rfl⟩
  · exact Nat.zero_le _
  · exact ht.2.2.2.2.1
theorem fly_all (hG : G.Ok) (hb : Opens t) (fly : ∃ f k, (t.plan.party t i).after h.gots = .send f k) (j : Party G) :
    ∃ f k, (t.plan.party t j).after h.gots = .send f k := by
  obtain ⟨f, k, hs⟩ := fly
  by_cases hk : t.slots = 0
  · obtain ⟨σ, hσ, -⟩ := (member_fly hk).1 ⟨k, hs⟩
    obtain ⟨k', hk'⟩ := (member_fly (i := j) hk).2 ⟨σ, hσ, rfl⟩
    exact ⟨_, k', hk'⟩
  have ok : Ok t := ⟨hG, hb.1, hk⟩
  have hgots : h.gots = heardOf (h.rounds.map (·.2.broadcast)) := by simp [RoundLog.gots, heardOf]
  obtain ⟨lt, go, -⟩ := Call.stage_fly stages ok (hgots ▸ hs)
  rw [hgots]
  rcases Call.stage_cases stages ok t.plan j (h.rounds.map (·.2.broadcast)) with ⟨-, -, k', c'⟩ | ⟨b', -⟩ | ⟨b', -⟩
  · exact ⟨_, k', c'⟩
  · omega
  · exact (b' (by rw [min_eq_left (by omega)]; exact go)).elim

theorem mem_names {due : Response G → Prop} {S j} : j ∈ (sortMessages t w due S).blamed ↔
    j ∈ t.parties ∧ ¬ (due (w j) ∨ w j = .quiet ∨ ∃ i ∈ S.erase j, w j = .complaint i) := by
  simp only [sortMessages, List.mem_filter, mem_list, decide_eq_true_eq]
  refine and_congr_right fun _ => not_congr (or_congr_right (or_congr_left ?_))
  cases w j <;> simp
theorem taken_quiet (hy : (sortMessages t w Sends).Holds t m) (hm : m.missed ⊆ G.corrupt) (sent : ∀ j ∈ t.parties ∩ G.corrupt, ∃ b, w j = .sent b)
    (clear : ∀ j ∈ t.parties \ G.corrupt, ∀ i, w j = .complaint i → i ∉ G.corrupt) : ¬ (sortMessages t w Sends).Nonempty := by
  obtain ⟨h1, h2, ⟨-, h3⟩, -⟩ := hy
  rintro (n | n | n | n)
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ n
    obtain ⟨b, e⟩ := sent j (mem_inter.2 ⟨mem_list.1 (h1 j hj).1, (h1 j hj).2⟩)
    exact (mem_names.1 hj).2 (.inl (by rw [e]))
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ n
    obtain ⟨j, hj, i, -, b, rfl⟩ := mem_pairs.1 he
    have hc : j ∉ G.corrupt := fun hc => by
      obtain ⟨b', e⟩ := sent j (mem_inter.2 ⟨hj, hc⟩)
      cases e.symm.trans b
    exact (h2 _ he).2.2 (by
      rw [disjoint_insert_left, disjoint_singleton_left]
      exact ⟨hc, clear j (mem_sdiff.2 ⟨hj, hc⟩) i b⟩)
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ n
    obtain ⟨b, e⟩ := sent j (mem_inter.2 ⟨mem_list.1 (h3 j hj).1, (mem_union.1 (h3 j hj).2).elim id fun h => hm h⟩)
    have := (List.mem_filter.1 hj).2
    rw [e] at this
    cases this
  · cases n
theorem not_shown (hy : (sortMessages t w Sends).Holds t m) {j} (hj : j ∈ t.parties \ G.corrupt) (k d) : w j ≠ .disclosed k d := fun e =>
  (mem_sdiff.1 hj).2 (hy.1 j (mem_names.2 ⟨(mem_sdiff.1 hj).1, by rw [e]; simp⟩)).2
theorem taken_shown (hs : ∀ j ∈ t.parties, ∃ k d, w j = .disclosed k d) : ¬ (sortMessages t w IsShow).Nonempty := by
  rintro (n | n | n | n)
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ n
    obtain ⟨k, d, e⟩ := hs j (mem_names.1 hj).1
    exact (mem_names.1 hj).2 (.inl (by rw [e]))
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ n
    obtain ⟨j, hj, i, -, b, -⟩ := mem_pairs.1 he
    obtain ⟨k, d, e⟩ := hs j hj
    cases e.symm.trans b
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ n
    obtain ⟨k, d, e⟩ := hs j (mem_list.1 (List.mem_filter.1 hj).1)
    have := (List.mem_filter.1 hj).2
    rw [e] at this
    cases this
  · cases n
theorem clean_congr {x x' : Party G → Response G} (hc : h.Clean t x) (e : ∀ j ∈ t.parties, x' j = x j) : h.Clean t x' := by
  have o (j) (hj : j ∈ t.parties) : h.shownOwn t x' j = h.shownOwn t x j := by simp only [RoundLog.shownOwn, e j hj]
  refine ⟨fun j hj => by rw [e j hj]; exact hc.shown j hj, fun j hj => by rw [o j (mem_inter.1 hj).1]; exact hc.keys j hj,
    fun j hj => by rw [o j (Find.mem_old_of_rounder (mem_inter.1 hj).1)]; exact hc.dith j hj,
    fun j hj j' hs => by rw [o j hj, o j' (mem_of_mem_erase hs.1)]; exact hc.pairs j hj j' hs,
    fun j hj => by rw [o j hj]; exact hc.replay j hj⟩
theorem differs_clean (hc : h.Clean t w) (two : 2 ≤ h.rounds.length) {j} (hj : j ∈ t.parties) :
    h.differs t (h.shown t w) j + 1 = h.rounds.length := by
  obtain ⟨f, hf, -⟩ := hc.replay j hj (h.rounds.length - 1) (by omega) (by omega)
  have len : h.rounds.length - 1 < (replayed (t.plan.party t j) (h.rounds.map (·.2.broadcast))).length := (List.getElem?_eq_some_iff.1 hf).1
  have co (L : List Prop) : (L >>= fun a => pure (decide a) : List Bool) = L.map fun a => decide a := List.flatMap_pure_eq_map ..
  rw [RoundLog.differs]
  erw [co]
  rw [List.findIdx_eq_length.2 fun x hx => ?_]
  · simp only [List.length_tail, List.length_zipWith, List.length_map]
    omega
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hp
    rw [List.getElem?_tail] at hn
    obtain ⟨s, y', h1, h2, rfl⟩ := List.getElem?_zipWith_eq_some.1 hn
    obtain ⟨f', hf', y'', hy, e⟩ := hc.replay j hj (n + 1) (by omega) (List.getElem?_eq_some_iff.1 h2).1
    cases h1.symm.trans hf'
    cases h2.symm.trans hy
    exact @decide_eq_false _ (_) (not_not.2 e)
theorem verdict_clean (hc : h.Clean t w) (two : 2 ≤ h.rounds.length) : h.verdict t (h.shown t w) = {} := by
  have u : h.unbound t (h.shown t w) = [] := List.filter_eq_nil_iff.2 fun j hj e => by
    obtain ⟨hC, ⟨j', hs, n⟩ | ⟨hr, c', hc', n⟩⟩ := of_decide_eq_true e
    · exact n (hc.keys j (mem_inter.2 ⟨mem_list.1 hj, hC⟩) j' hs)
    · exact n (hc.dith j (mem_inter.2 ⟨hr, hC⟩) c' hc')
  have q : unequal t (h.shown t w) = [] := List.filterMap_eq_nil_iff.2 fun ⟨j, j'⟩ hm => if_neg fun e =>
    e.2.2 (hc.pairs j (mem_list.1 (List.pair_mem_product.1 hm).1) j' e.2.1)
  rw [RoundLog.verdict, if_neg (by simp [u, q]), List.filter_eq_nil_iff.2 fun j hj e =>
    (of_decide_eq_true e).1.ne (differs_clean hc two (mem_list.1 hj))]
theorem audit_clean (hG : G.Ok) (hb : t.Batch) {b v'} (hc : (h.push b v').Clean t w) (len : h.rounds.length = 3)
    (aud : h.last.broadcast.audited ⊆ range t.candidates) : (h.audit t h.last.broadcast b).1 = [] := List.filter_eq_nil_iff.2 fun j hj e => by
  obtain ⟨hr, c', hc', n⟩ := of_decide_eq_true e
  obtain ⟨y, hy⟩ : ∃ y, h.rounds[2]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have last : h.last = y.2 := by rw [RoundLog.last, List.getLast?_eq_getElem?, len, hy]; rfl
  have e2 : (h.push b v').rounds[2]? = some y := (List.getElem?_append_left (by omega)).trans hy
  have e3 : (h.push b v').rounds[3]? = some (b, v') := by rw [RoundLog.push, ← len]; exact List.getElem?_concat_length
  have seeds : (b j).seeds = (t.plan.audit t j ((h.push b v').shownOwn t w j) y.2.broadcast).seeds := by
    by_cases hk : t.slots = 0
    · obtain ⟨S, key, K, u, T, rfl⟩ := Find.batch_plain hb hk
      obtain ⟨f, hf, y', hy', e'⟩ := hc.replay j (mem_list.1 hj) 3 (by omega) (by simp [RoundLog.push, len])
      cases e3.symm.trans hy'
      have := (Find.sentOf_three _ S key K u hb.1.2.2.2.1 j (by simp [RoundLog.push, len]) hf
        ((h.push b v').shownOwn (.batch S key ⟨K, 0, u, T⟩) w j)).2
      rw [e2, e'] at this
      exact this
    · have := Find.clean_said ⟨hG, hb.1, hk⟩ hc (by omega) e3 (mem_list.1 hj)
      rw [show b j = _ from this, ← Find.replyAt_eq e2]
      rfl
  rw [last] at hc' aud
  refine n ?_
  rw [seeds]
  exact (if_pos ⟨(mem_inter.1 hr).1, hc'⟩).trans (congrArg some (hc.dith j hr c' (mem_range.1 (aud hc'))))
end MoulinHelped.Live
