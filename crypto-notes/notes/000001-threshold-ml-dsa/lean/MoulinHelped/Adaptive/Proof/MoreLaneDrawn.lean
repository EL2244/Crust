import MoulinHelped.Adaptive.Proof.MoreLaneDraw
/-! # A round keeps the account of the draws -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}

theorem who_none (h : Lane g Sx Sp ω D z n who l) (out : d ∉ z.links.map (·.1)) : who d = none := by
  rcases e : who d with _ | i
  · rfl
  · obtain ⟨C, hC, st⟩ := h.drawn.first d i e
    exact absurd (st.round h.neat hC).2.2.1 out
theorem who_same (h : Lane g Sx Sp ω D z n who l) {x : Act G} (e : z₁.links = z.links) : who.next z x z₁ = who := by
  funext d
  unfold Who.next
  rw [e]
  split_ifs with m
  exacts [rfl, (who_none h m).symm]
theorem who_new (h : Lane g Sx Sp ω D z n who l) {x : Act G} {π} (e : z₁.links = z.links ++ [(d, π)]) (out : d ∉ z.links.map (·.1)) (mv : mover z x = some i) :
    who.next z x z₁ = update who d (some i) := by
  funext d'
  unfold Who.next
  by_cases q : d' = d
  · subst q; rw [if_neg out, if_pos (by simp [e]), update_self, mv]
  · rw [update_of_ne q]
    split_ifs with m m'
    · rfl
    · simp only [e, List.map_append, List.mem_append, m, false_or, List.map_cons, List.map_nil, List.mem_singleton, q] at m'
    · exact (who_none h m).symm
theorem marked_cons {v : Vals} (e : s₁.fast.marks = ((i, d), v) :: s.fast.marks) : s₁.Marked j d' ↔ s.Marked j d' ∨ j = i ∧ d' = d := by
  simp only [State.Marked, e, List.map_cons, List.mem_cons, Prod.mk.injEq, or_comm]
theorem at_congr (hw : z₁.w = z.w) (hm : n₁.moved = n.moved) : At z₁ n₁ = At z n := by
  funext k p d; simp only [At, hw, hm]
theorem Drawn.same (h : Drawn ω D z n who) (hw : z₁.w = z.w) (up : Onward z z₁) (marks : z₁.s.fast.marks = z.s.fast.marks) (links : z₁.links = z.links) :
    Drawn ω D z₁ n who := by
  have m : z₁.s.Marked = z.s.Marked := by funext i d; simp only [State.Marked, marks]
  have c : Closer D z₁.s = Closer D z.s := by funext i d; simp only [Closer, m, marks]
  exact ⟨hw ▸ h.length, h.shorn, by rw [at_congr hw rfl, m]; exact h.round, fun d i e => let ⟨C, hC, st⟩ := h.first d i e; ⟨C, hw ▸ hC, st.on up⟩,
    by rw [at_congr hw rfl, links]; exact h.links, by rw [at_congr hw rfl, m, c]; exact h.sent⟩
theorem drawn_send (st : Starts g z t u C) (h : Lane g Sx Sp ω D z n who l) (most : C.at u.a.transcript ≤ 6) (neat₁ : Neat g z₁) (up : Onward z z₁)
    (hw : z₁.w = z.w) (hm : n₁.moved = n.moved) (links : z₁.links = (linked u.a z.links n).2.1) (step : Stepped z₁.s C u.a.party u.a.transcript)
    (form : z₁.s.fast.marks = z.s.fast.marks ∧ n₁.coins = (linked u.a z.links n).2.2.coins ∧ n₁.sent = n.sent ∨
      ∃ v, z₁.s.fast.marks = ((u.a.party, u.a.transcript), v) :: z.s.fast.marks ∧ n₁.coins = (drew u.a z.links n).2.coins ∧
        (∀ d i, ¬ (i = u.a.party ∧ d = u.a.transcript) → n₁.sent d i = n.sent d i) ∧
        (u.a.party ∉ D → ¬ Lastly D z.s u.a → n₁.sent u.a.transcript u.a.party = nth (drew u.a z.links n).1.2.1)) :
    Drawn ω D z₁ n₁ (who.next z (.move t.move) z₁) ∧ ∀ d i, who d = some i → who.next z (.move t.move) z₁ d = some i := by
  have hC := crowd_mem st.crowd
  obtain ⟨y, hy'⟩ := h.record hC
  have hy : n.moved[u.a.own.1]? = some y := st.no h.neat ▸ hy'
  have lt := (h.recs.2 _ y hy).1
  have here : At z n y.k u.a.place u.a.transcript := ⟨C, hC, ⟨st.under.1, st.under.2, most, st.tries⟩, st.log.2.symm, y, hy', rfl⟩
  have only {k p} (a : At z n k p u.a.transcript) : k = y.k ∧ p = u.a.place := st.log.2 ▸ a.eq h.neat hC st.under.1 hy'
  have fresh := st.lot h most hy
  have unused := fun d => st.unused (d := d) h most hy
  obtain ⟨l1, l2, l3⟩ := linked_at (ω := ω) (L := z.links) hy lt
  obtain ⟨d1, d2, d3⟩ := drew_at (ω := ω) (L := z.links) hy lt
  rw [fresh] at l2 l3 d1 d3
  set a := u.a
  set v := lot ω y.k a.party a.place
  obtain ⟨fr, hfr⟩ : ∃ fr : Prop, fr ↔ a.transcript ∉ z.links.map (·.1) := ⟨_, .rfl⟩
  have wh : ∀ d, who.next z (.move t.move) z₁ d = if fr ∧ d = a.transcript then some a.party else who d := fun d => by
    by_cases m : a.transcript ∈ z.links.map (·.1)
    · rw [who_same h (links.trans (l3.trans (if_pos m))), if_neg fun q => hfr.1 q.1 m]
    · rw [who_new h (links.trans (l3.trans (if_neg m))) m st.mover, update_apply]
      exact if_congr (by simp only [hfr.2 m, true_and]) rfl rfl
  have keep (d i) (e : who d = some i) : who.next z (.move t.move) z₁ d = some i := by
    rw [wh, if_neg, e]
    rintro ⟨q, rfl⟩
    rw [who_none h (hfr.1 q)] at e; cases e
  have began (k i p) : (∃ d, At z n k p d ∧ who.next z (.move t.move) z₁ d = some i) ↔
      (∃ d, At z n k p d ∧ who d = some i) ∨ fr ∧ k = y.k ∧ i = a.party ∧ p = a.place := by
    refine ⟨fun ⟨d, a', e⟩ => ?_, ?_⟩
    · rw [wh] at e
      split_ifs at e with q
      · obtain ⟨q, rfl⟩ := q
        cases e; exact .inr ⟨q, (only a').1, rfl, (only a').2⟩
      · exact .inl ⟨d, a', e⟩
    · rintro (⟨d, a', e⟩ | ⟨q, rfl, rfl, rfl⟩)
      exacts [⟨d, a', keep d i e⟩, ⟨_, here, by rw [wh, if_pos ⟨q, rfl⟩]⟩]
  have first (d i) (e : who.next z (.move t.move) z₁ d = some i) : ∃ C ∈ crowds z₁.w, Stepped z₁.s C i d := by
    rw [wh] at e
    split_ifs at e with q
    · obtain ⟨-, rfl⟩ := q
      cases e; exact ⟨C, hw ▸ hC, step⟩
    · obtain ⟨C', hC', s⟩ := h.drawn.first d i e
      exact ⟨C', hw ▸ hC', s.on up⟩
  have lk : ∀ x ∈ z₁.links, ∃ i, who.next z (.move t.move) z₁ x.1 = some i ∧ ∀ k p, At z n k p x.1 → x.2 = (lot ω k i p).1 := fun x hx => by
    have old (m : x ∈ z.links) : ∃ i, who.next z (.move t.move) z₁ x.1 = some i ∧ ∀ k p, At z n k p x.1 → x.2 = (lot ω k i p).1 :=
      let ⟨i, e, r⟩ := h.drawn.links x m; ⟨i, keep _ _ e, r⟩
    rw [links, l3] at hx
    split_ifs at hx with m
    · exact old hx
    refine (List.mem_append.1 hx).elim old fun e => ?_
    obtain rfl := List.mem_singleton.1 e
    exact ⟨a.party, by rw [wh, if_pos ⟨hfr.2 m, rfl⟩], fun k p a' => by rw [(only a').1, (only a').2]⟩
  have no1 : ¬ ∃ d, At z n y.k a.place d ∧ who d = some a.party := fun ⟨d, a', e⟩ => (unused d a').1 e
  have no2 : ¬ ∃ d, At z n y.k a.place d ∧ z.s.Marked a.party d := fun ⟨d, a', e⟩ => (unused d a').2 e
  refine ⟨?_, keep⟩
  rcases form with ⟨marks, coins, sent⟩ | ⟨v', marks, coins, sent, mine⟩
  · have m : z₁.s.Marked = z.s.Marked := by funext i d; simp only [State.Marked, marks]
    have c : Closer D z₁.s = Closer D z.s := by funext i d; simp only [Closer, m, marks]
    refine ⟨by rw [coins, (linked_same ..).2.2.2.2.1, hw, h.drawn.length], fun k => by rw [now_congr coins, l1, h.drawn.shorn], fun k i p => ?_, first,
      by rw [at_congr hw hm]; exact lk, by rw [at_congr hw hm, m, c, sent]; exact h.drawn.sent⟩
    simp only [at_congr hw hm, m, now_congr coins, l2, began, ← hfr]
    by_cases q : k = y.k ∧ i = a.party ∧ p = a.place ∧ fr
    · obtain ⟨rfl, rfl, rfl, q⟩ := q
      simp only [q, and_self, or_true, if_true, no2, if_false]; rfl
    · have q' : ¬ (fr ∧ k = y.k ∧ i = a.party ∧ p = a.place) := fun r => q ⟨r.2.1, r.2.2.1, r.2.2.2, r.1⟩
      simp only [q, q', or_false, if_false]
      exact h.drawn.round k i p
  · have wrote (k i p) : (∃ d, At z n k p d ∧ z₁.s.Marked i d) ↔ (∃ d, At z n k p d ∧ z.s.Marked i d) ∨ k = y.k ∧ i = a.party ∧ p = a.place := by
      simp only [marked_cons marks]
      refine ⟨fun ⟨d, a', e⟩ => e.elim (fun e => .inl ⟨d, a', e⟩) ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩; exact .inr ⟨(only a').1, rfl, (only a').2⟩
      · rintro (⟨d, a', e⟩ | ⟨rfl, rfl, rfl⟩)
        exacts [⟨d, a', .inl e⟩, ⟨_, here, .inr ⟨rfl, rfl⟩⟩]
    refine ⟨by rw [coins, (drew_same ..).2.2.2.2.1, hw, h.drawn.length], fun k => by rw [now_congr coins, d2, h.drawn.shorn], fun k i p => ?_, first,
      by rw [at_congr hw hm]; exact lk, fun d k p a' i hi mk open' => ?_⟩
    · simp only [at_congr hw hm, now_congr coins, d3, began, wrote]
      by_cases q : k = y.k ∧ i = a.party ∧ p = a.place
      · obtain ⟨rfl, rfl, rfl⟩ := q
        by_cases m : a.transcript ∈ z.links.map (·.1) <;> simp only [hfr, m, no1, and_self, or_true, if_true, false_or, not_true, not_false_eq_true,
          false_and, if_false]
        rfl
      · simp only [q, and_false, or_false, if_false]
        exact h.drawn.round k i p
    · rw [at_congr hw hm] at a'
      rcases (marked_cons marks).1 mk with mk | ⟨rfl, rfl⟩
      · rw [sent d i fun q => st.unmarked h.neat (q.1 ▸ q.2 ▸ mk)]
        exact h.drawn.sent d k p a' i hi mk (mt (closer_on neat₁.once (by rw [marks]; exact List.suffix_cons _ _) mk).2 open')
      · rw [mine (mem_sdiff.1 hi).2 (mt (closer_new marks hi).2 open'), d1, (only a').1, (only a').2]
end MoulinHelped.Adaptive.More
