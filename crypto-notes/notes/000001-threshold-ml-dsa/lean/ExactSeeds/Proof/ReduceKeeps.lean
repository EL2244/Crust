import ExactSeeds.Proof.ReducePlan
import ExactSeeds.Proof.ReduceRecord
/-! # Admitted calls keep the ledger well formed -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
variable {X : Ctx}

namespace Ledger
variable {L : Ledger X}
theorem wf_empty (X : Ctx) : (empty X).Wf := by
  constructor <;> simp [empty, Att, req]

theorem wf_go {b r z n y} (w : L.Wf) (h : L.Allowed (.go b r z n)) : (L.record (.go b r z n) y).Wf := by
  have le := h.le y
  obtain ⟨h0, hr, hn, hp, hk, hf⟩ := h
  have new (k : Item) (x : Name) (hx : x ∈ partsOf r k) :
      (L.record (.go b r z n) y).Made k x ∧ (x.1 = b ∨ (L.record (.go b r z n) y).used x.1) := by
    have := hp k x hx
    split_ifs at this with q
    · exact ⟨(go_made L).2 (.inl ⟨q, this⟩), .inl q⟩
    · exact ⟨le.made this.1, .inr (.inr (.inl ⟨k, x, hx, q, rfl⟩))⟩
  refine ⟨fun b' r' z' n' e => ?_, fun a t => ?_, fun a t => ?_, fun x a e => ?_, fun a t => ?_, fun a a' t t' e => ?_,
    fun b' u => ?_, fun b' s => ne_none_of le.batch (w.spoils b' s),
    fun a s => ⟨le.att (w.settled a s).1, le.used (w.settled a s).2⟩, w.shift, w.mark,
    fun a g e => ⟨(w.low a g e).1, (w.low a g e).2.1, le.made (w.low a g e).2.2.1, le.used (w.low a g e).2.2.2⟩,
    w.shown, w.apart, w.whole, w.response⟩
  · by_cases q : b' = b
    · subst q; rw [go_batch_self] at e; cases e; exact ⟨hr, hn⟩
    · rw [go_batch_ne L q] at e; exact w.range _ _ _ _ e
  · rcases (go_att L).1 t with ⟨q, l⟩ | ⟨q, t⟩
    · obtain ⟨b', i⟩ := a; subst q; rw [go_parts_self L l]; exact new .kept _ (kept_mem l)
    · rw [go_parts_ne L q]; exact ⟨le.made (w.kept a t).1, (w.kept a t).2.imp id le.used⟩
  · rcases (go_att L).1 t with ⟨q, l⟩ | ⟨q, t⟩
    · obtain ⟨b', i⟩ := a; subst q; rw [go_parts_self L l]; exact new .fresh _ (fresh_mem l)
    · rw [go_parts_ne L q]; exact ⟨le.made (w.fresh a t).1, (w.fresh a t).2.imp id le.used⟩
  · rw [go_owner] at e
    split_ifs at e with q
    · cases e
      obtain ⟨l, e⟩ := of_mem_kept q
      exact ⟨(go_att L).2 (.inl ⟨rfl, l⟩), by rw [go_parts_self L l, e]⟩
    · obtain ⟨t, e⟩ := w.owner x a e
      exact ⟨le.att t, by rw [go_parts_ne L (t.ne h0), e]⟩
  · rcases (go_att L).1 t with ⟨q, l⟩ | ⟨q, t⟩
    · obtain ⟨b', i⟩ := a; subst q
      exact ⟨_, by rw [go_parts_self L l, go_owner_new L (hn .kept) l], .inl rfl⟩
    · obtain ⟨a', e, o⟩ := w.owned a t
      rw [go_parts_ne L q, go_owner]
      split_ifs with p
      · refine ⟨_, rfl, .inr ?_⟩
        rcases o with rfl | o
        · exact ⟨.inr (.inr ⟨_, p, a', e, rfl⟩), (hk _ p a' e).2.2⟩
        · exact ⟨le.used o.1, o.2⟩
      · exact ⟨a', e, o.imp id fun o => ⟨le.used o.1, o.2⟩⟩
  · rcases (go_att L).1 t with ⟨q, l⟩ | ⟨q, u⟩ <;> rcases (go_att L).1 t' with ⟨q', l'⟩ | ⟨q', u'⟩
    · obtain ⟨b₁, i⟩ := a; obtain ⟨b₂, j⟩ := a'; cases q; cases q'
      rw [go_parts_self L l, go_parts_self L l'] at e
      have := idxOf_fresh (hn .fresh) l
      rw [e, idxOf_fresh (hn .fresh) l'] at this
      exact congrArg _ this.symm
    · obtain ⟨b₁, i⟩ := a; subst q
      rw [go_parts_self L l, go_parts_ne L q'] at e
      exact absurd e.symm (hf _ (fresh_mem l) a' u')
    · obtain ⟨b₁, i⟩ := a'; subst q'
      rw [go_parts_self L l', go_parts_ne L q] at e
      exact absurd e (hf _ (fresh_mem l') a u)
    · rw [go_parts_ne L q, go_parts_ne L q'] at e; exact w.once a a' u u' e
  · rcases u with u | ⟨k, x, hx, q, rfl⟩ | ⟨x, hx, a, e, rfl⟩
    · exact ⟨ne_none_of le.batch (w.used b' u).1, (w.used b' u).2⟩
    · have := hp k x hx
      rw [if_neg q] at this
      exact ⟨ne_none_of le.batch this.1.batch, this.2⟩
    · exact ⟨ne_none_of le.batch (w.owner x a e).1.batch, (hk x hx a e).2.1⟩

theorem wf_spoil {b r y} (w : L.Wf) (h : L.Allowed (.spoil b r)) : (L.record (.spoil b r) y).Wf := by
  refine ⟨w.range, w.kept, w.fresh, w.owner, w.owned, w.once, fun b' u => ⟨(w.used b' u).1, ?_⟩, fun b' s => ?_, w.settled,
    w.shift, w.mark, w.low, w.shown, w.apart, w.whole, w.response⟩
  · exact (update_of_ne (fun q : b' = b => h.2.2 (q ▸ u)) ..).trans (w.used b' u).2
  · by_cases q : b' = b
    · obtain ⟨z, n, e⟩ := req_eq_some.1 h.1
      exact fun p => by rw [q] at p; exact Option.some_ne_none _ (e.symm.trans p)
    · exact w.spoils b' fun p => s ((update_of_ne q ..).trans p)

theorem wf_settle {a m y} (w : L.Wf) (h : L.Allowed (.settle a m)) : (L.record (.settle a m) y).Wf := by
  have le := h.le y
  refine ⟨w.range, fun a' t => ⟨(w.kept a' t).1, (w.kept a' t).2.imp id .inl⟩,
    fun a' t => ⟨(w.fresh a' t).1, (w.fresh a' t).2.imp id .inl⟩, w.owner, fun a' t => ?_, w.once, fun b u => ?_, w.spoils,
    fun a' s => ?_, fun a' side s => ⟨ne_none_of le.settled (w.shift a' side s).1, (w.shift a' side s).2⟩,
    fun a' side w' c v φ e => ?_,
    fun a' g e => ⟨le.clean (w.low a' g e).1, (w.low a' g e).2.1, (w.low a' g e).2.2.1, .inl (w.low a' g e).2.2.2⟩,
    w.shown, w.apart, w.whole, fun a' s => ⟨le.clean (w.response a' s).1, (w.response a' s).2⟩⟩
  · obtain ⟨a'', e, o⟩ := w.owned a' t
    exact ⟨a'', e, o.imp id fun o => ⟨.inl o.1, o.2⟩⟩
  · rcases u with u | rfl
    · exact w.used b u
    · exact ⟨h.1.batch, h.2.1⟩
  · by_cases q : a' = a
    · subst q; exact ⟨h.1, .inr rfl⟩
    · have := w.settled a' fun p => s ((update_of_ne q ..).trans p)
      exact ⟨this.1, .inl this.2⟩
  · obtain ⟨m', w1, δ, v₀, e1, e2, e3⟩ := w.mark a' side w' c v φ e
    exact ⟨m', w1, δ, v₀, le.settled e1, e2, e3⟩

theorem wf_shift {a side c δ y} (w : L.Wf) (h : L.Allowed (.shift a side c δ)) : (L.record (.shift a side c δ) y).Wf := by
  have le := h.le y
  have sh (a' side') : (L.record (.shift a side c δ) y).shift a' side' =
      if a' = a ∧ side' = side then some (c, δ, y) else L.shift a' side' := update₂_apply ..
  refine ⟨w.range, w.kept, w.fresh, w.owner, fun a' t => ?_, w.once, w.used, w.spoils, w.settled, fun a' side' s => ?_,
    fun a' side w' c v φ e => ?_, fun a' g e => ⟨le.clean (w.low a' g e).1, (w.low a' g e).2⟩,
    w.shown, w.apart, w.whole, fun a' s => ⟨le.clean (w.response a' s).1, (w.response a' s).2⟩⟩
  · by_cases q : a' = a
    · subst q; exact ⟨a', w.owns_iff.1 h.2.1, .inl rfl⟩
    · obtain ⟨a'', e, o⟩ := w.owned a' t
      exact ⟨a'', e, o.imp id fun o => ⟨o.1, by rw [sh, if_neg fun p => q p.1]; exact o.2⟩⟩
  · rw [sh] at s
    split_ifs at s with q
    · obtain ⟨rfl, rfl⟩ := q; exact ⟨h.1, h.2.2.1⟩
    · exact w.shift a' side' s
  · obtain ⟨m', w1, δ, v₀, e1, e2, e3⟩ := w.mark a' side w' c v φ e
    exact ⟨m', w1, δ, v₀, e1, e2, le.shift e3⟩

theorem wf_mark {a side w₀ c v y} (w : L.Wf) (h : L.Allowed (.mark a side w₀ c v)) :
    (L.record (.mark a side w₀ c v) y).Wf := by
  have le := h.le y
  have mk (a' side') : (L.record (.mark a side w₀ c v) y).mark a' side' =
      if a' = a ∧ side' = side then some (w₀, c, v, y) else L.mark a' side' := update₂_apply ..
  refine ⟨w.range, w.kept, w.fresh, w.owner, w.owned, w.once, w.used, w.spoils, w.settled,
    fun a' side' s => ⟨(w.shift a' side' s).1, fun q => ne_none_of le.mark ((w.shift a' side' s).2 q)⟩,
    fun a' side' w' c' v' φ e => ?_,
    fun a' g e => ⟨le.clean (w.low a' g e).1, ne_none_of le.mark (w.low a' g e).2.1, (w.low a' g e).2.2⟩,
    w.shown, w.apart, w.whole, fun a' s => ⟨le.clean (w.response a' s).1, (w.response a' s).2⟩⟩
  rw [mk] at e
  split_ifs at e with q
  · obtain ⟨rfl, rfl⟩ := q
    cases e
    obtain ⟨⟨m, w1, e1, e2⟩, -, ⟨δ, v₀, e3⟩, -⟩ := h
    exact ⟨m, w1, δ, v₀, e1, e2, e3⟩
  · exact w.mark a' side' w' c' v' φ e

theorem wf_release {a c y} (w : L.Wf) (h : L.Allowed (.release a c)) : (L.record (.release a c) y).Wf := by
  refine ⟨w.range, w.kept, w.fresh, w.owner, w.owned, w.once, w.used, w.spoils, w.settled, w.shift, w.mark, w.low, w.shown,
    w.apart, w.whole, fun a' s => ?_⟩
  by_cases q : a' = a
  · subst q
    obtain ⟨-, c1, -, m, w', V, mm, -, -, e, -⟩ := h
    exact ⟨c1, fun p => Option.some_ne_none _ (e.symm.trans p)⟩
  · exact w.response a' fun p => s ((update_of_ne q ..).trans p)

theorem wf_low {a g w₀ c P y} (w : L.Wf) (h : L.Allowed (.low a g w₀ c P)) : (L.record (.low a g w₀ c P) y).Wf := by
  have le := h.le y
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := h
  have lo (a') : (L.record (.low a g w₀ c P) y).low a' = if a' = a then some g else L.low a' := update_apply ..
  have sh (a') : (L.record (.low a g w₀ c P) y).shown a' = if a' = a then L.merge a P y.1 else L.shown a' := update_apply ..
  have wh (a') : (L.record (.low a g w₀ c P) y).whole a' = if a' = a then
      (L.whole a).or (if P = univ then some (L.merged a P y.1, y.2) else none) else L.whole a' := update_apply ..
  have side (a' k) (q : a' ≠ a) (e : L.low a' = some g) : L.merge a P y.1 k = none ∨ L.shown a' k = none := by
    by_cases p : k ∈ P
    · exact .inr (h6 k p a' q e)
    · by_cases s : L.shown a k = none
      · exact .inl (by simp [merge, s, p])
      · obtain ⟨g', e'⟩ := Option.ne_none_iff_exists'.1 (w.shown a k s)
        exact .inr ((w.apart a a' g k (h5 g' e' ▸ e') e q.symm).resolve_left s)
  refine ⟨w.range, fun a' t => ⟨(w.kept a' t).1, (w.kept a' t).2.imp id .inl⟩,
    fun a' t => ⟨(w.fresh a' t).1, (w.fresh a' t).2.imp id .inl⟩, w.owner, fun a' t => ?_, w.once, fun b u => ?_, w.spoils,
    fun a' s => ⟨(w.settled a' s).1, .inl (w.settled a' s).2⟩, w.shift, w.mark, fun a' g' e => ?_, fun a' k s => ?_,
    fun a₁ a₂ g' k e₁ e₂ q => ?_, fun a' V m e k => ?_,
    fun a' s => ⟨(w.response a' s).1, ne_none_of le.whole (w.response a' s).2⟩⟩
  · obtain ⟨a'', e, o⟩ := w.owned a' t
    exact ⟨a'', e, o.imp id fun o => ⟨.inl o.1, o.2⟩⟩
  · rcases u with u | rfl
    · exact w.used b u
    · exact ⟨h3.batch, h4⟩
  · rw [lo] at e
    split_ifs at e with q
    · cases e; subst q; exact ⟨h1, h2, h3, .inr rfl⟩
    · exact ⟨(w.low a' g' e).1, (w.low a' g' e).2.1, (w.low a' g' e).2.2.1, .inl (w.low a' g' e).2.2.2⟩
  · rw [lo]; rw [sh] at s
    split_ifs at s ⊢ with q
    · exact Option.some_ne_none _
    · exact w.shown a' k s
  · rw [lo] at e₁ e₂; rw [sh, sh]
    split_ifs at e₁ e₂ ⊢ with q₁ q₂ q₂
    · exact absurd (q₁.trans q₂.symm) q
    · cases e₁; exact side a₂ k q₂ e₂
    · cases e₂; exact (side a₁ k q₁ e₁).symm
    · exact w.apart a₁ a₂ g' k e₁ e₂ q
  · rw [wh] at e
    by_cases q : a' = a
    · subst q
      rw [if_pos rfl] at e
      rcases o : L.whole a' with _ | ⟨V', m'⟩
      · rw [o, Option.none_or] at e
        split_ifs at e with p
        cases e
        rw [sh, if_pos rfl, merged]
        rcases s : L.shown a' k with _ | v <;> simp [merge, s, p]
      · rw [o, Option.some_or] at e
        cases e
        exact le.shown (w.whole a' V m o k)
    · rw [if_neg q] at e; exact le.shown (w.whole a' V m e k)
end Ledger

theorem orderly : Orderly := fun X => ⟨Ledger.wf_empty X, fun _ x _ w h => by
  cases x with
  | go => exact Ledger.wf_go w h
  | spoil => exact Ledger.wf_spoil w h
  | settle => exact Ledger.wf_settle w h
  | shift => exact Ledger.wf_shift w h
  | mark => exact Ledger.wf_mark w h
  | low => exact Ledger.wf_low w h
  | release => exact Ledger.wf_release w h⟩
end ExactSeeds.Proof.Reduce
