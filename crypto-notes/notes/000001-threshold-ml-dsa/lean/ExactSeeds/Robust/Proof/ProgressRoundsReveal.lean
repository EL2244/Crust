import ExactSeeds.Robust.Proof.ProgressRoundsParts
/-! Progress: the round of a reveal, and the rounds before it. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u u' v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins}
  {o o' : Y.G.H → Y.G.Answer Y.ρ} {h h' : Pledge Y} {x : Y.G.Test} {j : Y.G.H}
namespace Round
theorem runs_pos {α : Type} {p : Prop} {i : Decidable p} {a b : Chair Y α} {z} (k : Runs (@ite _ p i a b) w z w') (n : p) : Runs a w z w' := by
  rwa [if_pos n] at k
theorem runs_neg {α : Type} {p : Prop} {i : Decidable p} {a b : Chair Y α} {z} (k : Runs (@ite _ p i a b) w z w') (n : ¬ p) : Runs b w z w' := by
  rwa [if_neg n] at k
/-- If no member is blamed after a list, the list sums to zero. -/
theorem zero_of_true (A : J.At m u o h w) (r : u.Reveals Y.X.t) {E} (op : Opens u o h E) (P : J.Paused (m.note u o) u w')
    (t : ∀ j ∈ u.O, ∀ z ∈ (m.note u o).trail j, ∀ c i, (∃ x ∈ h.1, Under Y.X.pk x (j ∈ J.panel) z.u c i) → TrueAt w' j z c i) :
    Zero u h E := by
  obtain ⟨u', x, c', hop, q, hx, -⟩ := A.back r
  have eO := (A.course.facts A.named).1
  have c'' := c'.mono (keeps_note (u := u) (o := o))
  have eO' := (c''.facts P.named).1
  rintro c ⟨x', hx', uses⟩
  obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
  rw [← sum_zero (w := w') c'' P.named q (fun j hj z hz c e d => t j (eO ▸ hj) z hz c _ ⟨x, hx, d⟩) c, eO', ← eO]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨⟨z, hz, qz⟩, all⟩ := A.entry r hx hj (op j hj).1
  obtain ⟨en, ⟨e₁, y₁, g₁, v₁⟩⟩ := all z hz qz
  obtain ⟨e₂, y₂, g₂, v₂⟩ := hop
  have same : z.u = u' := Leads.parent P.base.tidy (P.noted.views j z hz).1 (c''.leads P.named) (v₁ ▸ g₁.steps) (v₂ ▸ g₂.steps)
  exact same ▸ t j hj z hz c none ⟨x, hx, qz, uses⟩ x qz _ en
theorem reveal_ends {left z} (A : J.At m u o h w) (r : u.Reveals Y.X.t)
    (ih : ∀ {v o' h' w₁}, J.At (m.note u o) v o' h' w₁ → v.au = u.au → v.round = u.round + 1 →
      Runs (rounds Y.H Y.E Y.X.pk J.panel J.r.msg left (m.note u o) v o' h') w₁ z w' → Ends J (m.note u o) u.au w₁ z w')
    (run : Runs (revealing Y.H Y.E Y.X.pk J.panel J.r.msg left (m.note u o) u o h) w z w') : Ends J (m.note u o) u.au w z w' := by
  have P := A.paused
  have eO := (A.course.facts A.named).1
  obtain ⟨leaf, w₁, r₁, r₂⟩ := runs_bind.1 run
  obtain ⟨rfl, lf⟩ := runs_each (fun _ w₁ => w₁ = w)
    (fun j y _ => ∀ z, shown o j = some z → y ≠ none ∧ Y.T (.tally (.commit u.prev j z.1 z.2)) = y) (fun D j w₁ y w₂ _ e k => by
      rcases q : shown o j with _ | z
      · rw [q] at k
        exact ⟨(runs_pure.1 k).2.trans e, nofun, fun _ _ _ => id⟩
      · rw [q] at k
        obtain ⟨d, k', rfl⟩ := runs_map.1 k
        obtain ⟨t, e'⟩ := runs_hashes.1 k'
        exact ⟨e'.trans e, fun _ e => by cases e; exact ⟨nofun, t⟩, fun _ _ _ => id⟩) rfl r₁
  let b : Y.G.Blame := ⟨{j ∈ u.O | shown o j ≠ none ∧ leaf j ≠ h.2 j}, {j ∈ u.O | shown o j = none}⟩
  let E (j : Y.G.H) : Y.G.Shown := (shown o j).getD (0, Classical.arbitrary _)
  have sub : b.named ∪ b.late ⊆ u.O := union_subset (filter_subset _ _) (filter_subset _ _)
  by_cases ne : b.named ∪ b.late ≠ ∅
  · rw [if_pos ne] at r₂
    obtain ⟨rfl, rfl⟩ := runs_pure.1 r₂
    refine ends_some (.refl _ _) P.rest (fun j hj => by_contra fun c => ?_) fun d => ne (disjoint_self.1 (d.mono_right (eO ▸ sub)))
    obtain ⟨z, -, -, e, -, -, -, -, -, -, -, -, -, t⟩ := (A.spoken j (mem_sdiff.2 ⟨eO ▸ sub hj, c⟩)).reveal r
    have q := shown_eq.2 e
    rcases mem_union.1 hj with hj | hj
    · exact (mem_filter.1 hj).2.2 ((lf j z q).2.symm.trans t)
    · cases q.symm.trans (mem_filter.1 hj).2
  rw [if_neg ne] at r₂
  have op : Opens u o h E := fun j hj => by
    have out : j ∉ b.named ∪ b.late := by rw [not_not.1 ne]; exact notMem_empty j
    rcases q : shown o j with _ | z
    · exact (out (mem_union_right _ (mem_filter.2 ⟨hj, q⟩))).elim
    have e : leaf j = h.2 j := by_contra fun n => out (mem_union_left _ (mem_filter.2 ⟨hj, by simp [q], n⟩))
    have eE : E j = z := by simp only [E, q, Option.getD_some]
    rw [eE, ← e]
    exact ⟨shown_eq.1 q, (lf j z q).2, (lf j z q).1⟩
  by_cases zero : Zero u h E
  · refine onward_ends A (fun y t => ⟨⟨⟨A.goes, fun a s => ?_⟩, keep_zero, not_stops t⟩, t, fun n => (n r).elim⟩)
      ⟨fun _ => ⟨E, rfl, op, zero⟩, (reveals_silent r).1.symm, fun n => (n (reveals_silent r).1).elim⟩ ih (runs_pos r₂ zero)
    obtain ⟨_, _, _, q⟩ := r
    cases q.symm.trans s
  obtain ⟨_, w₂, r₃, r₄⟩ := runs_bind.1 (runs_neg r₂ zero)
  obtain ⟨bl, w₃, r₅, r₆⟩ := runs_bind.1 r₄
  obtain ⟨rfl, rfl⟩ := runs_pure.1 r₆
  obtain ⟨P₂, a₂⟩ := list_fails A r op zero r₃
  obtain ⟨u', x, c', -, q, hx, -⟩ := A.back r
  obtain ⟨B, ap, c, tr⟩ := accounts_spec P₂ (fun j v c e => ∃ x ∈ h.1, Under Y.X.pk x (j ∈ J.panel) v c e) (fun j hj => by
    refine ⟨noted_revealed hj (op j hj).1, ?_⟩
    rintro z hz c i ⟨x', hx', d⟩
    obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
    refine ⟨P₂.under (c'.mono keeps_note) q hz d, ?_⟩
    cases i with
    | some e => exact d.1
    | none => exact ⟨by simp [((A.entry r hx hj (op j hj).1).2 z hz d.1).1], x, d.1, d.2⟩) r₅
  refine ends_some (a₂.trans (ap.mono (empty_subset _))) (P₂.apart ap B).rest c fun d => zero ?_
  exact zero_of_true A r op P₂ fun j hj => tr j hj fun k => disjoint_left.1 d k (eO ▸ hj)
theorem send_ends {left z} (A : J.At m u o h w) (r : ¬ u.Reveals Y.X.t) (s : ∀ a, u.step Y.X.t ≠ .release a)
    (ih : ∀ {v o' h' w₁}, J.At (m.note u o) v o' h' w₁ → v.au = u.au → v.round = u.round + 1 →
      Runs (rounds Y.H Y.E Y.X.pk J.panel J.r.msg left (m.note u o) v o' h') w₁ z w' → Ends J (m.note u o) u.au w₁ z w')
    (run : Runs (sending Y.H Y.E Y.X.pk J.panel J.r.msg left (m.note u o) u o (J.needed u)) w z w') : Ends J (m.note u o) u.au w z w' := by
  have eO := (A.course.facts A.named).1
  have sub := needed_sub (J := J) eO
  by_cases late : ∃ j ∈ J.needed u, sent u o j = none
  · obtain ⟨rfl, rfl⟩ := runs_pure.1 (runs_pos run late)
    obtain ⟨j, hj, q⟩ := late
    refine ends_some (.refl _ _) A.paused.rest (fun l hl => by_contra fun c => ?_) fun d =>
      disjoint_left.1 d (mem_union_right _ (mem_filter.2 ⟨hj, q⟩)) (eO ▸ sub hj)
    obtain ⟨hl, q⟩ := mem_filter.1 ((mem_union.1 hl).resolve_left (notMem_empty _))
    obtain ⟨_, _, -, q'⟩ := honest_sent A r (sub hl) c
    cases q.symm.trans q'
  let d (j : Y.G.H) : Option Y.G.Dg := if j ∈ u.O then (sent u o j).bind (·.2) else none
  let k (j : Y.G.H) : Y.G.Packet := ((sent u o j).map (·.1)).getD 0
  have r₀ := runs_neg run late
  obtain ⟨root, rt, r₀⟩ : ∃ root, (u.check Y.X.t ≠ none → ∃ ρ, root = some ρ ∧ Y.T (.tally (.root u.g d)) = some ρ) ∧
      Runs (onward J left (m.note u o) u (gather Y.X.pk J.panel u k) root none (u.check Y.X.t, d)) w z w' := by
    by_cases q : u.check Y.X.t = none
    · exact ⟨none, fun n => (n q).elim, runs_pos r₀ q⟩
    · obtain ⟨root, w₁, r₁, r₂⟩ := runs_bind.1 (runs_neg r₀ q)
      obtain ⟨ρ, r₃, rfl⟩ := runs_map.1 r₁
      obtain ⟨t, rfl⟩ := runs_hashes.1 r₃
      exact ⟨_, fun _ => ⟨ρ, rfl, t⟩, r₂⟩
  refine onward_ends A (fun y t => ⟨⟨⟨A.goes, s⟩, keep_keep, not_stops t⟩, t, fun _ => ⟨k, rfl, fun j hj => ?_⟩⟩)
    ⟨fun n => (r n).elim, rfl, fun n => ⟨fun j hj => if_neg hj, fun j hj k' d' e => ?_, rt n⟩⟩ ih r₀
  · rcases q : sent u o j with _ | ⟨k', d'⟩
    · exact (late ⟨j, hj, q⟩).elim
    · simpa only [k, q, Option.map_some, Option.getD_some] using noted_sent (m := m) (sub hj) (sent_some q)
  · obtain ⟨_, _, e', q⟩ := honest_sent A r (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2
    cases e.symm.trans e'
    simp only [d, q, if_pos (mem_sdiff.1 hj).1, Option.bind_some]
end Round
end ExactSeeds.Robust.Proof.Progress
