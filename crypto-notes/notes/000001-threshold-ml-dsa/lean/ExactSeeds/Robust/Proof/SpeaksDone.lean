import ExactSeeds.Robust.Proof.SpeaksDefs
/-! The places that a message completes. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {μ : X.G.Streams} {p : X.Pub} {pend : X.Pend} {st : X.St} {y : X.Party} {L : X.BoxLog} {x : X.G.Log} {W : VaultLog X.G}
  {i j : X.G.H} {n a a' : ℕ} {u u' u₀ v : X.G.Sight} {z : X.G.Spot} {k : Check} {c : Rg} {q : X.G.Test} {r : Request X.Γ}
  {tr : X.G.H → List X.G.Said} {s : X.G.tallies.State} {τ : X.G.Msg} {d : X.G.Packet}

theorem act_not_packs {w : Place X.Γ.σ c} (h : Sums c w) : ¬ Packs c w ∧ c ≠ .long := by
  rcases c with _ | _ | _ <;> cases w <;> first | exact h.elim | exact ⟨id, nofun⟩
theorem act_long_packs {w : Place X.Γ.σ .long} : ¬ Packs .long w := by cases w <;> exact id
theorem act_need_packed {a : Fin X.G.most} {w : Place X.Γ.σ c} (h : Packs c w) : need u a (.plain c w) =
    RobustTools.room u.O (u.zone X.t (.packed (u.pos X.t c (a, w)).1 : X.G.Elem c)) X.C + 1 := dif_pos ⟨h, a.2⟩
theorem act_need_long {w : Place X.Γ.σ .long} : need u a (.plain .long w) = 1 :=
  (dif_neg fun k => act_long_packs k.1).trans (if_pos rfl)
theorem act_mem_packed {b : Fin X.G.room} {w} : w ∈ v.places X.t (.packed b : X.G.Elem c) ↔
    v.Holds X.t w.1 (.plain c w.2) ∧ Packs c w.2 ∧ (v.pos X.t c w).1 = b := by
  simp only [Sight.places, Sight.among, mem_filter, mem_univ, true_and, and_assoc]
theorem act_mem_summed {b : Fin X.G.room} {w} : w ∈ v.places X.t (.summed b : X.G.Elem c) ↔
    v.Holds X.t w.1 (.plain c w.2) ∧ Sums c w.2 ∧ (v.line X.t c w).1 = b := by
  simp only [Sight.places, Sight.among, mem_filter, mem_univ, true_and, and_assoc]
theorem act_mem_bare {b} {w} : w ∈ v.places X.t (.bare b : X.G.Elem c) ↔ c = .long ∧ v.Holds X.t w.1 (.plain c w.2) ∧ w.2 = b := by
  simp only [Sight.places]
  split_ifs with k
  · simp only [Sight.among, mem_filter, mem_univ, true_and, k]
  · simp only [notMem_empty, k, false_and]
/-- When a message completes a place of Table 2. -/
theorem act_ends_plain {a : Fin X.G.most} {w : Place X.Γ.σ c} : x.Ends X.t v i a (.plain c w) ↔ v.Holds X.t a (.plain c w) ∧
    ((Packs c w ∧ #(x.earlier v) + 1 = need v a (.plain c w)) ∨ (Sums c w ∧ x.Last v i) ∨ c = .long) := by
  refine ⟨fun ⟨e, m, k⟩ => ?_, fun ⟨h, k⟩ => ?_⟩
  · cases e with
    | packed b =>
      obtain ⟨h, pk, rfl⟩ := act_mem_packed.1 m
      exact ⟨h, .inl ⟨pk, by rw [act_need_packed pk]; exact congrArg (· + 1) k⟩⟩
    | summed b => exact ⟨(act_mem_summed.1 m).1, .inr (.inl ⟨(act_mem_summed.1 m).2.1, k⟩)⟩
    | bare b => exact ⟨(act_mem_bare.1 m).2.1, .inr (.inr (act_mem_bare.1 m).1)⟩
    | level => exact (notMem_empty _ m).elim
    | opened => exact (notMem_empty _ m).elim
  · rcases k with ⟨pk, k⟩ | ⟨sm, k⟩ | k
    · rw [act_need_packed pk] at k
      exact ⟨.packed _, act_mem_packed.2 ⟨h, pk, rfl⟩, Nat.add_right_cancel k⟩
    · exact ⟨.summed _, act_mem_summed.2 ⟨h, sm, rfl⟩, k⟩
    · exact ⟨.bare w, act_mem_bare.2 ⟨k, h, rfl⟩, trivial⟩
theorem act_kinds (w : Place X.Γ.σ c) : Packs c w ∨ Sums c w ∨ c = .long := by
  rcases c with _ | _ | _
  · cases w; exacts [.inl trivial, .inr (.inl trivial)]
  · cases w; exacts [.inl trivial, .inr (.inl trivial)]
  · exact .inr (.inr rfl)
theorem holds_of_ends {a : Fin X.G.most} (h : x.Ends X.t v i a z) : v.Holds X.t a z := by
  cases z with
  | plain c w => exact (act_ends_plain.1 h).1
  | level => exact h.1
  | opened => exact h.1
/-- A place that is neither packed nor bare needs all honest messages. -/
theorem need_all (h : ∀ c w, z = .plain c w → Sums c w) : need u a z = #(u.O \ X.C) := by
  cases z with
  | plain c w =>
    have k := act_not_packs (h c w rfl)
    exact (dif_neg fun m => k.1 m.1).trans (if_neg k.2)
  | level => rfl
  | opened => rfl
section Ready
variable (R : Ready μ p y L x W i n v)
include R
omit R in
theorem act_ends_last {a : Fin X.G.most} (h : x.Ends X.t v i a z) (w : ∀ c w, z = .plain c w → Sums c w) : x.Last v i := by
  cases z with
  | plain c b =>
    have k := act_not_packs (w c b rfl)
    rcases (act_ends_plain.1 h).2 with m | m | m
    exacts [(k.1 m.1).elim, m.2, (k.2 m).elim]
  | level => exact h.2
  | opened => exact h.2
/-- Such a place completes with the last honest message. -/
theorem Ready.ends_last {a : Fin X.G.most} (h : x.Ends X.t v i a z) (w : ∀ c w, z = .plain c w → Sums c w) : x.Last v i :=
  let _ := R; act_ends_last h w
theorem Ready.heard : #((p.sent i n v).heard v) = #(x.earlier v) + 1 := by rw [R.order.heard, R.earlier]
/-- A place that the round holds is complete after the message if enough honest parties have sent. -/
theorem Ready.done_of (h : v.Holds X.t a z) (k : need v a z ≤ #(x.earlier v) + 1) : (p.sent i n v).Done v a z :=
  ⟨R.order.leads, h, ⟨i, .inr ⟨rfl, rfl⟩⟩, R.heard ▸ k⟩
theorem Ready.done {a : Fin X.G.most} (h : x.Ends X.t v i a z) : (p.sent i n v).Done v a z := by
  refine R.done_of (holds_of_ends h) ?_
  by_cases w : ∀ c w, z = .plain c w → Sums c w
  · rw [need_all w]; exact R.last_card.1 (act_ends_last h w)
  simp only [not_forall] at w
  obtain ⟨c, b, rfl, k⟩ := w
  rcases (act_ends_plain.1 h).2 with m | m | rfl
  · exact m.2.ge
  · exact (k m.1).elim
  · rw [act_need_long]; omega
/-- A masked place that the message completes was not complete before. -/
theorem Ready.not_done {a : Fin X.G.most} (h : x.Ends X.t v i a z) (m : X.Masked z) : ¬ p.Done v a z := fun D => by
  by_cases w : ∀ c w, z = .plain c w → Sums c w
  · exact R.order.not_whole (D.full R.order (need_all w))
  simp only [not_forall] at w
  obtain ⟨c, b, rfl, k⟩ := w
  rcases (act_ends_plain.1 h).2 with e | e | rfl
  · have := D.2.2.2
    rw [← R.earlier] at this
    omega
  · exact k e.1
  · exact m
/-- A place that is complete after the message was complete before, unless the message completes it. -/
theorem Ready.done_before {a : Fin X.G.most} (D : (p.sent i n v).Done v a z) (h : ¬ x.Ends X.t v i a z) : p.Done v a z := by
  have big := D.2.2.2
  rw [R.heard] at big
  have all (w : ∀ c w, z = .plain c w → Sums c w) : x.Last v i := R.last_card.2 (need_all w ▸ big)
  cases z with
  | level => exact (h ⟨D.2.1, all nofun⟩).elim
  | opened => exact (h ⟨D.2.1, all nofun⟩).elim
  | plain c w =>
    rcases act_kinds w with k | k | k
    · have ne : #(x.earlier v) + 1 ≠ need v a (.plain c w) := fun e => h (act_ends_plain.2 ⟨D.2.1, .inl ⟨k, e⟩⟩)
      have pos : 0 < need v a (.plain c w) := by rw [act_need_packed k]; omega
      have le : need v a (.plain c w) ≤ #(p.heard v) := by rw [← R.earlier]; omega
      obtain ⟨j, hj⟩ := card_pos.1 (pos.trans_le le)
      exact ⟨D.1, D.2.1, ⟨j, (mem_filter.1 hj).2⟩, le⟩
    · exact (h (act_ends_plain.2 ⟨D.2.1, .inr (.inl ⟨k, all fun _ _ e => by cases e; exact k⟩)⟩)).elim
    · exact (h (act_ends_plain.2 ⟨D.2.1, .inr (.inr k)⟩)).elim
/-- The places of a bundle are complete after the message if enough honest parties had sent before it. -/
theorem Ready.done_packed {b : Fin X.G.room} {w} (m : w ∈ v.places X.t (.packed b : X.G.Elem c))
    (h : RobustTools.room v.O (v.zone X.t (.packed b : X.G.Elem c)) X.C ≤ #(x.earlier v)) : (p.sent i n v).Done v w.1 (.plain c w.2) := by
  obtain ⟨hd, pk, rfl⟩ := act_mem_packed.1 m
  exact R.done_of hd (by rw [act_need_packed pk]; exact Nat.add_le_add_right h 1)
end Ready
end ExactSeeds.Robust.Proof.Setup
