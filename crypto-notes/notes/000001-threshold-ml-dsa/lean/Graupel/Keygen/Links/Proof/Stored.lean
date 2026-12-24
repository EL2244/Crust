import Graupel.Keygen.Links.Proof.Ending
import Graupel.Keygen.Links.Proof.Costs
/-! # On real messages, what the parties store is true, and the echoes hold -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Whole.Order (stepped)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {v : Early}

/-! ## The echoes -/
namespace World
variable {W : World Λ} {j k : Party}
/-- Two parties that have sent their lists hold the same weights. -/
theorem Core.weights (c : W.Core T N C v) (e : (W.a j).Listed) (e' : (W.a k).Listed) :
    (W.a j).view.weights = (W.a k).view.weights := by
  obtain ⟨g, w, a, b, d, p⟩ := c.lists e; obtain ⟨g', w', -, b', d', p'⟩ := c.lists e'
  obtain ⟨h, a⟩ := Option.isSome_iff_exists.1 a
  have q := (c.sent _ _ _ a).weights rfl
  obtain rfl : g = g' := Option.some.inj
    (b.symm.trans ((q j (c.sent _ _ _ b).mem).1.trans ((q k (c.sent _ _ _ b').mem).1.symm.trans b')))
  rw [p, p', (d.unique d').2]
/-- Two parties that have stored hold one history. -/
theorem Core.hist (c : W.Core T N C v) (e : (W.a j).round = 32) (e' : (W.a k).round = 32) : (W.a j).hist = (W.a k).hist := by
  obtain ⟨r, a₁, a₂, a₃, a₄⟩ := (c.stored j e).openings
  obtain ⟨r', b₁, b₂, b₃, b₄⟩ := (c.stored k e').openings
  have hj := (c.now j).mem e; have hk := (c.now k).mem e'
  have back : (W.a j).hist.back = (W.a k).hist.back := Option.some.inj ((a₃ j hj).1.symm.trans (b₃ j hj).1)
  have name : (W.a j).hist.1 = (W.a k).hist.1 := congrArg (·.1) back
  obtain rfl : r = r' := funext fun x => by
    by_cases n : N ≤ x.val
    · rw [a₂ x n, b₂ x n]
    by_cases m : x ∈ C
    · exact c.prints _ x _ _ _ (a₄ x m (by omega)) (by rw [name, c.vows (a₃ j hj).1 (a₃ k hk).1]; exact b₄ x m (by omega))
    · have := mem_honest.2 ⟨not_le.1 n, m⟩; rw [(a₃ x this).2, (b₃ x this).2]
  exact Prod.ext name (by rw [← List.cons_head?_tail a₁, ← List.cons_head?_tail b₁]; exact congrArg _ (congrArg (·.2) back))
end World

namespace Ending
/-! ## The stored keys in the ideal game -/
variable (C) in
/-- Each party that has stored holds the drawn key of each pair with an honest peer. -/
def Keyed (u : Played T N F) : Prop :=
  ∀ i, u.2.1.round i = 32 → ∀ j ∉ C, (State.secrets (u.2.2.1.state i)).keys j = u.2.1.keys (min i j, max i j)
theorem keyed_game (x) (u : Played T N F × Answers) (h : Keyed C u.1) : ∀ r ∈ (game T N C loads F x u).support, Keyed C r.2.1 := by
  intro r hr
  obtain ⟨⟨n, s, g, l⟩, o⟩ := u
  obtain ⟨y, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  clear hr
  rcases x with (m | z | ⟨i, x⟩) | σ
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 (engine_move m n s g l ▸ hu)
    split_ifs at hy
    · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
      have := (lawWith_leaves (Graupel.Proof.Text.leaves_via (Storing.move_keeps m g) _) _ z hz).2
      exact fun i e j n => (congrArg (·.keys j) (this i)).trans (h i e j n)
    · rw [mem_lawWith_pure.1 hy]; exact h
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hu
    dsimp only; rw [(Order.answer_stream hy).1]; exact h
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 (engine_reply i x n s g l ▸ hu)
    split_ifs at hy
    swap; · rw [mem_lawWith_pure.1 hy]; exact h
    obtain ⟨⟨z, t⟩, hz, rfl⟩ := mem_lawWith_map.1 hy
    have other {ι k} (ne : ι ≠ 32) (e : update s.round i ι k = 32) : s.round k = 32 := by
      by_cases q : k = i
      · rw [q, update_self] at e; exact (ne e).elim
      · rwa [update_of_ne q] at e
    cases (stepped hz).1 with
    | ignored => exact h
    | failed => exact fun k e => h k (other (by omega) e)
    | stored handle keys hx =>
      intro k e j n
      by_cases q : k = i
      · subst q hx; exact (congrArg (fun p => (State.secrets p).keys j) (update_self k _ g.state)).trans (if_neg n)
      · exact (congrArg (fun p => (State.secrets p).keys j) (update_of_ne q ..)).trans (h k ((update_of_ne q ..).symm.trans e) j n)
    | sent w u ht =>
      have := ht.range
      intro k e j n
      rw [Order.send_round, Order.note_round] at e
      rw [Order.send_keys, Order.note_keys]
      exact h k (other (by omega) e) j n
  · cases n
    · obtain ⟨d, -, hd⟩ := (PMF.mem_support_bind_iff ..).1 hu
      rw [mem_lawWith_pure.1 hd]; exact fun _ => nofun
    · rw [mem_lawWith_pure.1 hu]; exact h
theorem keyed_ends (A : Adversary Λ T N C loads F) (v) : ∀ r ∈ (ends A v).support, Keyed C r.2.1.2 :=
  lawWith_inv (Inv := fun y : Right (Λ := Λ) T N F => Keyed C y.1.2) (fun z y h r hr => by
    rw [right_eq] at hr
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact lawWith_inv (Inv := fun u : Played T N F × Answers => Keyed C u.1) keyed_game _ h x hx) _ fun _ => nofun
/-- A true store of the ideal game is a sound store of the real parties. -/
theorem sound {o a m s log n g l κ} (c : World.Core T N C v (⟨o, a, m, s, log⟩ : World Λ)) (k : Keyed C (n, s, g, l))
    (t : TrueStore T N C F κ s g) : Sound C κ (a, trim T N F g, l) := by
  have same : {i ∈ honest N C | (a i).round = 32} = {i ∈ honest N C | s.round i = 32} := filter_congr fun i _ => (c.ended i).symm
  unfold Sound
  dsimp only
  rw [same]
  refine ⟨t.1, t.2.1, t.2.2, fun i hi j hj => ?_⟩
  obtain ⟨p, e⟩ := mem_filter.1 hi; obtain ⟨p', e'⟩ := mem_filter.1 (mem_of_mem_erase hj)
  obtain ⟨l, q⟩ := mem_honest.1 p; obtain ⟨l', q'⟩ := mem_honest.1 p'
  refine (if_pos l').trans ((k i e j q').trans (Eq.symm ((if_pos l).trans ((k j e' i q).trans ?_))))
  rw [min_comm, max_comm]

/-! ## The claims -/
theorem echoes : Echoes := fun Λ T N C loads E F A qH q M h l _ => by
  refine (le_last h l le_rfl (mean_le _ fun v _ => (last_le l v (test' := fun _ => False) ?_).trans ?_)).trans_eq (zero_add _)
  · rintro _ ⟨⟨n, a, g, e⟩, o, m⟩ ⟨_, ⟨⟨_, _, _⟩, _, s, _, _⟩, _⟩ - ⟨-, -, -, -, -, -, -, -, -, log, c⟩ ⟨i, j, ⟨x, x', y⟩ | ⟨x, x', y⟩⟩
    exacts [y (c.weights x x'), y (c.hist x x')]
  · exact mean_le _ fun _ _ => (ind_neg id).le.trans zero_le
theorem stores : Stores := fun Λ T N C loads E F A qH q M h l l' few => by
  have a := Whole.Main.stores_some T N C loads E F _ _ _ l l' few (costs Λ T N C loads E F A qH q M h)
  rw [show ((qH + 3 * M : ℕ) : ℝ) + M = qH + 4 * M by push_cast; ring] at a
  refine (le_ideal h l (fun s => s.1.stored.isSome ∧ ∀ κ ∈ Made.law.support, ¬ TrueStore T N C F κ s.1 s.2.1) ?_).trans
    (add_le_add_left a _)
  rintro v _ ⟨⟨n, a, _, e⟩, o, m⟩ ⟨_, ⟨⟨_, _, _⟩, _, s, g, _⟩, _⟩ y ⟨-, -, -, rfl, rfl, -, -, -, -, log, c⟩ ⟨⟨i, r⟩, no⟩
  exact ⟨Option.isSome_iff_ne_none.2 fun u => c.empty u i r, fun κ u t => no κ u (sound c (keyed_ends A v _ y) t)⟩
end Ending
end Graupel.Keygen.Links
