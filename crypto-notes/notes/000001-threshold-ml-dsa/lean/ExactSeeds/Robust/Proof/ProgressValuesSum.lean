import ExactSeeds.Robust.Proof.ProgressValuesSumGather
import ExactSeeds.Robust.Proof.Check
/-! Progress: true messages under a test make the test true. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress.Values
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg Place)
variable {Y : Scene} {J : Turn Y} {m : Y.X.Mem} {w : Desk Y} {u u₀ u' v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins}
  {x : Y.G.Test} {c : Rg} {k : Check}

theorem test_au {a} : (v.test k a).au = v.au := by
  unfold Sight.test Sight.au Sight.mode Test.au
  cases v.task <;> rfl
theorem test_first {a} (f : (v.test k a).Folds c) : v.test k a = v.test .first a := by
  unfold Sight.test at f ⊢
  cases t : v.task with
  | run => rw [t] at f; rw [f.1.2]
  | audit => rfl
theorem needed_sub (o : u.O = J.r.O) : J.panel ⊆ J.needed u := by
  unfold Turn.needed
  split
  exacts [Subset.rfl, Subset.rfl, o ▸ J.sub]
theorem needed_all {a z} (q : u.Holds Y.X.t a z) (n : ∀ p, z ≠ .plain .long p) : J.needed u = u.O := by
  have : (∀ a g, u.step Y.X.t ≠ .low a g) ∧ ∀ a g D, u.step Y.X.t ≠ .band a g D := by
    match z, q with
    | .plain .two (.top ..), q => rw [q.1]; exact ⟨nofun, nofun⟩
    | .plain .short (.fetch ..), ⟨_, _, _, s, _⟩ | .plain .short (.shift _), ⟨_, _, _, s, _⟩ | .plain .two (.mark _), ⟨_, _, s, _⟩ =>
      rw [s]; exact ⟨nofun, nofun⟩
    | .plain .long p, _ => exact (n p rfl).elim
    | .level .., q | .opened .., q =>
      obtain ⟨_, s⟩ := (Sched.holds_clock q nofun).1
      obtain ⟨s, -⟩ | ⟨_, s, -⟩ := Sched.clock_iff.1 s <;> rw [s] <;> exact ⟨nofun, nofun⟩
  unfold Turn.needed
  split
  · exact (this.1 _ _ ‹_›).elim
  · exact (this.2 _ _ _ ‹_›).elim
  · rfl
/-- The place lies under the test, on the label of its first attempt. -/
def Below (x : Y.G.Test) (u : Y.G.Sight) : Y.G.Spot → Prop
  | .plain c p => ∃ i, x.covers i c p ∧ (x.seen i).tag = (u.seen 0).tag
  | .level _ c .. | .opened _ c _ => x.Folds c ∧ u.au = x.au ∧ (x.seen 0).tag = (u.seen 0).tag

variable (n : Y.X.Named m J.r)
  (t : ∀ j ∈ J.r.O, ∀ z ∈ m.trail j, ∀ c e, Under Y.X.pk x (j ∈ J.panel) z.u c (some e) → TrueAt w j z c (some e))
include n t
/-- The reply at a place under the test is true, and it stays. -/
theorem held_true (cu : J.Course m u') (g : J.Gives m u' e y) (af : Y.X.After (Y.X.next u' e y) v) {z} (q : u'.Holds Y.X.t 0 z)
    (b : Below x u' z) : (v.seen 0).got z = w.vals.truth v 0 z := by
  obtain ⟨o, f, -⟩ := cu.facts n
  have gu := (cu.leads n).grown
  rw [got_held gu g.1 af q, truth_stays _ gu (af.head ⟨e, y, g.1, rfl⟩) q, Msg.on, dif_pos Y.most]
  obtain ⟨d, rfl, hd⟩ := g.2.2 fun r => (reveals_silent r).2 _ _ q
  have tr {c} (e : Y.G.Elem c) (j) (hj : j ∈ J.needed u') (hj' : j ∈ J.r.O) (U : Under Y.X.pk x (j ∈ J.panel) u' c (some e)) :
      d j c e = u'.message Y.X.A Y.X.t j (w.held j) c e := by
    obtain ⟨z, hz, rfl, ez⟩ := hd j hj
    exact ez ▸ t j hj' z hz c e U
  have fold (s) (p : u'.Holds Y.X.t 0 s) (n : ∀ c x, s ≠ .plain c x) : (u'.folding Y.X.t).seen 0 = u'.seen 0 := by
    rw [folding_eq p n, Steps.test_zero]
  rcases z with ⟨c, p⟩ | ⟨au, c, l, i⟩ | ⟨au, c, s⟩
  · refine Gather.plain (V := w.vals) (a := ⟨0, Y.most⟩) w.m.named rfl f J.card q fun e mem j h₁ h₂ => ?_
    have U (h : (∃ y, e = .bare y) → j ∈ J.panel) : Under Y.X.pk x (j ∈ J.panel) u' c (some e) := by
      obtain ⟨i, cov, tg⟩ := b
      cases e
      case level => exact (notMem_empty _ mem).elim
      case opened => exact (notMem_empty _ mem).elim
      all_goals exact ⟨⟨_, mem⟩, h, _, mem, i, cov, tg⟩
    by_cases r : IsBare e
    · exact tr e j (needed_sub o (h₁ r)) (J.sub (h₁ r)) (U h₁)
    · refine tr e j ?_ (o ▸ h₂ r) (U h₁)
      rw [needed_all q]
      · exact h₂ r
      rintro p' ⟨rfl, -⟩
      cases e
      case bare => exact r ⟨_, rfl⟩
      case packed => exact (mem_filter.1 (mem_filter.1 mem).1).2.2
      case summed => exact (mem_filter.1 (mem_filter.1 mem).1).2.2
      all_goals exact notMem_empty _ mem
  · refine Gather.level (V := w.vals) (a := ⟨0, Y.most⟩) w.m.named rfl f q fun j hj =>
      tr _ j (by rwa [needed_all q nofun]) (o ▸ hj) ⟨⟨0, q.1 ▸ q⟩, b.1, b.2.1, ?_⟩
    rw [fold _ q nofun, b.2.2]
  · refine Gather.opened (V := w.vals) (a := ⟨0, Y.most⟩) w.m.named rfl f q fun j hj =>
      tr _ j (by rwa [needed_all q nofun]) (o ▸ hj) ⟨⟨0, q.1 ▸ q⟩, b.1, b.2.1, ?_⟩
    rw [fold _ q nofun, b.2.2]
/-- The same for a place that stands on a path before the view. -/
theorem path_true (f : Y.X.First u₀) (c₀ : J.Course m u₀) (p : ReflTransGen (J.Hop m) u₀ u) (af : Y.X.After u v) {z}
    (h : ∃ u', Y.X.After u₀ u' ∧ TransGen Y.X.Follows u' u ∧ u'.Holds Y.X.t 0 z)
    (b : ∀ u', J.Course m u' → u'.au = u.au → Below x u' z) : (v.seen 0).got z = w.vals.truth v 0 z := by
  obtain ⟨u', l, l', q⟩ := h
  obtain ⟨u', p₁, p₂, q⟩ := on_path (fun _ _ => Turn.Hop.follows) f p l l' q
  have cu : J.Course m u' := by
    clear p₂ q
    induction p₁ with
    | refl => exact c₀
    | tail _ s ih => obtain ⟨e, y, g, rfl⟩ := s; exact ih.next g
  have au := (after_key (hops_after p₂.to_reflTransGen)).2.2.2.2.1
  obtain ⟨_, ⟨e, y, g, rfl⟩, p₃⟩ := TransGen.head'_iff.1 p₂
  exact held_true n t cu g ((hops_after p₃).trans af) q (b _ cu au.symm)
omit t in
theorem opening {g} : Y.X.Opening (m.first J.r [J.lay] g) := ⟨m, J.r, [J.lay], n.1, n.2.2.1, rfl⟩
omit n t in
theorem band_zero (V : Y.X.Mem) (s : Y.G.Seen) (cubic) {p : Place Y.Γ.σ c} {i} (e : (.plain c p : Y.G.Spot) = .plain .long (.band i))
    (d : i ∉ s.doubt) : w.vals.plain s cubic c p = 0 := by
  cases e
  rw [truth_band, if_neg d]
/-- The rows that a refusal leaves to its audit are true on the last view of the run. -/
theorem left_true {u₁} (r : J.Ran m u₁) (g : J.Gives m u₁ e y) {s} (sh : Y.X.Shuts u₁ e y s) {p} (o : s.1.Left c p)
    (b : ∀ u', J.Course m u' → Below x u' (.plain c p)) :
    ((Y.X.next u₁ e y).seen 0).got (.plain c p) = w.vals.truth (Y.X.next u₁ e y) 0 (.plain c p) := by
  have es := r.shut sh
  obtain ⟨d, nm, path⟩ := id r
  have one : Y.X.After u₁ (Y.X.next u₁ e y) := .single ⟨e, y, g.1, rfl⟩
  obtain ⟨u', l, l', q⟩ | ⟨i, ei, nd, no⟩ := covered_left (opening n) (hops_after path) g.1 sh o
  · rw [es] at q
    rcases reflTransGen_iff_eq_or_transGen.1 l' with rfl | l'
    · exact held_true n t (.inl r) g .refl q (b _ (.inl r))
    · exact path_true n t (.inl (opening n)) (.inl ⟨d, nm, .refl⟩) path one ⟨u', l, l', q⟩ fun u' c _ => b u' c
  · rw [es] at nd no
    have z₁ : (u₁.seen 0).got (.plain c p) = 0 :=
      (got_same (hops_after path) fun u' a₁ a₂ => no u' a₁ a₂.to_reflTransGen).trans (congrFun ((opening n).got 0) _)
    rw [Sched.next_got, Pi.add_apply, z₁, Sched.on_zero g.1 (no u₁ (hops_after path) .refl), add_zero]
    exact (band_zero m _ _ ei nd).symm
omit t in
theorem below_plain (cu : J.Course m u) {i p} (cov : (u.test k 0).covers i c p) (c' : J.Course m u') :
    (u.test k 0).seen i = u.seen 0 ∧ Below (u.test k 0) u' (.plain c p) := by
  obtain ⟨-, -, one, -, tg, -⟩ := cu.facts n
  obtain ⟨b, lt, sb, -⟩ := test_seen (cu.leads n).grown (by omega) cov
  obtain rfl : b = 0 := by omega
  exact ⟨sb, i, cov, by rw [sb, tg, (c'.facts n).2.2.2.2.1]⟩
end ExactSeeds.Robust.Proof.Progress.Values
