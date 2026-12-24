import ExactSeeds.Robust.Proof.ProgressCourse
import ExactSeeds.Robust.Proof.Parts
/-! Progress: the reply that the coordinator forms from true messages is true. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress.Gather
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg Place)
variable {X : Setup} {u : X.G.Sight} {c : Rg} {V : X.Vals} {a : Fin X.G.most} {P : Finset X.G.H} {k : X.G.H → X.G.Packet}

theorem coord_theta {b b' : ℕ} (h : b < X.G.width c) (h' : b' < X.G.width c) (v : c.V) :
    X.G.coord c b (X.G.theta c b' * X.G.up c v) = if b = b' then v else 0 := by
  cases c
  · exact X.fits.engine.coords b h b' h' v
  all_goals
    obtain rfl : b = 0 := Nat.lt_one_iff.1 h
    obtain rfl : b' = 0 := Nat.lt_one_iff.1 h'
    exact one_mul v
theorem coord_sum {ι : Type} {D : Finset ι} (β : ι → ℕ) (τ : ι → c.V) {y₀ : ι} (h : y₀ ∈ D) (lt : ∀ y ∈ D, β y < X.G.width c)
    (inj : ∀ y ∈ D, β y₀ = β y → y = y₀) : X.G.coord c (β y₀) (∑ y ∈ D, X.G.theta c (β y) * X.G.up c (τ y)) = τ y₀ := by
  rw [map_sum, sum_eq_single_of_mem y₀ h fun y hy ne => by rw [coord_theta (lt _ h) (lt _ hy), if_neg fun e => ne (inj y hy e)],
    coord_theta (lt _ h) (lt _ h), if_pos rfl]
theorem long_of {x : Place X.Γ.σ c} (p : ¬ Packs c x) (s : ¬ Sums c x) : c = .long := by
  match c, x with
  | .two, .top .. | .short, .fetch .. => exact (p trivial).elim
  | .two, .mark _ | .short, .shift _ => exact (s trivial).elim
  | .long, _ => rfl

variable (named : X.G.H → X.G.Wires) {t : X.G.Streams} (hm : t.mask = V.t.mask)
include hm
theorem plain (f : Fit u) (card : #P = X.Γ.f + 1) {x} (q : u.Holds X.t a (.plain c x))
    (tr : ∀ e : X.G.Elem c, (a, x) ∈ u.places X.t e → ∀ j, (IsBare e → j ∈ P) → (¬ IsBare e → j ∈ u.O) →
      k j c e = u.message X.A X.t j (store (wires V.val named j) t j) c e) :
    gather X.pk P u k a (.plain c x) = V.truth u a (.plain c x) := by
  refine (if_pos q).trans ?_
  dsimp only
  split_ifs with p s
  · have am : (a, x) ∈ u.among X.t c (Packs c) := mem_filter.2 ⟨mem_univ _, q, p⟩
    have mem : (a, x) ∈ u.places X.t (.packed (u.pos X.t c (a, x)).1 : X.G.Elem c) := mem_filter.2 ⟨am, rfl⟩
    have ok := (X.fits.engine.pos c (#u.O - 2 * X.Γ.f) (u.among X.t c (Packs c)) (u.home c) (Nat.sub_pos_of_lt f)).2
    have e := Total.packed_messages named hm f ⟨_, mem⟩ _ (Total.home_mem_zone f mem)
    refine (congrArg _ ((sum_congr rfl fun j hj => congrArg _ (tr _ mem j nofun fun _ => hj)).trans e)).trans ?_
    refine coord_sum (fun w => (u.pos X.t c w).2) (fun w => V.truth u w.1 (.plain c w.2)) (y₀ := (a, x)) (mem_filter.2 ⟨mem, rfl⟩)
      (fun y hy => (ok y (mem_filter.1 (mem_filter.1 hy).1).1).2.1) fun y hy e => ?_
    obtain ⟨hy, hh⟩ := mem_filter.1 hy
    obtain ⟨hy, hn⟩ := mem_filter.1 hy
    exact ((ok _ am).2.2 y hy hh.symm (Prod.ext hn.symm e)).symm
  · have am : (a, x) ∈ u.among X.t c (Sums c) := mem_filter.2 ⟨mem_univ _, q, s⟩
    have mem : (a, x) ∈ u.places X.t (.summed (u.line X.t c (a, x)).1 : X.G.Elem c) := mem_filter.2 ⟨am, rfl⟩
    have ok := X.fits.engine.line c (u.among X.t c (Sums c))
    have e := Total.sum_messages named hm f (e := .summed (u.line X.t c (a, x)).1) ⟨_, mem⟩ nofun nofun
    refine (congrArg _ ((sum_congr rfl fun j hj => tr _ mem j nofun fun _ => hj).trans e)).trans ?_
    refine coord_sum (fun w => (u.line X.t c w).2) (fun w => V.truth u w.1 (.plain c w.2)) (y₀ := (a, x)) mem
      (fun y hy => ok.2 y (mem_filter.1 hy).1) fun y hy e => ?_
    obtain ⟨hy, hn⟩ := mem_filter.1 hy
    exact ok.1 hy am (Prod.ext hn e.symm)
  · obtain rfl := long_of p s
    have mem : (a, x) ∈ u.places X.t (.bare x : X.G.Elem .long) := mem_filter.2 ⟨mem_univ _, q, rfl⟩
    obtain ⟨-, a', e⟩ := Total.places_bare (u := u) (w := x) ⟨_, mem⟩
    obtain ⟨rfl⟩ : (a, x) = (a', x) := by rwa [e, mem_singleton] at mem
    have sh := ((Total.spread named hm).part_long X.A (u.seen a) u.full x (u.home .long (a, x))).interpolate (P := P)
      (Set.subset_univ _) (by omega)
    refine Eq.trans ?_ (sh.trans (V.part_home _ u.full (.inr rfl)))
    exact sum_congr rfl fun j hj => congrArg _ ((tr _ mem j (fun _ => hj) fun n => (n ⟨x, rfl⟩).elim).trans (Total.message_bare e _))
theorem level (f : Fit u) {au n i} (q : u.Holds X.t a (.level au c n i))
    (tr : ∀ j ∈ u.O, k j c (.level n i) = u.message X.A X.t j (store (wires V.val named j) t j) c (.level n i)) :
    gather X.pk P u k a (.level au c n i) = V.truth u a (.level au c n i) := by
  obtain rfl : au = u.au := q.1
  refine (if_pos q).trans ((sum_congr rfl tr).trans ((Total.sum_messages named hm f (e := .level n i) ⟨a, q⟩ nofun nofun).trans ?_))
  obtain ⟨_, e⟩ := (Sched.holds_clock q nofun).1
  simp only [carried, e, Option.map_some, Option.getD_some]
theorem opened (f : Fit u) {au s} (q : u.Holds X.t a (.opened au c s))
    (tr : ∀ j ∈ u.O, k j c (.opened s) = u.message X.A X.t j (store (wires V.val named j) t j) c (.opened s)) :
    gather X.pk P u k a (.opened au c s) = V.truth u a (.opened au c s) := by
  obtain rfl : au = u.au := q.1
  refine (if_pos q).trans ((sum_congr rfl tr).trans ((Total.sum_messages named hm f (e := .opened s) ⟨a, q⟩ nofun nofun).trans ?_))
  obtain ⟨_, e⟩ := (Sched.holds_clock q nofun).1
  simp only [carried, e, Option.map_some, Option.getD_some]
end ExactSeeds.Robust.Proof.Progress.Gather
