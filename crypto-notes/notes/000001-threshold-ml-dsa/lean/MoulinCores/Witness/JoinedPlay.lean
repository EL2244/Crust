import MoulinCores.Witness.Wire.Wins
import MoulinCores.Proof.Joined.Second
import MoulinCores.Proof.Joined.FirstKind
import MoulinCores.Statement.Beside

/-! # The joined games can be won, and the runs beside corrupt signers have true points -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Function Classical Wire Wire.Witness.Wins
open Finset hiding image
variable {p : Profile}

/-- **The joined game of the second kind can be won** under each sampler, exactly as often as a stock key passes the key test. -/
theorem joinedSecond_winnable (R : Rings p) (ν) (C C' : Finset p.Party) (N : Counts) :
    let x := Pr (Wire.gameShown ν C C' N fun _ => Wire.Witness.thief R)
    x = (Stock.key.toOuterMeasure {s | KeyTest s.1}).toReal ∧ 0.6 ≤ x := by
  refine pr_game ?_
  rw [Joined.Second.shown_eq]
  refine Prog.Same.right _ fun key => (Prog.Same.sample_const _ _).trans ?_
  have e : (Joined.Second.hostOf (moveWith (R := R) ν C C' N key) (.inr (.call .key default fun _ _ => (0, default, 0))) ({}, {}, 0)).Same
      (pure ((shown key, none), { book := { key := shown key, keyed := True } }, {}, 0)) := by
    show (move (R := R) C C' N key (.call .key default fun _ _ => (0, default, 0)) ({}, {}, 0)).Same _
    rw [Outer.move_call, if_pos (by trivial)]
    exact ((Wire.Witness.Wins.key_step _ C N key _).left _).trans (.refl _)
  refine ((one_call Table.law (fun _ _ => rfl) e fun r => rob r.1).left _).trans (.of_eq ?_)
  rw [bind_map_left]; rfl

/-- **The joined game of the first kind can be won** under each sampler, exactly as often as a stock key passes the key test. -/
theorem joinedFirst_winnable (R : Rings p) (panel ν) (C C' : Finset p.Party) (N : Counts) :
    let x := Pr (First.gameShown panel ν C C' N fun _ => First.Witness.thief R)
    x = (Stock.key.toOuterMeasure {s | KeyTest s.1}).toReal ∧ 0.6 ≤ x := by
  refine pr_game ?_
  rw [Joined.FirstKind.shown_eq]
  refine Prog.Same.right _ fun key => (Prog.Same.sample_const _ _).trans ?_
  have e : (Joined.FirstKind.hostOf (First.moveWith (R := R) panel ν C C' N key) (.inr (.call .key (fun _ => {}) 0 0)) {}).Same
      (pure ((shown key, none, False), { desk := { book := { key := shown key, keyed := True } } })) := by
    show (First.move (R := R) panel C C' N key (.call .key (fun _ => {}) 0 0) {}).Same _
    rw [First.Ends.move_call, if_pos (by trivial)]
    exact ((Wire.Witness.Wins.key_step _ C N key _).left _).trans (.refl _)
  refine ((one_call First.Table.law (fun _ _ => rfl) e fun r => rob r.1).left _).trans (.of_eq ?_)
  rw [bind_map_left]; rfl

/-- **The opened values read the key:** one value can open under one short key and not under another. -/
theorem opened_reads : ∃ w, w ∈ (opened fun _ => -4).support ∧ w ∉ (opened fun _ => 4).support := by
  refine ⟨(fun _ => -4, cross (fun _ => -4) (fun _ => -4) 0, sideSquares (cross (fun _ => -4) (fun _ => -4))), ?_, ?_⟩
  · simp only [opened, boxInt, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.monad_map_eq_map, PMF.mem_support_map_iff]
    refine ⟨0, ⟨0, PMF.mem_support_uniformOfFintype _, ?_⟩, ⟨0, by norm_num⟩, PMF.mem_support_uniformOfFintype _, ⟨0, by norm_num⟩,
      PMF.mem_support_uniformOfFintype _, ?_⟩
    · funext i; simp
    · simp
  · simp only [opened, boxInt, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.monad_map_eq_map, PMF.mem_support_map_iff]
    rintro ⟨r, ⟨v, -, rfl⟩, _, -, _, -, e⟩
    have := congrFun (congrArg Prod.fst e) 0
    simp only [Pi.add_apply] at this
    omega

/-- **A true sharing meets the premises of `RateBeside` on points.** Let each value have a polynomial of degree `f` through the named points, and let
the weighted points have the form of `Points`. Then the scalars of corrupt signers are zero, all scalars sum to 1 and all offsets to zero. -/
theorem true_sharing {V R ι : Type} [CommRing V] [CommRing R] [Algebra V R] (pr : R →ₗ[V] V) (pos L named : ι → R) (f : ℕ) (S C C' : Finset ι)
    (one : pr 1 = 1) (hC : C ⊆ C') (hL : ∀ F : Polynomial R, F.natDegree ≤ f → ∑ j ∈ S, L j * F.eval (pos j) = F.eval 0) (unit base : ι → V)
    (h : ∀ (x : V) (F : Polynomial R), F.natDegree ≤ f → F.eval 0 = algebraMap V R x →
      (∀ l ∈ C', F.eval (pos l) = named l) → ∀ j ∈ S, pr (L j * F.eval (pos j)) = unit j * x + base j)
    (ex : ∀ x : V, ∃ F : Polynomial R, F.natDegree ≤ f ∧ F.eval 0 = algebraMap V R x ∧ ∀ l ∈ C', F.eval (pos l) = named l) :
    (∀ j ∈ S ∩ C, unit j = 0) ∧ ∑ j ∈ S, unit j = 1 ∧ ∑ j ∈ S, base j = 0 := by
  obtain ⟨F0, a0, b0, c0⟩ := ex 0
  obtain ⟨F1, a1, b1, c1⟩ := ex 1
  have z : ∑ j ∈ S, base j = 0 := by
    have := congrArg pr (hL F0 a0)
    rw [map_sum, b0, map_zero, map_zero, sum_congr rfl fun j s => h 0 F0 a0 b0 c0 j s] at this
    simpa using this
  refine ⟨fun j hj => ?_, ?_, z⟩
  · obtain ⟨s, c⟩ := mem_inter.1 hj
    have e0 := h 0 F0 a0 b0 c0 j s
    have e1 := h 1 F1 a1 b1 c1 j s
    rw [c0 j (hC c)] at e0; rw [c1 j (hC c), e0] at e1
    simpa using e1.symm
  · have := congrArg pr (hL F1 a1)
    rw [map_sum, b1, map_one, one, sum_congr rfl fun j s => h 1 F1 a1 b1 c1 j s] at this
    simpa [sum_add_distrib, z] using this

/-- **With no corrupt party the run beside corrupt signers is the honest run.** -/
theorem drive_empty (v : Choices p) (msg : Bytes) : drive ∅ v [] msg = coordinate v msg := by
  have z (A : Mat) : image A 0 = 0 := by simp [image, modq_zero, app_zero]
  simp only [drive, coordinate, sdiff_empty, List.map_nil, List.sum_nil]
  refine congrArg _ (funext fun k => ?_)
  cases k with
  | none => rfl
  | some k =>
    simp only [Prod.fst_zero, modq_zero, add_zero]
    rw [show image k.1.2 (List.map (fun x : Pair × Vec 6 Fq => x.1) []).sum - (List.map (fun x : Pair × Vec 6 Fq => x.2) []).sum = 0 from by simp [z]]
    rfl
theorem follow_empty (ν) (v : Choices p) (msg : Bytes) : follow ν ∅ v msg = coordinate v msg := by
  simp only [follow, inter_empty, toList_empty, List.mapM_nil, pure_bind, drive_empty]

end MoulinCores.Witness
