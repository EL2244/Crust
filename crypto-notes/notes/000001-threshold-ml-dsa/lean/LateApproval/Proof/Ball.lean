import LateApproval.Proof.Plan
import MoulinTables.Proof.Ball

/-! # Released signatures, for most functions on seeds -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Classical Function Hop
open scoped ENNReal

theorem releasedBall : ReleasedBall := by
  intro S C X excused χ good fine l δ y A v n w ok key close hδ few hε step step' fix fit sends bounds hy n₁ n₂ bound
  refine near_mono (near_bare C A (p := fun b => if b then strictWritten C excused A else strict S C excused A) false
    (fun b g => ?_) (some_key.map (·, S.start, [])) (profile_relaying C (lastStrict excused)) (steps_relaying C step _ fun a s =>
      (Prog.Calls.recompute calls_look ..).bind fun _ => (Prog.Calls.accepts calls_look ..).map) hε sends bounds) ?_
  · cases b
    · exact strict_false ..
    · exact strict_true ..
  have net := (net_le C A hε step' fix fit sends bounds).trans bound
  obtain ⟨-, -, c, d, hc, hd, line, touch⟩ := tangent ok hy
  have h := MoulinTables.Ball.lift (ideal χ) (fun k b => ¬ good k b) (strictWritten C excused A) (unarmed X χ A (netHost C X)) (pure False) (pure False)
    (.ofReal c) (.ofReal d) (.ofReal δ) few fun g => by
      rw [fixed_false, add_zero, add_zero, fixed_unarmed]
      simp only [strictWritten, KeyOnly.fixed_bind, fixed_sample, KeyOnly.bind_true, fixed_writing, KeyOnly.mean_map', fixed_accepts (fixed_read g _),
        fixed_recompute (fixed_read g _), PMF.pure_bind, KeyOnly.fixed_pure, pure_true, fixed_netHost, key]
      refine (mean_le_add_bad _ (B := fun k => ¬ good k fun ct => g (List.ofFn ct)) (g' := fun k => .ofReal c *
          mean (lawWith (spared C X (fun ct => g (List.ofFn ct)) k.pub) (A.serve (inner g S k.pub.pk) ([], fun _ => none)) (X.start, 0, []))
            (fun b => ind (acc (laid g b.1.2.2) k.pub.pk b.1.1.1 b.1.1.2 ∧
              (b.1.1.1, wOf (laid g b.1.2.2) k.pub.pk b.1.1.2) ∉ b.2.2.2)) + .ofReal d)
        (fun _ => mean_ind_le_one ..) fun k _ hk => ?_).trans ?_
      · have h := (close (fun ct => g (List.ofFn ct)) k (not_not.1 hk) (aroundStrict A g k.pub.pk)).trans (line _ ENNReal.toReal_nonneg)
        simp only [Run.odds] at h
        rw [← mean_ind (E := fun r : (Prop × Bytes × High) × S.State × ℕ => r.1.1 ∧ S.valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2),
          ← mean_ind (E := fun r : (Prop × Bytes × High) × X.Sim × ℕ × Armed => r.1.1 ∧ r.1.2 ∉ r.2.2.2), aroundStrict,
          lawWith_map, lawWith_map, KeyOnly.mean_map', KeyOnly.mean_map'] at h
        refine (ENNReal.ofReal_toReal (mean_ind_ne_top _ _)).ge.trans ((ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_))
        rw [ENNReal.ofReal_add (by positivity) hd, ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
      · rw [mean_add_const, mean_mul]
  rw [show law (pure False : P Prop) (fun _ => none) True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero] at h
  have t1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) (law_top (unarmed X χ A (netHost C X)))
  have t2 := ENNReal.add_ne_top.2 ⟨t1, ENNReal.ofReal_ne_top (r := d)⟩
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t2, ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add t2 ENNReal.ofReal_ne_top, ENNReal.toReal_add t1 ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hδ, ENNReal.toReal_ofReal hd] at h
  have := mul_le_mul_of_nonneg_left net hc
  simp only [Bool.not_false, if_true]
  unfold Pr at *
  linarith

end LateApproval
