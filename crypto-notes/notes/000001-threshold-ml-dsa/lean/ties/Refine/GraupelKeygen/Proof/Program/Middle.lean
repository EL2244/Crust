import Refine.GraupelKeygen.Proof.Program.MiddleSteps
/-! # Rounds 6 to 8 -/
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout Mid
open Refine.MoulinUnaided.Wire (Abort check)
variable [graupel_keygen.Ext] (R : Prog.Run)

theorem Mid.planned {n : ℕ} (h4 : 4 ≤ n) (h17 : n ≤ 17) : before n ++ rounds n <+: order :=
  before_succ h4 ▸ before_prefix (by omega)

theorem stage6 : Stage R 6 := fun x p s w a => by
  replace w := w (by decide)
  have e : rounds 6 = [.thin 2, .tie 219840 2816, .mirror, .range 1] := rfl
  have hp : before 6 ++ [.thin 2] ++ [.tie 219840 2816] ++ [.mirror] ++ [.range 1] <+: order := by
    simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using Mid.planned (n := 6) (by decide) (by decide)
  have er := a.round
  obtain ⟨t, et, ht⟩ := a.thinning 2 (by decide)
  refine stage_mid (k := 3) (by omega) le_rfl (by decide) fun i hi => ?_
  unfold graupel_keygen.program.Secrets.key_steps
  dsimp only
  split
  · omega
  · omega
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  rw [if_pos (show i ≤ 3#usize by scalar_tac)]
  simp only [bind_assoc_eq]
  refine spec_bind (Pl.sub_is (n := 2) (by simpa using hi)) fun j hj => spec_bind (Array.index_usize_spec _ _ (by simp [hj])) fun t' ht' => ?_
  obtain rfl : t = t' := by
    rw [ht']; simp only [hj]; exact (List.getElem?_eq_some_iff.1 et).2.symm
  refine spec_bind (thin_spec s (front (front (front hp))) (by decide) ht a.sk (all_rdy w _) (by norm_num)) ?_
  rintro ⟨k, p1⟩ ⟨g1, hk⟩
  simp only [Std.uncurry_apply_pair]
  split
  · omega
  · omega
  rotate_left
  · omega
  · omega
  · exact absurd hi ‹_›
  have back := start_le (before_prefix (n := 6) (by decide)) (show Line.cubes ∈ before 6 by decide +kernel)
  rw [show Line.cubes.len = 5632 from rfl] at back
  refine spec_bind (signing_spec g1.st (by exact a.sets.frame (ms := [.thin 2]) (by simp)) (by exact (a.trits (.inr rfl)).mono g1.later)
    (by exact a.cubes rfl) back (by exact ⟨a.products.1.mono g1.later, a.products.2.mono g1.later⟩) (front hp) (by norm_num)) ?_
  rintro ⟨r, y, p2⟩ b
  dsimp only at b
  rw [show test R.vals (6 - 1) = check .OpenedValue (∀ i < 5632, (∃ y, y ^ 3 = told R.vals .cubes i) ∧ told R.vals .cubes i ≠ 0) from rfl,
    check]
  split_ifs at b ⊢
  swap
  · subst b
    refine spec_bind (branch_err _) ?_
    rintro _ rfl
    refine spec_bind (residual_err _) ?_
    rintro _ rfl
    exact spec.ret rfl
  obtain ⟨rfl, g2, z, corr, rfl, hz, hc⟩ := b
  refine spec_bind (branch_ok _) ?_
  rintro _ rfl
  have l2 := g1.later.trans g2.later
  have s2 : St R p2 (before 6 ++ [.thin 2] ++ [.tie 219840 2816] ++ [.mirror])
      (total (before 6)) (2 ^ 26 * 6 + 2 ^ 19 + 2 ^ 17) := by simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using g2.st
  refine spec.ret ⟨rfl, spec_mono (range_round (r := 1) s2 (by decide) hp ((ranges_now a w le_rfl (by decide)).mono l2)
    (by rw [taken_skip rfl, taken_skip rfl, taken_skip rfl]; exact a.squares.mono l2) (by norm_num)) ?_⟩
  rintro y ⟨g3, hC, hm⟩
  have l3 := l2.trans g3.later
  exact ⟨by trivial, go_of l3 (by simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using g3.st) (by norm_num),
    inv_next a l3 le_rfl (by decide) rfl (by simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using hz.frame (ms := [.range 1]) (by simp))
      (by simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using hm) (hk.mono (g2.later.trans g3.later)) (fun _ => hc.mono g3.later) nofun
      (fun k => by omega) nofun hC⟩

theorem stage7 : Stage R 7 := fun x p s w a => by
  replace w := w (by decide)
  have e : rounds 7 = [.tie 0 61440, .points, .tie 222656 128, .squares, .range 2] := rfl
  have hp : before 7 ++ [.tie 0 61440] ++ [.points] ++ [.tie 222656 128] ++ [.squares] ++ [.range 2] <+: order := by
    simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using Mid.planned (n := 7) (by decide) (by decide)
  have er := a.round
  refine stage_mid (k := 4) (by omega) (by decide) (by decide) fun i hi => ?_
  unfold graupel_keygen.program.Secrets.key_steps
  dsimp only
  split
  · omega
  · omega
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  rw [if_neg (show ¬ i ≤ 3#usize by scalar_tac)]
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  split
  · omega
  · omega
  · omega
  rotate_left
  · omega
  · exact absurd hi ‹_›
  refine spec_bind (square_keys_spec s w (by exact a.sets) (by exact a.maps) (by exact a.squares) (by exact a.sk) (by exact a.mirror rfl)
    (front hp) (by norm_num)) ?_
  rintro ⟨_, p2⟩ ⟨g2, z, m, pts, g, gs, rfl, hz, hm, hpts, hg, hgs⟩
  have s2 : St R p2 (before 7 ++ [.tie 0 61440] ++ [.points] ++ [.tie 222656 128] ++ [.squares])
      (total (before 7)) (2 ^ 26 * 7 + 2 ^ 21) := by simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using g2.st
  refine spec.ret ⟨rfl, spec_mono (range_round (r := 2) s2 (by decide) hp ((ranges_now a w (by decide) (by decide)).mono g2.later) hm
    (by norm_num)) ?_⟩
  rintro y ⟨g3, hC, hm⟩
  have l3 := g2.later.trans g3.later
  exact ⟨by trivial, go_of l3 (by simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using g3.st) (by norm_num),
    inv_next a l3 (by decide) (by decide) rfl (by simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using hz.frame (ms := [.range 2]) (by simp))
      (by simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using hm) (a.sk.mono l3) nofun (fun _ => hpts.mono g3.later)
      (fun _ => ⟨hg.mono g3.later, hgs.mono g3.later⟩) nofun hC⟩

theorem stage8 : Stage R 8 := fun x p s w a => by
  replace w := w (by decide)
  have e : rounds 8 = [.tie 61440 61440, .norm, .range 3] := rfl
  have hp : before 8 ++ [.tie 61440 61440] ++ [.norm] ++ [.range 3] <+: order := by
    simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using Mid.planned (n := 8) (by decide) (by decide)
  have er := a.round
  refine stage_mid (k := 5) (by omega) (by decide) le_rfl fun i hi => ?_
  unfold graupel_keygen.program.Secrets.key_steps
  dsimp only
  split
  · omega
  · omega
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  rw [if_neg (show ¬ i ≤ 3#usize by scalar_tac)]
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  split
  · omega
  · omega
  · omega
  · omega
  rotate_left
  · exact absurd hi ‹_›
  refine spec_bind (tie_square_spec s w (by exact a.sets) (by exact a.maps) (by exact a.squares) (by exact a.points rfl)
    (front hp) (by norm_num)) ?_
  rintro ⟨_, p2⟩ ⟨g2, z, m, ns, rfl, hz, hm, hns⟩
  have s2 : St R p2 (before 8 ++ [.tie 61440 61440] ++ [.norm])
      (total (before 8)) (2 ^ 26 * 8 + 2 ^ 21) := by simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using g2.st
  refine spec.ret ⟨rfl, spec_mono (range_round (r := 3) s2 (by decide) hp ((ranges_now a w (by decide) le_rfl).mono g2.later) hm
    (by norm_num)) ?_⟩
  rintro y ⟨g3, hC, hm⟩
  have l3 := g2.later.trans g3.later
  exact ⟨by trivial, go_of l3 (by simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using g3.st) (by norm_num),
    inv_next a l3 (by decide) le_rfl rfl (by simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using hz.frame (ms := [.range 3]) (by simp))
      (by simpa only [e, List.append_assoc, List.cons_append, List.nil_append] using hm) (a.sk.mono l3) nofun nofun
      (fun _ => ⟨(a.gram le_rfl).1.mono l3, (a.gram le_rfl).2.mono l3⟩) (fun _ => hns.mono g3.later) hC⟩
end Refine.GraupelKeygen.Program
