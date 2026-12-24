import Refine.GlazeJoined.Proof.Arg.Draws
import Refine.GlazeLasting.Proof.Argue.Tossed.Arg.Hashes
/-! # Points, positions and places -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze (draws)
open Glaze.Argument (Reads many fresh fresh_good fresh_push draws_all draws_prefix draws_succ loop_div' sample sample_fp_runs contains_spec mem_holds
  contains_usize' shift_one nats_at)

theorem draw_points_runs {p S f} (fine : Fine S) (hp : SizesAre p S) (s : mldsa.keccak.Stream) (h : Gives s f 4) :
    Runs (argument.draw_points p s) (points S f) fun r y => Holds r.1.val y := by
  unfold argument.draw_points argument.draw_points_loop points
  have := fine.bounds.points
  have := hp.points
  refine runs_distinct _ _ _ _ (fun v j (σ : mldsa.keccak.Stream × Fps) => Holds σ.2.val v ∧ Gives σ.1 f j) _ _ ⟨Holds.nil, h⟩ ?_ ?_
  · rintro ⟨s, w⟩ v j ⟨h1, h2⟩ lt
    have l := h1.length
    dsimp only at *
    unfold argument.draw_points_loop.body
    rw [if_pos (by scalar_tac), ← Option.map_id' (x := sample f j)]
    refine Runs.map (sample_fp_runs s h2) ?_
    rintro ⟨x, s1⟩ q - ⟨c, e1, g⟩
    dsimp only at *
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have v2 : i2.val = 2 ^ 20 := by rw [hi2]; simp [U64.size, U64.numBits]
    rw [e1] at hi1
    split
    · rename_i c1
      have c1 : 2 ^ 20 ≤ q.1.val := by rw [← hi1, ← v2]; exact c1
      step with contains_spec Fp.Insts.CoreCmpPartialEqFp (fun _ _ => rfl) w.deref x as ⟨b, hb⟩
      rw [deref_val] at hb
      split
      · rename_i c2
        have : q.1 ∈ v := e1 ▸ (mem_holds h1 c).1 (hb.1 c2)
        exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (fun a => a.2 this)]; exact h1, g⟩
      · rename_i c2
        have : q.1 ∉ v := fun m => c2 (hb.2 ((mem_holds h1 c).2 (e1 ▸ m)))
        step as ⟨v1, hv1⟩
        exact ⟨_, rfl, by rw [if_pos ⟨c1, this⟩, hv1]; exact h1.push c e1, g⟩
    · rename_i c1
      have c1 : ¬ 2 ^ 20 ≤ q.1.val := by rw [← hi1, ← v2]; exact c1
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (fun a => c1 a.1)]; exact h1, g⟩
  · rintro ⟨s, w⟩ v j ⟨h1, h2⟩ e
    have l := h1.length
    dsimp only at *
    unfold argument.draw_points_loop.body
    rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
theorem points_good {S : Sizes} {f e} (h : points S f = some e) : e.length = S.points ∧ e.Nodup ∧ ∀ x ∈ e, 2 ^ 20 ≤ x.val := by
  obtain ⟨h1, h2, h3⟩ := distinct_good h (Q := fun _ => True) fun _ _ _ => trivial
  exact ⟨h1, h2, fun x hx => (h3 x hx).1⟩
theorem sample_index_spec {f j} (s : mldsa.keccak.Stream) (h : Gives s f j) (n : Usize) (hn : n.val = 2 ^ 13) :
    glaze_proof.hash.sample_index s n ⦃ x t => x.val = number (Mldsa.read f j 4) % 2 ^ 13 ∧ Gives t f (j + 4) ⦄ := by
  unfold glaze_proof.hash.sample_index
  step as ⟨s1, back, h1, h2⟩
  step with Mldsa.squeeze_spec s s1 h as ⟨t, y, e1, e2, e3⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨v, hv⟩
  have n4 : s1.val.length = 4 := by rw [h1]; simp
  have b : (back y).val = y.val := by
    rw [h2]; simp only [Array.from_slice]
    rw [dif_pos (by rw [e1, n4]; rfl)]; simp
  have vi : i.val = number (Mldsa.read f j 4) := by
    show i.bv.toNat = _
    rw [hi, BitVec.toNat_cast, fromLE_toNat, b, e2, n4]
  have v1 : i1.val = i.val := by rw [hi1]; simp
  exact ⟨by rw [hv, Scalar.and_low (k := 13) (by rw [hi2, hn]), v1, vi], n4 ▸ e3⟩
theorem positions_good {S : Sizes} {f l} (h : positions S f = some l) : l.length = S.positions ∧ l.Pairwise (· < ·) ∧ ∀ p ∈ l, p < 2 ^ 13 := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2, h3⟩ := distinct_good hd (Q := (· < 2 ^ 13)) fun _ _ e => by cases e; exact Nat.mod_lt _ (by norm_num)
  refine ⟨?_, List.pairwise_lt_range.filter _, fun p hp => List.mem_range.1 (List.mem_filter.1 hp).1⟩
  rw [← h1, ← sort_filter h2 fun x hx => (h3 x hx).2, List.length_insertionSort]
theorem draw_positions_runs {p S f} (fine : Fine S) (h : SizesAre p S) (s : mldsa.keccak.Stream) (hs : Gives s f 4) :
    Runs (argument.draw_positions p s) (positions S f) fun r y => nats r.1.val = y := by
  unfold argument.draw_positions argument.draw_positions_loop positions
  have hq := fine.bounds.positions
  have e0 := h.positions
  have big := usize_big
  have key := runs_distinct (fun x => argument.draw_positions_loop.body p.log_leaves p.positions x.1 x.2)
    (fun a => some (number (read f a 4) % 2 ^ 13, a + 4)) (fun _ => True) S.positions
    (fun v j (σ : mldsa.keccak.Stream × alloc.vec.Vec Usize) => nats σ.2.val = v ∧ Gives σ.1 f j)
    (fun r v => nats r.2.val = v) (s, alloc.vec.Vec.with_capacity Usize p.positions) ⟨rfl, hs⟩ ?_ ?_
  · refine Runs.map key ?_
    rintro ⟨s1, v⟩ d hd rfl
    obtain ⟨-, h2, h3⟩ := distinct_good hd (Q := (· < 2 ^ 13)) fun _ _ e => by cases e; exact Nat.mod_lt _ (by norm_num)
    dsimp only at *
    step with Glaze.Argument.deref_mut_spec v as ⟨x, back, e1, e2⟩
    obtain ⟨m, e, hm⟩ := sorted_usize_eq x.val
    simp only [core.slice.Slice.sort_unstable, e, bind_tc_ok]
    refine (spec_ok _).2 ?_
    show nats (back _).val = _
    rw [e2, Slice.from_val, hm, e1, sort_filter h2 fun x hx => (h3 x hx).2]
  · rintro ⟨s, w⟩ v j ⟨rfl, h2⟩ lt
    rw [nats_length] at lt
    dsimp only at *
    unfold argument.draw_positions_loop.body
    rw [if_pos (by scalar_tac)]
    refine Runs.some ?_
    step with shift_one _ 13 h.leaves (by omega) as ⟨i, hi⟩
    step with sample_index_spec s h2 i hi as ⟨x, t, hx, ht⟩
    step with contains_usize' w.deref x as ⟨b, hb⟩
    rw [deref_val, hx] at hb
    split
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by simpa using hb.1 c)], ht⟩
    · rename_i c
      step as ⟨v1, hv1⟩
      exact ⟨_, rfl, by rw [if_pos (by simpa using fun m => c (hb.2 m)), hv1, nats_append, ← hx]; rfl, ht⟩
  · rintro ⟨s, w⟩ v j ⟨rfl, h2⟩ e
    rw [nats_length] at e
    dsimp only at *
    unfold argument.draw_positions_loop.body
    rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩

variable {su S pairs} (h : SetupIs su S pairs)
include h
theorem point_spec (p : Usize) (hp : p.val < 2 ^ 13) : su.shape.point p ⦃ x => Canon x ∧ fp x = point 13 p.val ⦄ := by
  unfold glaze_proof.pcs.Shape.point glaze_proof.pcs.domain_shift glaze_proof.pcs.Shape.exponent
  have big := usize_big
  have hk := h.shape.log_n
  have cap : glaze_proof.pcs.CAP.val = 5 := by simp [glaze_proof.pcs.CAP]
  simp only [bind_assoc]
  step as ⟨g, cg, eg⟩
  step as ⟨f, cf, ef⟩
  step with shift_one _ 13 hk (by omega) as ⟨i, hi⟩
  step with Glaze.root_of_unity_spec i (by rw [hi]; exact ⟨13, rfl⟩) (by omega) as ⟨w, cw, ew⟩
  have mn : core.cmp.Ord.min.trait_default core.cmp.OrdU32 glaze_proof.pcs.CAP su.shape.log_n ⦃ r => r.val = 5 ⦄ := by
    step*
  step with mn as ⟨m, hm⟩
  step with shift_one _ 5 hm (by omega) as ⟨size, hsz⟩
  step with shift_one _ 13 hk (by omega) as ⟨n, hn⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [hsz] at e1
  rw [hsz, hn] at e2
  have v2 : i2.val = 256 := e2
  have : i1.val < 32 := by omega
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  rw [hsz] at e4
  rw [v2] at e3
  step as ⟨i5, e5⟩
  step as ⟨j, ej⟩
  have vj : j.val = i5.val := by rw [ej]; exact usize_cast_u64 _
  step as ⟨f2, c2, e6⟩
  step as ⟨r, cr, er⟩
  refine ⟨cr, ?_⟩
  have a1 : ((glaze_proof.field.GENERATOR.val : ℕ) : F) = 7 := by simp [glaze_proof.field.GENERATOR]
  rw [er, e6, ef, eg, ew, hi, vj, e5, e3, e1, e4, point, a1, show 2 ^ 17 / 2 ^ 13 = 2 ^ (17 - 13) by norm_num,
    show 2 ^ 5 = 32 by norm_num, show 2 ^ (13 - 5) = 256 by norm_num]
theorem solved_spec (i k : Usize) (hi : i.val ≤ S.points) (hk : k.val < S.mixes) : su.solved i k ⦃ r => r.val = i.val * S.columns + S.first k.val ⦄ := by
  unfold argument.Setup.solved
  have big := usize_big
  obtain ⟨-, b1, -, b3, b4, -, -, -, -, -, -, b11, -, -, -⟩ := h.fine.bounds
  have e := (h.shape.at h.fine).2.2
  have l : su.shape.first.val.length = S.rows + 1 + S.mixes := by simpa using congrArg List.length e
  have r := h.p.rows
  have : i.val * S.columns ≤ 6 * 110 := Nat.mul_le_mul (by omega) (by omega)
  have : i.val * su.shape.nu.val ≤ Usize.max := by rw [h.shape.nu]; omega
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  have v4 : i4.val = S.first k.val := by
    rw [h4, nats_at e (by omega), Glaze.Argument.getD_range_map _ _ _ _ (by omega), firstAt, if_neg (by omega), h.fine.first]; omega
  rw [h.shape.nu] at h1
  have := h.fine.first k.val
  step as ⟨i5, h5⟩
  omega
theorem is_solved_spec (i : Usize) (hi : i.val < S.points * S.columns) :
    argument.is_solved su i ⦃ b => b = true ↔ i.val % S.columns ∉ S.sent ⦄ := by
  unfold argument.is_solved argument.is_solved_loop
  obtain ⟨-, b1, -, b3, b4, -, -, -, -, -, -, b11, -, -, -⟩ := h.fine.bounds
  have c0 : 0 < S.columns := by omega
  have q : i.val / S.columns ≤ S.points := Nat.div_le_of_le_mul (by rw [mul_comm]; omega)
  refine index_loop _ (fun n (b : Bool) => b = true ↔ ∃ k < n, i.val % S.columns = S.first k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' b hk e hb
    rw [h.p.mixes] at hk
    simp only [argument.is_solved_loop.body, e, bind_tc_ok]
    have := h.shape.nu
    step as ⟨a, ha⟩
    rw [this] at ha
    step with solved_spec h a k (by omega) hk as ⟨x, hx⟩
    refine ⟨_, rfl, ?_⟩
    have := Nat.div_add_mod' i.val S.columns
    rw [Bool.or_eq_true, hb, decide_eq_true_iff, UScalar.eq_equiv, hx, ha, Nat.exists_lt_succ_right]
    exact or_congr_right (by omega)
  · intro it it' b e hb
    simp only [argument.is_solved_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨b, rfl, ?_⟩
    rw [hb, h.p.mixes, Sizes.sent, List.mem_filter, List.mem_range]
    simp [Nat.mod_lt _ c0]

end Refine.GlazeLasting.Argue.Tossed
