import Refine.GlazeJoined.Proof.Arg.Solved
import Refine.GlazeJoined.Proof.Arg.Open
import Refine.GlazeJoined.Proof.Soft
import Refine.GlazeJoined.Proof.Wanted
/-! # The verifier after the combinations -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (Holds.deref Rows.deref deref_mut_spec taggedF taggedN)
attribute [local irreducible] Glaze.Runs

theorem works_at {p S} (h : SizesAre p S) : (∃ a, p.work.index_usize 0#usize = ok a ∧ a.val = 8) ∧ ∃ a, p.work.index_usize 1#usize = ok a ∧ a.val = 14 := by
  have w := h.work
  obtain ⟨x, y, q⟩ : ∃ x y, p.work.val = [x, y] := List.length_eq_two.1 (by simp)
  simp only [q, nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at w
  constructor
  · obtain ⟨a, e, ha⟩ := spec_imp_exists (Array.index_usize_spec p.work 0#usize (by simp))
    exact ⟨a, e, by simpa [ha, q] using w.1⟩
  · obtain ⟨a, e, ha⟩ := spec_imp_exists (Array.index_usize_spec p.work 1#usize (by simp))
    exact ⟨a, e, by simpa [ha, q] using w.2⟩
theorem cast32_small {x : U64} (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem padded_used {n : ℕ} {v : List Digest} {x : List Bytes} (h : List.Forall₂ Padded v x) (l : ∀ y ∈ x, y.length = n) : v.map (used n) = x := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, Padded.used' ⟨a, l _ List.mem_cons_self⟩, ih fun y m => l y (List.mem_cons_of_mem _ m)]

/-- The steps up to the values at the points: the points, the values, the masked values, the transcript and the place after them. -/
def checkFront (H : Glaze.Hash) (S : Sizes) (pairs : List (ℕ × ℕ)) (off : ℕ → F) (laws : List Law) (l : String) (T B : Bytes) (s : Option ℕ) :
    Option (Option (List F × List F × List F × Bytes × Option ℕ)) :=
  let q := softs S.mixes (readF B S.degree) s
  let n := readN B 32 q.2
  let T := T ++ q.1.flatMap (taggedF "polynomial")
  if ¬ Works (counted H l T "glaze-joined/points" n.1) 8 then some none else (points S (counted H l T "glaze-joined/points" n.1)).map fun e =>
    let sent := readF B (S.points * (S.columns - S.mixes)) n.2
    let m := readF B (S.points * S.layers * S.positions) sent.2
    let v := solved S pairs off q.1 e laws sent.1
    some (e, v, m.1, T ++ taggedN "counter" n.1 ++ taggedF "values" v ++ taggedF "masked values" m.1, m.2)
def checkRest (S : Sizes) (ctx root : Bytes) (test : List F) (l : String) (B : Bytes) :
    Option (List F × List F × List F × Bytes × Option ℕ) → Option (Option (ℕ × Option ℕ))
  | none => some none
  | some (e, v, m, T, s) =>
    let n := readN B 32 s
    if ¬ Works (counted cshake l T "glaze-joined/positions" n.1) 14 then some none else
    positions S (counted cshake l T "glaze-joined/positions" n.1) >>= fun P => (testChallenge cshake S ctx root).map fun γ =>
      let o := readF B (S.positions * (S.layers * 17)) n.2; let d := softs (wanted P).length (readB B S.hash) o.2
      if (List.range 14).foldlM (fun s _ => Glaze.Argument.climb (treeNode cshake S) s.1 s.2)
        (P.zipIdx.map (fun (p, n) => (p, Opening.leafAt S ctx γ e test v m o.1 n p)), d.1) = some ([(0, root)], []) then some (d.1.length, d.2) else none
theorem check_eq (S ctx pairs root test off laws l T B s) : check cshake S ctx pairs root test off laws l T B s =
    checkFront cshake S pairs off laws l T B s >>= checkRest S ctx root test l B := by
  unfold check checkFront
  show (if ¬ Works (counted cshake l (T ++ (softs S.mixes (readF B S.degree) s).1.flatMap (taggedF "polynomial")) "glaze-joined/points"
    (readN B 32 (softs S.mixes (readF B S.degree) s).2).1) 8 then _ else points S (counted cshake l (T ++ (softs S.mixes (readF B S.degree) s).1.flatMap
      (taggedF "polynomial")) "glaze-joined/points" (readN B 32 (softs S.mixes (readF B S.degree) s).2).1) >>= _) = _
  dsimp only
  split
  · rfl
  · generalize points S _ = o
    cases o with
    | none => rfl
    | some e =>
      refine if_congr Iff.rfl rfl (bind_congr fun P => ?_)
      cases testChallenge cshake S ctx root <;> rfl

variable (w64 : Words64) {su S pairs} (h : SetupIs su S pairs) {B : Bytes} (hB : B.length < 2 ^ 32)
include w64 h hB
theorem check_back_spec (c : Slice U8) (hc : c.length ≤ 136) (root : Digest) (x : Bytes) (hr : Padded root x ∧ x.length = S.hash) (test : Slice Fp)
    (V : List F) (hv : Holds test.val V ∧ V.length = S.tests * S.span) (gamma : Slice Fps) (γ) (hγ : Rows gamma.val γ)
    (sγ : Glaze.Argument.Sized γ S.tests S.lines) (cl : argument.Claimed) (e v m : List F) (he : Holds cl.points.val e)
    (pe : e.length = S.points ∧ e.Nodup ∧ ∀ x ∈ e, 2 ^ 20 ≤ x.val) (h1 : Holds cl.v.val v) (h2 : Holds cl.masked.val m) (long : Opening.Long S v m)
    (pos : Slice Usize) (P) (eP : nats pos.val = P) (hp : P.length = S.positions ∧ P.Pairwise (· < ·) ∧ ∀ p ∈ P, p < 2 ^ 14) {s}
    (r : glaze_proof.pack.Reader) (hat : At B r s) :
    let o := readF B (S.positions * (S.layers * 17)) s; let n := softs (wanted P).length (readB B S.hash) o.2
    argument.check_back su c root test gamma cl pos r ⦃ y r' => At B r' n.2 ∧ y.map (·.val) =
      if (List.range 14).foldlM (fun s _ => Glaze.Argument.climb (treeNode cshake S) s.1 s.2)
        (P.zipIdx.map (fun (p, n) => (p, Opening.leafAt S (bytes c.val) γ e V v m o.1 n p)), n.1) = some ([(0, x)], []) then some n.1.length else none ⦄ := by
  intro o n
  unfold argument.check_back glaze_proof.pcs.Shape.column_len
  have big := usize_big
  obtain ⟨b0, -, b2, -, -, b5, -⟩ := h.fine.bounds
  have e1 := h.shape.beta
  have e2 := h.shape.mu
  have e3 := h.p.positions
  have e4 := h.p.hash
  have lp : pos.val.length = S.positions := by rw [← hp.1, ← eP, nats_length]
  simp only [bind_assoc]
  have : su.shape.beta.val * su.shape.mu.val ≤ Usize.max := by rw [e2]; omega
  step as ⟨i, hi⟩
  rw [e1, e2] at hi
  have : su.p.positions.val * i.val ≤ 26 * 51 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i1, hi1⟩
  rw [e3, hi] at hi1
  step with soft_fps w64 hB r hat i1 as ⟨cols, r1, c1, c2, c3⟩
  rw [hi1] at c1 c2 c3
  step with nodes_needed_spec pos ⟨by simp only [Slice.length]; omega, eP ▸ hp.2.1, fun p m => hp.2.2 _ (eP ▸ Glaze.Argument.mem_nats.1 m)⟩ _ h.p.leaves as ⟨i2, hi2⟩
  step with soft_digests w64 hB r1 c3 i2 su.p.digest (by omega) as ⟨nodes, r2, d1, d2, d3, d4⟩
  rw [hi2, eP, e4] at d1 d3 d4
  have full : ∀ v : Fps, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Fp) v () ⦃ r => r.val = v.val ⦄ := fun _ => (spec_ok _).2 rfl
  step with full cl.v as ⟨v', hv'⟩
  step with full cl.masked as ⟨m', hm'⟩
  step as ⟨s1, hs1⟩
  step with hashers_spec h.fine h.p c hc as ⟨hh, hhh⟩
  step with Opening.pcs_check_spec h v m long ⟨root, test, v', m', cols.deref, s1, nodes.deref⟩ x V o.1 n.1 (Padded.used' hr) hv.1 hv.2
    (by simpa [hv'] using h1) (by simpa [hm'] using h2) (Holds.deref c1) (c1.length.symm.trans c2) (by rw [hs1]; rfl) ((congrArg _ (deref_val nodes)).trans (padded_used d1 d3)) gamma γ hγ sγ
    cl.points.deref e (Holds.deref he) pe pos P eP hp hh _ hhh as ⟨y, hy⟩
  cases y with
  | none =>
    simp only [branch_none, from_residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨d4, by rw [if_neg (by rw [← hy]; simp)]; rfl⟩
  | some y =>
    refine try_some ((spec_ok _).2 ⟨d4, ?_⟩)
    rw [if_pos (hy.1 rfl), ← d1.length_eq]; simp
theorem check_front_runs (offsets : Slice Fp) (off : ℕ → F) (ho : Holds offsets.val ((List.range (17 * S.rows)).map off)) (sums : Slice argument.Sum)
    (laws : List Law) (hs : SumsAre sums.val laws S pairs) {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) {s}
    (r : glaze_proof.pack.Reader) (hat : At B r s) :
    Runs (argument.check_front su offsets sums t r) (checkFront cshake S pairs off laws l T B s) fun r y => match y with
      | none => r.1 = none
      | some (e, v, m, T, s) => ∃ c, r.1 = some c ∧ Holds c.points.val e ∧ (e.length = S.points ∧ e.Nodup ∧ ∀ x ∈ e, 2 ^ 20 ≤ x.val) ∧ Holds c.v.val v ∧
        Holds c.masked.val m ∧ Opening.Long S v m ∧ After r.2.1.x l T ∧ At B r.2.2 s := by
  unfold argument.check_front checkFront
  have big := usize_big
  obtain ⟨-, b1, b2, b3, b4, b5, -, -, -, -, -, b11, -⟩ := h.fine.bounds
  obtain ⟨a, ea, ha⟩ := (works_at h.p).1
  have e1 := h.p.mixes
  have e2 := h.p.points
  have e3 := h.shape.nu
  have e4 := h.shape.beta
  have e5 := h.p.positions
  refine Runs.step (spec_mono (degree_spec h.fine h.p) fun i hi => ?_)
  refine Runs.step (spec_mono (soft_rows w64 hB r hat _ i) ?_)
  rintro ⟨sent, r1⟩ ⟨q1, q2, q3⟩
  rw [e1, hi] at q1 q2 q3
  refine Runs.step (spec_mono (absorb_polys_spec t ht _ _ (Rows.deref q1)) fun t1 ht1 => ?_)
  refine Runs.step (spec_mono (soft_bits w64 hB r1 q3 32#u32 (by simp)) ?_)
  rintro ⟨i1, r2⟩ ⟨n1, n2, n3⟩
  change i1.val = (readN B 32 _).1 at n1
  change At B r2 (readN B 32 _).2 at n3
  simp only [uncurry_apply_pair, lift, bind_tc_ok, ea]
  refine Runs.step (spec_mono (work_digest_spec t1 ht1) fun d hd => ?_)
  have wk := worked_spec argument.POINTS "glaze-joined/points" (by unfold argument.POINTS; decide) a (by omega) d (UScalar.cast .U32 i1)
  rw [hd, cast32_small n2, n1, ha] at wk
  refine Runs.step (spec_mono wk fun o ho' => ?_)
  unfold counted
  split at ho'
  swap
  · rename_i c
    simp only [ho', if_pos c, branch_none, from_residual_eq, bind_tc_ok]
    exact Runs.ok rfl
  rename_i c
  obtain ⟨z, rfl, g⟩ := ho'
  rw [if_neg (not_not.2 c), branch_some, bind_tc_ok]
  refine Runs.map (draw_points_runs h.fine h.p z g) ?_
  rintro ⟨pts, _⟩ e he hp
  have pe := points_good he
  dsimp only at hp ⊢
  step as ⟨i3, h3⟩
  have : su.p.points.val * i3.val ≤ 6 * 101 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i4, h4⟩
  rw [e2, h3, e3, e1] at h4
  step with soft_fps w64 hB r2 n3 i4 as ⟨v, r3, v1, v2, v3⟩
  rw [h4] at v1 v2 v3
  step with with_gaps_spec h v.deref _ (Holds.deref v1) (v1.length.symm.trans v2) (fixedAt S pairs off laws _ e _) as ⟨g1, hg1⟩
  have : su.p.points.val * su.shape.beta.val ≤ 6 * 3 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i5, h5⟩
  have : i5.val * su.p.positions.val ≤ 18 * 26 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i6, h6⟩
  rw [h5, e2, e4, e5] at h6
  step with soft_fps w64 hB r3 v3 i6 as ⟨m, r4, m1, m2, m3⟩
  rw [h6] at m1 m2 m3
  step with with_constants_spec h sent.deref _ (Rows.deref q1) q2 sums laws hs as ⟨w, w1, w2⟩
  have e5 := (spec_ok _).1 (deref_mut_spec g1)
  generalize g1.deref_mut = pr at e5 ⊢
  obtain ⟨s5, back⟩ := pr
  obtain ⟨b1', b2'⟩ := e5
  rw [uncurry_apply_pair]
  step with solve_spec h offsets off ho sums laws hs w.deref _ (by simpa using w1) (by simpa using w2) pts.deref e (Holds.deref hp) pe s5 _ (b1' ▸ hg1) as ⟨y, hy⟩
  have hy' : Holds (back y).val _ := b2' y ▸ hy
  step with absorb_values_spec t1 ht1 _ _ m.deref _ _ (Holds.deref hy') (Holds.deref m1) as ⟨t2, ht2⟩
  rw [cast32_small n2, n1] at ht2
  exact ⟨_, rfl, hp, pe.1, pe.2.1, pe.2.2, hy', m1, ⟨by simp [solved, List.length_flatMap], m1.length.symm.trans m2⟩, ht2, m3⟩
theorem check_runs' (c : Slice U8) (hc : c.length ≤ 136) (root : Digest) (x : Bytes)
    (hr : Padded root x ∧ x.length = S.hash) (test offsets : Slice Fp) (V : List F) (hv : Holds test.val V ∧ V.length = S.tests * S.span)
    (off : ℕ → F) (ho : Holds offsets.val ((List.range (17 * S.rows)).map off)) (sums : Slice argument.Sum) (laws : List Law)
    (hs : SumsAre sums.val laws S pairs) {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) {s}
    (r : glaze_proof.pack.Reader) (hat : At B r s) :
    Runs (argument.check su c root test offsets sums t r) (check cshake S (bytes c.val) pairs x V off laws l T B s) fun r y =>
      r.1.map (·.val) = y.map (·.1) ∧ ∀ z ∈ y, At B r.2 z.2 ∧ z.1 ≤ S.mostNodes := by
  rw [check_eq]
  unfold argument.check
  obtain ⟨a, ea, ha⟩ := (works_at h.p).2
  refine Runs.bind (check_front_runs w64 h hB offsets off ho sums laws hs t ht r hat) ?_
  rintro ⟨o, t1, r1⟩ (_ | ⟨e, v, m, T1, s1⟩) - g
  · obtain rfl : o = none := g
    simp only [uncurry_apply_pair, branch_none, from_residual_eq, bind_tc_ok, checkRest]
    exact Runs.ok ⟨rfl, nofun⟩
  obtain ⟨cl, rfl, g1, g2, g3, g4, g5, g6, g7⟩ := g
  simp only [uncurry_apply_pair, branch_some, bind_tc_ok, checkRest]
  refine Runs.step (spec_mono (soft_bits w64 hB r1 g7 32#u32 (by simp)) ?_)
  rintro ⟨i1, r2⟩ ⟨n1, n2, n3⟩
  change i1.val = (readN B 32 _).1 at n1
  change At B r2 (readN B 32 _).2 at n3
  simp only [uncurry_apply_pair, lift, bind_tc_ok, ea]
  refine Runs.step (spec_mono (work_digest_spec t1 g6) fun d hd => ?_)
  have wk := worked_spec argument.POSITIONS "glaze-joined/positions" (by unfold argument.POSITIONS; decide) a (by omega) d (UScalar.cast .U32 i1)
  rw [hd, cast32_small n2, n1, ha] at wk
  refine Runs.step (spec_mono wk fun o ho' => ?_)
  unfold counted
  split at ho'
  swap
  · rename_i c
    simp only [ho', if_pos c, branch_none, from_residual_eq, bind_tc_ok]
    exact Runs.ok ⟨rfl, nofun⟩
  rename_i k
  obtain ⟨z, rfl, g⟩ := ho'
  rw [if_neg (not_not.2 k), branch_some, bind_tc_ok]
  refine Runs.bind (draw_positions_runs h.fine h.p z g) ?_
  rintro ⟨pos, _⟩ P hP eP
  have pP := positions_good hP
  refine Runs.map (test_challenge_runs h c hc root x hr) fun γ' γ hγ rγ => ?_
  refine spec_mono (check_back_spec w64 h hB c hc root x hr test V hv γ'.deref γ (Rows.deref rγ) (Glaze.Argument.matrix_sized hγ) cl e v m g1 g2 g3 g4 g5
    pos.deref P ((congrArg nats (deref_val pos)).trans eP) pP r2 n3) ?_
  rintro ⟨y, r3⟩ ⟨k1, k2⟩
  dsimp only at k1 k2 ⊢
  rw [k2]
  split
  · exact ⟨rfl, by rintro _ ⟨⟩; exact ⟨k1, by rw [softs_length]; exact wanted_le S h.fine P pP⟩⟩
  · exact ⟨rfl, nofun⟩

end Refine.GlazeJoined
