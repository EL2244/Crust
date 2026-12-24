import Refine.GlazeSamples.Proof.Values.Leaf
import Refine.GlazeSamples.Proof.Values.Spell
/-! # The loops of the witness -/
noncomputable section
namespace Refine.GlazeSamples.Score.Val
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (F fp fourOf ip Canon roundedUp)
open GlazeJoined (Words adjoined residues low high)
open GlazeJoined.Prover hiding equal_spec
open GlazeLasting.Relation (leafOf LeafOk)
open MoulinUnaided.Wire (Holding)
open _root_.Refine.MoulinUnaided (Word fp_add fp_sub fp_mul fp_reduce fp_centred fp_zero secret_new secret_deref)
open Rust.Scalar

theorem wraps : (∀ T i (v : T), zeroize.Zeroizing.new i v = ok ⟨v⟩) ∧ (∀ T i (v : zeroize.Zeroizing T), zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i v = ok v.val) ∧
    (∀ T i (v : zeroize.Zeroizing T), zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i v = ok (v.val, fun y => ⟨y⟩)) ∧
    (∀ T i (v : T), moulin_core.secret.Secret.new i v = ok v) ∧ (∀ T i (v : T), moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref i v = ok v) ∧
    (∀ T i (v : T), moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut i v = ok (v, fun y => y)) ∧ ∀ T (v : T), core.hint.black_box v = ok v :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
abbrev Zs (n : Usize) := zeroize.Zeroizing (Std.Array I64 n)
def Within (l : List ℤ) : Prop := ∀ v ∈ l, -2 ^ 13 ≤ v ∧ v < 2 ^ 13
/-- What entry i takes off the two norms. -/
def offA (X : List ℤ) (k : ℕ) : ℤ := ∑ i ∈ range k, if i < 257 then X[i]! ^ 2 else 0
def offK (X : List ℤ) (k : ℕ) : ℤ := ∑ i ∈ range k, if i < 257 then 0 else if i = 257 then X[i]! ^ 2 else 2 * X[i]! ^ 2
theorem offA_eq (a k : List ℤ) (ha : a.length = 257) (hk : k.length = 128) : offA (a ++ k) 385 = Glaze.sq a ∧ offK (a ++ k) 385 = 2 * Glaze.sq k - k[0]! ^ 2 := by
  have g1 (i : ℕ) (h : i < 257) : (a ++ k)[i]! = a[i]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (ha ▸ h)]
  have g2 (i : ℕ) : (a ++ k)[257 + i]! = k[i]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right, ha]
  rw [offA, offK, show 385 = 257 + 128 from rfl, sum_range_add, sum_range_add, sq_sum, sq_sum, ha, hk,
    sum_congr rfl fun i h => if_pos (mem_range.1 h), sum_congr rfl fun i h => if_pos (mem_range.1 h), sum_congr rfl fun i h => by rw [g1 i (mem_range.1 h)],
    sum_congr rfl fun i _ => if_neg (show ¬ 257 + i < 257 by omega), sum_congr rfl fun i _ => if_neg (show ¬ 257 + i < 257 by omega),
    show 128 = 127 + 1 from rfl, sum_range_succ' _ 127, sum_range_succ' _ 127, sum_range_succ' _ 127,
    sum_congr rfl fun i _ => if_neg (show ¬ 257 + (i + 1) = 257 by omega)]
  simp only [g2, sum_const_zero, if_true, add_zero, zero_add, ← mul_sum, true_and, show (a ++ k)[257]! = k[0]! from g2 0]; ring
theorem entries_loop (n : Usize) (hn : n.val = 385) (kappa : Std.Array I32 128#usize) (a : Std.Array I32 257#usize) (x : alloc.vec.Vec I32) (hx : x.val.length = 391)
    (off : U64) (left : Zs 3#usize) (l0 l1 l2 : ℤ) (hl : ints left.val.val = [l0, l1, l2]) (b : |l0| ≤ 2 ^ 40 ∧ |l1| ≤ 2 ^ 40) :
    relation.values.witness_loop0 ⟨0#usize, n⟩ kappa a x off left ⦃ (x' : alloc.vec.Vec I32) (o : U64) (l : Zs 3#usize) =>
      x'.val = a.val ++ kappa.val ++ x.val.drop 385 ∧ (o.val = 0 ↔ off.val = 0 ∧ Within (ints (a.val ++ kappa.val))) ∧ (Within (ints (a.val ++ kappa.val)) →
        ints l.val.val = [l0 - offA (ints (a.val ++ kappa.val)) 385, l1 - offK (ints (a.val ++ kappa.val)) 385, l2]) ⦄ := by
  have D := dim
  obtain ⟨Y, eY⟩ : ∃ Y, Y = a.val ++ kappa.val := ⟨_, rfl⟩
  have lY : Y.length = 385 := by simp [eY]
  rw [← eY]
  unfold relation.values.witness_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec I32 × U64 × Zs 3#usize) => s.1.val = Y.take k ++ x.val.drop k ∧ (s.2.1.val = 0 ↔ off.val = 0 ∧ Within ((ints Y).take k)) ∧
    (Within (ints Y) → ints s.2.2.val.val = [l0 - offA (ints Y) k, l1 - offK (ints Y) k, l2] ∧ 0 ≤ offA (ints Y) k ∧ offA (ints Y) k ≤ k * 2 ^ 27 ∧
      0 ≤ offK (ints Y) k ∧ offK (ints Y) k ≤ k * 2 ^ 27)) _ _ _ _ (by simp) (by simp [Within, offA, offK, hl]) ?_ ?_
  · rintro i it it' ⟨x1, o, ⟨l⟩⟩ hi e ⟨h1, h2, h3⟩
    rw [hn] at hi
    dsimp only at h1 h2 h3
    have l1' : x1.val.length = 391 := by rw [h1]; simp; omega
    simp only [relation.values.witness_loop0.body, e, wraps, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Pₘ := fun y => y = Y[i.val]) ?_ fun y ey => ?_
    · split <;> rename_i c
      · have c : i.val < 257 := D ▸ c
        step as ⟨y, ey⟩
        rw [ey]; simp only [eY]; rw [List.getElem_append_left]
      · have c : ¬ i.val < 257 := D ▸ c
        step as ⟨j, ej⟩
        step as ⟨y, ey⟩
        rw [ey]; simp only [eY]; rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega
    step as ⟨u, back, eu, eb⟩
    subst eb
    step as ⟨z, ez⟩
    have zy : z = y := by rw [ez]; simp
    subst zy
    rw [shl_lit 13#i32 8192#i64 (by simp) (by simp) (by simp), bind_tc_ok]
    have c64 := cast64 z; have bz := bnd32 z
    step as ⟨v, ev⟩
    obtain ⟨p0, p1, p2, ep⟩ := List.length_eq_three.1 l.property
    have side : (UScalar.cast_fromBool .Usize (decide (i ≥ relation.values.DIM))).val = if i.val < 257 then 0 else 1 := by
      by_cases c : i.val < 257
      · rw [decide_eq_false (p := i ≥ relation.values.DIM) (show ¬ relation.values.DIM.val ≤ i.val by omega), if_pos c]; rfl
      · rw [decide_eq_true (p := i ≥ relation.values.DIM) (show relation.values.DIM.val ≤ i.val by omega), if_neg c]; simp
    have twice : (IScalar.cast_fromBool .I64 (decide (i > relation.values.DIM))).val = if 257 < i.val then 1 else 0 := by
      by_cases c : 257 < i.val
      · rw [decide_eq_true (p := i > relation.values.DIM) (show relation.values.DIM.val < i.val by omega), if_pos c]; rfl
      · rw [decide_eq_false (p := i > relation.values.DIM) (show ¬ relation.values.DIM.val < i.val by omega), if_neg c]; rfl
    generalize UScalar.cast_fromBool .Usize _ = sd at side ⊢
    generalize IScalar.cast_fromBool .I64 _ = tw at twice ⊢
    have : sd.val < 2 := by rw [side]; split <;> omega
    have : 0 ≤ tw.val ∧ tw.val ≤ 1 := by rw [twice]; split <;> omega
    step as ⟨c, ec⟩
    step as ⟨f, ef⟩
    step as ⟨l', el⟩
    have gy : (ints Y)[i.val]! = z.val := by rw [ints_get _ _ (by omega), ey]
    have t : (ints Y).take (i.val + 1) = (ints Y).take i.val ++ [z.val] := by rw [take_succ' _ _ (by simp [ints]; omega), ey]; simp [ints]
    refine ⟨_, rfl, ?_, ?_, fun g => ?_⟩
    · dsimp only
      rw [alloc.vec.Vec.set_val_eq, h1, List.set_append_right _ _ (by simp), List.drop_eq_getElem_cons (by omega), show _ - _ = 0 by simp; omega, List.set_cons_zero,
        take_succ' _ _ (by omega), ey, List.append_assoc]; rfl
    · rw [or_zero, h2, window z 13 (by omega) (by rw [add64 _ _ (by rw [abs_lt]; simp; omega), c64]; rfl) ev, t]
      simp only [Within, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, and_assoc]; tauto
    · obtain ⟨q, q1, q2, q3, q4⟩ := h3 g
      have r := g _ (ey ▸ mem_ints Y i.val (by omega))
      have s : 0 ≤ z.val * z.val ∧ z.val * z.val ≤ 2 ^ 26 := ⟨mul_self_nonneg _, by nlinarith⟩
      have m := mul64 (IScalar.cast .I64 z) (IScalar.cast .I64 z) (by rw [c64, abs_lt]; omega)
      rw [c64] at m
      have b0 := abs_le.1 b.1; have b1 := abs_le.1 b.2
      have sa : offA (ints Y) (i.val + 1) = offA (ints Y) i.val + if i.val < 257 then z.val * z.val else 0 := by rw [offA, sum_range_succ, gy, pow_two]; rfl
      have sk : offK (ints Y) (i.val + 1) = offK (ints Y) i.val + if i.val < 257 then 0 else if i.val = 257 then z.val * z.val else 2 * (z.val * z.val) := by
        rw [offK, sum_range_succ, gy, pow_two]; rfl
      rw [sa, sk]
      generalize offA _ _ = α at q q1 q2 ⊢
      generalize offK _ _ = κ at q q3 q4 ⊢
      simp only [ints, ep, List.map_cons, List.map_nil, List.cons.injEq, and_true] at q
      have m2 := mul64 (core.num.I64.wrapping_mul (IScalar.cast .I64 z) (IScalar.cast .I64 z)) f (by rw [m, ef, twice, abs_lt]; split <;> omega)
      rw [m, ef, twice] at m2
      generalize z.val * z.val = y at s m2 ⊢
      generalize core.num.I64.wrapping_mul _ f = t at m2 el
      have d := sub64 c t
      by_cases c1 : i.val < 257
      · rw [if_pos c1] at side; rw [if_neg (by omega)] at m2
        have vc : c = p0 := by rw [ec]; simp [side, ep]
        have d := d (by rw [vc, abs_lt]; omega)
        simp only [el, Array.set_val_eq, side, ep, List.set_cons_zero, ints, List.map_cons, List.map_nil, d, if_pos c1, List.cons.injEq, and_true]
        subst vc; omega
      · rw [if_neg c1] at side
        have vc : c = p1 := by rw [ec]; simp [side, ep]
        have d := d (by rw [vc, abs_lt]; split at m2 <;> omega)
        simp only [el, Array.set_val_eq, side, ep, List.set_cons_succ, List.set_cons_zero, ints, List.map_cons, List.map_nil, d, if_neg c1, List.cons.injEq, and_true]
        subst vc; split at m2 <;> split <;> omega
  · rintro it it' ⟨x1, o, l⟩ e ⟨h1, h2, h3⟩
    simp only [relation.values.witness_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [hn, List.take_of_length_le (by simp [ints, lY])] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, fun g => (hn ▸ h3 g).1⟩
theorem wide_loop (kappa : Std.Array I32 128#usize) (off : U64) (w : Zs 128#usize) : relation.values.witness_loop1 ⟨0#usize, 128#usize⟩ kappa off w ⦃ r =>
    ints r.val.val = if off.val = 0 then ints kappa.val else .replicate 128 0 ⦄ := by
  unfold relation.values.witness_loop1
  refine index_loop _ (fun k (s : Zs 128#usize) => ∀ t < k, s.val.val[t]!.val = if off.val = 0 then (ints kappa.val)[t]! else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨s⟩ hi e h
    have hi : i.val < 128 := hi
    simp only [relation.values.witness_loop1.body, e, core.num.U64.wrapping_neg, wraps, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, ey⟩
    step as ⟨m, em⟩
    step as ⟨a, ea⟩
    have vm : m.val = if ¬ off.val = 0 then -1 else 0 := by
      rw [em, shr_sign _ rfl]
      refine if_congr ?_ rfl rfl
      rw [neg_msb]
      show (off.bv ||| -off.bv).msb = true ↔ ¬ off.bv.toNat = 0
      have := off.bv.isLt
      rw [BitVec.msb_or, Bool.or_eq_true]
      simp only [BitVec.msb_eq_decide, decide_eq_true_eq, BitVec.toNat_neg, UScalarTy.numBits] at this ⊢; omega
    refine ⟨_, rfl, fun t ht => ?_⟩
    have ls : s.val.length = 128 := s.property
    dsimp only at h ⊢
    rw [ea, Array.set_val_eq, List.getElem!_eq_getElem?_getD]
    by_cases c : t = i.val
    · rw [c, List.getElem?_set_self (by omega), Option.getD_some, (sign_and (not_sign vm) _).2, cast64, ints_get _ _ (by simpa using hi), ey]; simp
    · rw [List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD]; exact h t (by omega)
  · intro it it' s e h
    simp only [relation.values.witness_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by split <;> simp [ints]) fun t h1 h2 => ?_⟩
    have ht : t < 128 := by simpa [ints] using h1
    have := h t ht
    rw [getElem!_pos _ _ (by simpa using ht)] at this
    simp only [ints, List.getElem_map, this]
    split <;> simp [-List.reduceReplicate, ht]
/-- The roots so far and what is left of the three numbers. -/
def turn (s : List ℤ × List ℤ) (k : ℕ) : List ℤ × List ℤ := let j := [0, 0, 1, 1, 1, 2][k]!; let v := s.2[j]!; (s.1 ++ [v.sqrt], s.2.set j (v - v.sqrt ^ 2))
def turns (L : List ℤ) (k : ℕ) : List ℤ × List ℤ := (List.range k).foldl turn ([], L)
theorem turns_six (a b c : ℤ) : turns [a, b, c] 6 = ((roots 2 a).1 ++ (roots 3 b).1 ++ (roots 1 c).1, [(roots 2 a).2, (roots 3 b).2, (roots 1 c).2]) := rfl
theorem roots_loop (w : alloc.vec.Vec U64) (x : alloc.vec.Vec I32) (left : Zs 3#usize) (A R : List F) (hw : Holding w.val (A ++ R)) (ha : A.length = 460) (hr : 6 ≤ R.length)
    (hx : x.val.length = 391) : relation.values.witness_loop2 ⟨0#usize, 6#usize⟩ w x left ⦃ (w' : alloc.vec.Vec U64) (x' : alloc.vec.Vec I32) (l : Zs 3#usize) =>
      ints l.val.val = (turns (ints left.val.val) 6).2 ∧ ∃ G : List ℤ, G.length = 6 ∧ Holding w'.val (A ++ residues G ++ R.drop 6) ∧ ints x'.val = (ints x.val).take 385 ++ G ∧
        ((∀ v ∈ ints left.val.val, v < 2 ^ 60) → G = (turns (ints left.val.val) 6).1) ⦄ := by
  have D := dim
  have RO : relation.values.at.ROOTS.val = 460 := by simp [relation.values.at.ROOTS]
  have big := usize_big
  unfold relation.values.witness_loop2
  refine index_loop _ (fun k (s : alloc.vec.Vec U64 × alloc.vec.Vec I32 × Zs 3#usize) => ints s.2.2.val.val = (turns (ints left.val.val) k).2 ∧ ∃ G : List ℤ, G.length = k ∧
    Holding s.1.val (A ++ residues G ++ R.drop k) ∧ ints s.2.1.val = (ints x.val).take 385 ++ G ++ (ints x.val).drop (385 + k) ∧
    ((∀ v ∈ ints left.val.val, v < 2 ^ 60) → G = (turns (ints left.val.val) k).1 ∧ ∀ v ∈ ints s.2.2.val.val, v < 2 ^ 60)) _ _ _ _ (by simp)
    ⟨rfl, [], rfl, by simpa [residues] using hw, by simp, fun g => ⟨rfl, g⟩⟩ ?_ ?_
  · rintro i it it' ⟨w1, x1, ⟨l⟩⟩ hi e ⟨h1, G, lG, h2, h3, h4⟩
    have hi : i.val < 6 := hi
    dsimp only at h1 h2 h3 h4
    have lw := held_len h2
    have lx := congrArg List.length h3
    simp only [List.length_append, List.length_drop, List.length_take, residues, ints, List.length_map] at lw lx
    simp only [relation.values.witness_loop2.body, e, wraps, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, ej⟩
    have vj : j.val = [0, 0, 1, 1, 1, 2][i.val]! ∧ j.val < 3 := by
      have cs : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
      rcases cs with k | k | k | k | k | k <;> simp [k] at ej <;> simp [k, ej]
    step as ⟨v, back, ev, eb⟩
    step with root_spec v as ⟨r, v', er, ev'⟩
    step as ⟨p, ep⟩
    step as ⟨q, eq⟩
    step as ⟨u, back1, eu, eb1⟩
    subst eb eb1
    step as ⟨p', ep'⟩
    step as ⟨q', eq'⟩
    step as ⟨z, ez⟩
    have zr : z = IScalar.cast .I32 r := by rw [ez]; simp [show q'.val = q.val by omega]
    step with cast_res z as ⟨f, hf⟩
    step as ⟨t, et⟩
    step as ⟨u', back2, eu', eb2⟩
    subst eb2
    have gv : (turns (ints left.val.val) i.val).2[j.val]! = v.val := by rw [← h1, ints_get _ _ (by simpa using vj.2), ev]
    have tn : turns (ints left.val.val) (i.val + 1) = ((turns (ints left.val.val) i.val).1 ++ [r.val], (turns (ints left.val.val) i.val).2.set j.val v'.val) := by
      rw [turns, List.range_succ, List.foldl_append, ← turns]; simp only [List.foldl_cons, List.foldl_nil, turn, ← vj.1, gv, er, ev']
    have nl : ints (l.set j v').val = (ints l.val).set j.val v'.val := by simp [ints, List.map_set]
    refine ⟨_, rfl, by dsimp only; rw [tn, nl, h1], G ++ [z.val], by simp [lG], ?_, ?_, fun g => ?_⟩
    · have := held_set h2 t.val hf
      rw [List.set_append_right _ _ (by simp [residues]; omega), List.drop_eq_getElem_cons (by omega), show _ - _ = 0 by simp [residues]; omega, List.set_cons_zero] at this
      simpa [residues] using this
    · dsimp only
      rw [alloc.vec.Vec.set_val_eq, ints, List.map_set, ← ints, h3, List.set_append_right _ _ (by simp [ints]; omega), List.drop_eq_getElem_cons (by simp [ints]; omega),
        show _ - _ = 0 by simp [ints]; omega, List.set_cons_zero, zr]; simp [add_assoc]
    · obtain ⟨g1, g2⟩ := h4 g
      have bv := g2 _ (ev ▸ mem_ints l.val j.val (by simpa using vj.2))
      have r0 : 0 ≤ r.val ∧ r.val < 2 ^ 30 := by rw [er]; exact ⟨Int.sqrt_nonneg _, by show ((Nat.sqrt _ : ℕ) : ℤ) < _; norm_cast; rw [Nat.sqrt_lt']; omega⟩
      refine ⟨by rw [tn, ← g1, zr, IScalar.cast_val_eq]; congr 2; exact bmod_id' (n := 31) (by omega), fun y m => ?_⟩
      rw [nl] at m
      rcases List.mem_or_eq_of_mem_set m with m | rfl
      · exact g2 y m
      · have := sq_nonneg v.val.sqrt; omega
  · rintro it it' ⟨w1, x1, l⟩ e ⟨h1, G, lG, h2, h3, h4⟩
    simp only [relation.values.witness_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, G, lG, h2, by rwa [List.drop_of_length_le (by simp [ints, hx]), List.append_nil] at h3, fun g => (h4 g).1⟩
theorem pad_loop (kc : Glaze.Ints) (k : alloc.vec.Vec I64) (hk : k.val.length = 257) (room : I64) (hr : |room.val| ≤ 2 ^ 40) (b : ∀ v ∈ ints kc.val, |v| ≤ 2 ^ 22) :
    relation.values.witness_loop3 ⟨0#usize, 256#usize⟩ ⟨kc⟩ k room ⦃ (k' : alloc.vec.Vec I64) (r : I64) =>
      k'.val = kc.val ++ k.val.drop 256 ∧ r.val = room.val - Glaze.sq (ints kc.val) ⦄ := by
  have lc : kc.val.length = 256 := kc.property
  unfold relation.values.witness_loop3
  refine index_loop _ (fun j (s : alloc.vec.Vec I64 × I64) => s.1.val = kc.val.take j ++ k.val.drop j ∧ s.2.val = room.val - ∑ t ∈ range j, (ints kc.val)[t]! ^ 2 ∧
    |s.2.val| ≤ 2 ^ 40 + j * 2 ^ 44) _ _ _ _ (by simp) (by simpa using hr) ?_ ?_
  · rintro i it it' ⟨k1, r⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < 256 := hi
    dsimp only at h1 h2 h3
    have l1 : k1.val.length = 257 := by rw [h1]; simp; omega
    simp only [relation.values.witness_loop3.body, e, wraps, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, ex⟩
    step as ⟨u, back, eu, eb⟩
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    rw [← ex] at ey ez; subst eb ey ez
    have c := abs_le.1 (b _ (ex ▸ mem_ints kc.val i.val (by omega))); have q := abs_le.1 h3
    have s : 0 ≤ z.val * z.val ∧ z.val * z.val ≤ 2 ^ 44 := ⟨mul_self_nonneg _, by nlinarith⟩
    have m := mul64 z z (by rw [abs_lt]; omega)
    have d := sub64 r _ (by rw [m, abs_lt]; omega)
    refine ⟨_, rfl, ?_, by dsimp only; rw [d, m, sum_range_succ, ints_get _ _ (by omega), ← ex, h2]; ring, by dsimp only; rw [d, m, abs_le]; omega⟩
    dsimp only
    rw [alloc.vec.Vec.set_val_eq, h1, List.set_append_right _ _ (by simp), List.drop_eq_getElem_cons (by omega), show _ - _ = 0 by simp; omega, List.set_cons_zero,
      take_succ' _ _ (by omega), ex, List.append_assoc]; rfl
  · rintro it it' ⟨k1, r⟩ e ⟨h1, h2, -⟩
    simp only [relation.values.witness_loop3.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h1, by rw [sq_sum, show (ints kc.val).length = 256 by simp]; exact h2⟩
theorem joins_loop (w : alloc.vec.Vec U64) (A R : List F) (hw : Holding w.val (A ++ R)) (ha : A.length = 467) (hr : 3 ≤ R.length) :
    relation.values.witness_loop4 ⟨0#usize, 3#usize⟩ w ⦃ (w' : alloc.vec.Vec U64) => Holding w'.val (A ++ [385, 390, 392].map (fun b => A[b]! * A[b + 1]!) ++ R.drop 3) ⦄ := by
  have B : relation.values.at.BITS.val = 385 := by simp [relation.values.at.BITS]
  have J : relation.values.at.JOINS.val = 467 := by simp [relation.values.at.JOINS]
  have big := usize_big
  unfold relation.values.witness_loop4
  refine index_loop _ (fun k (s : alloc.vec.Vec U64) => Holding s.val (A ++ (([385, 390, 392].map fun b => A[b]! * A[b + 1]!).take k ++ R.drop k))) _ _ _ _ (by simp)
    (by simpa using hw) ?_ ?_
  · intro i it it' s hi e h
    have hi : i.val < 3 := hi
    have l := held_len h
    simp only [List.length_append, List.length_take, List.length_drop, List.length_map, List.length_cons, List.length_nil] at l
    simp only [relation.values.witness_loop4.body, e, wraps, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, ej⟩
    have vj : 385 + j.val = [385, 390, 392][i.val] ∧ j.val ≤ 7 := by
      have cs : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases cs with k | k | k <;> simp [k] at ej <;> simp [k, ej]
    step as ⟨b, eb⟩
    step as ⟨f, ef⟩
    step as ⟨b1, e1⟩
    step as ⟨g, eg⟩
    have get (p : ℕ) (hp : p < 467) : Word (s.val[p]'(by omega)) A[p]! := by
      have := held_get h p (by omega)
      rwa [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD] at this
    step with fp_mul (ef ▸ get b.val (by omega)) (eg ▸ get b1.val (by omega)) as ⟨m, hm⟩
    step as ⟨p, ep⟩
    step as ⟨u, back, eu, ek⟩
    subst ek
    refine ⟨_, rfl, ?_⟩
    have := held_set h p.val hm
    rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by simp; omega), List.drop_eq_getElem_cons (by omega), show _ - _ = 0 by simp; omega,
      List.set_cons_zero, e1, show b.val = [385, 390, 392][i.val] by omega] at this
    rw [alloc.vec.Vec.set_val_eq, take_succ' _ _ (by simpa using hi), List.getElem_map, List.append_assoc]; exact this
  · intro it it' s e h
    simp only [relation.values.witness_loop4.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem spell_loop {S : ℤ} (hs : 2 ^ 28 ≤ S ∧ S < 2 ^ 32) (rs : alloc.vec.Vec relation.values.Range) (hr : RangesAre rs.val S) (w : alloc.vec.Vec U64) (off : U64)
    (vals : Zs 11#usize) (A R : List F) (hw : Holding w.val (A ++ R)) (ha : A.length = 472) (hl : A.length + R.length = count S) :
    relation.values.witness_loop5 ⟨0#usize, rs.len⟩ rs w off vals ⦃ (w' : alloc.vec.Vec U64) (o : U64) => (o.val = 0 → off.val = 0) ∧
      ((∀ v ∈ ints vals.val.val, |v| < 2 ^ 60) → let parts := (ranges S).zip (ints vals.val.val)
        Holding w'.val (A ++ residues (parts.flatMap fun p => p.1.limbs p.2)) ∧ (o.val = 0 ↔ off.val = 0 ∧ ∀ p ∈ parts, p.1.Holds p.2)) ⦄ := by
  obtain ⟨l11, get⟩ := ranges_get hr
  obtain ⟨parts, ep⟩ : ∃ parts, parts = (ranges S).zip (ints vals.val.val) := ⟨_, rfl⟩
  have lp : parts.length = 11 := by simp [ep, ranges_len, ints]
  rw [← ep]
  unfold relation.values.witness_loop5
  refine index_loop _ (fun k (s : alloc.vec.Vec U64 × U64) => (s.2.val = 0 → off.val = 0) ∧ ∃ D E, A.length + D.length = first S k ∧ first S k + E.length = count S ∧
    Holding s.1.val (A ++ D ++ E) ∧ ((∀ v ∈ ints vals.val.val, |v| < 2 ^ 60) → D = residues ((parts.take k).flatMap fun p => p.1.limbs p.2) ∧
      (s.2.val = 0 ↔ off.val = 0 ∧ ∀ p ∈ parts.take k, p.1.Holds p.2))) _ _ _ _ (by simp)
    ⟨id, [], R, by simp [ha, first], by rw [← hl, ha]; simp [first], by simpa using hw, fun _ => by simp [residues]⟩ ?_ ?_
  · rintro i it it' ⟨w1, o⟩ hi e ⟨h0, D, E, lD, lE, h1, h2⟩
    have hi : i.val < 11 := by simpa [l11] using hi
    dsimp only at h0 h1 h2
    simp only [relation.values.witness_loop5.body, e, alloc.vec.Vec.deref_mut, wraps, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, ev⟩
    step as ⟨r, er⟩
    obtain ⟨g1, g2⟩ := get i.val (by omega) hi
    rw [← er] at g1 g2
    have fs := first_succ S i.val hi
    have fl := first_le (s := S) (i.val + 1) (by omega)
    rw [← g2] at fs
    refine spec_bind (spell_spec v r (g2 ▸ fine hs _ (List.getElem_mem _)) w1.slice (A ++ D) (E.take (rangeOf r).weights.length) (E.drop (rangeOf r).weights.length)
      (by rw [List.append_assoc (A ++ D), List.take_append_drop]; exact h1) (by simp; omega) (by simp; omega)) ?_
    rintro ⟨o1, w2⟩ ⟨B, lB, k1, k2⟩
    refine (spec_ok _).2 ⟨_, rfl, fun z => h0 ((or_zero _ _).1 z).1, D ++ B, E.drop (rangeOf r).weights.length, by simp at lB ⊢; omega, by simp; omega,
      by rw [← List.append_assoc]; exact k1, fun g => ?_⟩
    obtain ⟨rfl, q⟩ := h2 g
    obtain ⟨rfl, q'⟩ := k2 (g _ (ev ▸ mem_ints vals.val.val i.val (by simpa using hi)))
    have pi : parts[i.val] = (rangeOf r, v.val) := by simp [ep, g2, ev, ints]; congr
    rw [take_succ' _ _ (by omega), pi, or_zero, q, q']
    simp only [residues, List.flatMap_append, List.map_append, List.flatMap_singleton, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, and_assoc, and_self]
  · rintro it it' ⟨w1, o⟩ e ⟨h0, D, E, lD, lE, h1, h2⟩
    simp only [relation.values.witness_loop5.body, e, bind_tc_ok, uncurry_apply_pair]
    have n : (rs.len : Usize).val = 11 := by simpa using l11
    rw [n] at lE h2
    rw [List.take_of_length_le lp.le] at h2
    obtain rfl : E = [] := List.length_eq_zero_iff.1 (by rw [count] at lE; omega)
    exact (spec_ok _).2 ⟨_, rfl, h0, fun g => ⟨by rw [← (h2 g).1]; simpa using h1, (h2 g).2⟩⟩
theorem link_loop (lam link mu : Std.Array glaze_proof.field.Fp 4#usize) (x : glaze_proof.field.Fp) (h1 : Words lam.val) (h2 : Words link.val) (h3 : Words mu.val) (hx : Canon x)
    (off : U64) : relation.values.witness_loop6 ⟨0#usize, 4#usize⟩ lam link x mu off ⦃ o => o.val = 0 ↔ off.val = 0 ∧ ∀ i, fourOf mu i + fourOf lam i * fp x = fourOf link i ⦄ := by
  unfold relation.values.witness_loop6
  refine index_loop _ (fun k (o : U64) => o.val = 0 ↔ off.val = 0 ∧ ∀ i : Fin 4, i.val < k → fourOf mu i + fourOf lam i * fp x = fourOf link i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' o hj e h
    have hj : j.val < 4 := hj
    simp only [relation.values.witness_loop6.body, e, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step with Glaze.mul_spec b x (h1 _ (eb ▸ List.getElem_mem _)) hx as ⟨m, m1, m2⟩
    step with Glaze.add_spec a m (h3 _ (ea ▸ List.getElem_mem _)) m1 as ⟨s, s1, s2⟩
    step as ⟨c, ec⟩
    step with Glaze.sub_spec s c s1 (h2 _ (ec ▸ List.getElem_mem _)) as ⟨d, d1, d2⟩
    step with Glaze.to_u64_spec d d1 as ⟨u, eu⟩
    refine ⟨_, rfl, ?_⟩
    have now : u.val = 0 ↔ fourOf mu ⟨j.val, hj⟩ + fourOf lam ⟨j.val, hj⟩ * fp x = fourOf link ⟨j.val, hj⟩ := by
      rw [eu, ZMod.val_eq_zero, d2, s2, m2, sub_eq_zero, four_get, four_get, four_get, ea, eb, ec]
    rw [or_zero, h, now, and_assoc]
    refine and_congr_right fun _ => ⟨fun ⟨p, q⟩ i hi => ?_, fun p => ⟨fun i hi => p i (by omega), p _ (by simp)⟩⟩
    by_cases c : i.val = j.val
    · obtain rfl : i = ⟨j.val, hj⟩ := Fin.ext c
      exact q
    · exact p i (by omega)
  · intro it it' o e h
    simp only [relation.values.witness_loop6.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

end Refine.GlazeSamples.Score.Val
