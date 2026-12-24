import Refine.GlazeSamples.Statement.Score
import Refine.GlazeJoined.Proof.Prove.Loops
import Refine.MoulinUnaided.Proof.CoreField
/-! # Words, residues, roots and the test on a row -/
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

theorem held_len {l : List U64} {v : List F} (h : Holding l v) : l.length = v.length := by simpa [nats] using congrArg List.length h
theorem held_get {l : List U64} {v : List F} (h : Holding l v) (i : ℕ) (hi : i < l.length) : Word l[i] v[i]! := by
  have hv : i < v.length := held_len h ▸ hi
  have := congrArg (·[i]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hv, Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos v i hv]; exact this
theorem held_set {l : List U64} {v : List F} (h : Holding l v) (i : ℕ) {x : U64} {u : F} (hx : Word x u) : Holding (l.set i x) (v.set i u) := by
  unfold Holding nats at *; rw [List.map_set, List.map_set, h, show x.val = u.val from hx]
theorem set_mid {α : Type} (A B C : List α) (i : ℕ) (h : i < B.length) (x : α) : (A ++ B ++ C).set (A.length + i) x = A ++ B.set i x ++ C := by
  rw [List.append_assoc, List.set_append_right _ _ (by omega), List.set_append_left _ _ (by omega), Nat.add_sub_cancel_left, List.append_assoc]
theorem small_word (x : U64) (h : x.val ≤ 3) : Word x (x.val : F) := by
  show x.val = _; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simp [Moulin.P]; omega)]

theorem ok_of {α : Type} {x : Result α} {a : α} (h : x ⦃ r => r = a ⦄) : x = ok a := by obtain ⟨_, e, rfl⟩ := spec_imp_exists h; exact e
theorem one_shl (k : ℕ) (h : k ≤ 60) : ((1 : ℤ) <<< k).bmod I64.size = 2 ^ k := by
  rw [shl64 _ _ (by rw [one_mul, abs_of_pos (by positivity)]; exact pow_lt_pow_right₀ (by norm_num) (by omega)), one_mul]
theorem shl_lit (k : I32) (x : I64) (h0 : 0 ≤ k.val) (h : k.val ≤ 40) (hx : x.val = 2 ^ k.val.toNat) : (1#i64 <<< k : Result I64) = ok x := by
  refine ok_of ?_
  step as ⟨y, hy⟩
  exact (IScalar.eq_equiv _ _).2 (by rw [hy, hx]; exact one_shl _ (by omega))
theorem neg_lit (x y : I64) (h : y.val = -x.val) : (-. x : Result I64) = ok y := by
  refine ok_of ?_
  have := bnd64 y
  step as ⟨z, hz⟩
  exact (IScalar.eq_equiv _ _).2 (by rw [hz, h])
theorem takes_spec (n : relation.Numbers) : relation.takes n ⦃ b => b = true ↔ (numbersOf n).Taken ⦄ := by
  unfold relation.takes
  rw [shl_lit 7#i32 128#i64 (by simp) (by simp) (by simp), shl_lit 11#i32 2048#i64 (by simp) (by simp) (by simp),
    shl_lit 40#i32 1099511627776#i64 (by simp) (by simp) (by simp), shl_lit 28#i32 268435456#i64 (by simp) (by simp) (by simp),
    shl_lit 32#i32 4294967296#i64 (by simp) (by simp) (by simp)]
  simp only [bind_tc_ok, neg_lit 1099511627776#i64 (-1099511627776)#i64 (by simp), Numbers.Taken, numbersOf, abs_lt]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 0 < n.m0.val ∧ n.m0.val < 2 ^ 7 ∧ 0 ≤ n.m1.val ∧ n.m1.val < 2 ^ 11) ?_ fun b1 h1 =>
    spec_bind (Pₘ := fun b : Bool => b = true ↔ 0 < n.b.val ∧ n.b.val ≤ 45200 ∧ (n.tau.val = 49 ∨ n.tau.val = 60)) ?_ fun b2 h2 => ?_
  all_goals split_ifs <;> simp only [spec_ok, Bool.false_eq_true, decide_eq_true_eq, false_iff, true_iff, IScalar.eq_equiv] at * <;> scalar_tac

theorem residue_any (x : I64) : relation.values.residue x ⦃ r => ∃ u : F, Word r u ∧ (|x.val| < 2 ^ 61 → u = x.val) ⦄ := by
  unfold relation.values.residue
  simp only [lift, bind_tc_ok]
  have hp : moulin_core.field.P ⦃ p => p.val = 16476570255361 ⦄ := by rw [Moulin.P_eq]; exact (spec_ok _).2 rfl
  step with hp as ⟨p, ep⟩
  step as ⟨q, eq⟩
  refine spec_mono (fp_reduce _) fun r hr => ⟨_, hr, fun h => ?_⟩
  have vq : q.val = 16476570255361 * 2 ^ 18 := by rw [eq, ep]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
  have b := abs_lt.1 h
  have v : ((core.num.U64.wrapping_add (IScalar.hcast .U64 x) q).val : ℤ) = x.val + 16476570255361 * 2 ^ 18 := by
    rw [core.num.U64.wrapping_add_val_eq, vq, IScalar.hcast_val_eq]; simp only [UScalarTy.numBits, UScalar.size]; omega
  rw [← Int.cast_natCast, v, Int.cast_add, Int.cast_mul, show ((16476570255361 : ℤ) : F) = (Moulin.P : ℕ) by rw [← Int.cast_natCast]; rfl, ZMod.natCast_self, zero_mul, add_zero]
theorem residue_spec (x : I64) (h : |x.val| < 2 ^ 61) : relation.values.residue x ⦃ r => Word r (x.val : F) ⦄ :=
  spec_mono (residue_any x) fun _ ⟨_, a, b⟩ => b h ▸ a
theorem above_spec (a b : I64) : relation.values.above a b ⦃ r => ∃ c : Prop, r.val = (if c then -1 else 0) ∧ (|a.val| < 2 ^ 62 → |b.val| < 2 ^ 62 → (c ↔ b.val < a.val)) ⦄ := by
  unfold relation.values.above
  simp only [lift, bind_tc_ok, core.hint.black_box]
  step as ⟨s, es⟩
  refine ⟨(core.num.I64.wrapping_sub b a).val < 0, by rw [es, shr_sign _ rfl]; congr, fun ha hb => ?_⟩
  rw [sub64 _ _ (by rw [abs_lt] at *; omega)]; omega
theorem sub64' (x y : I64) (h : -2 ^ 63 ≤ x.val - y.val ∧ x.val - y.val < 2 ^ 63) : (core.num.I64.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I64.wrapping_sub_val_eq]; exact bmod_id' h
theorem root_spec (l : I64) : relation.values.root l ⦃ r l' => r.val = l.val.sqrt ∧ l'.val = l.val - l.val.sqrt ^ 2 ⦄ := by
  unfold relation.values.root
  simp only [lift, bind_tc_ok, core.hint.black_box]
  step as ⟨s, es⟩
  have v := (sign_and (not_sign (es.trans (shr_sign _ rfl))) l).2
  have b := bnd64 l
  have v4 : (IScalar.hcast .U128 (l &&& ~~~s)).val = l.val.toNat := by
    rw [IScalar.hcast_val_eq, v]; simp only [UScalarTy.numBits]; split <;> omega
  step as ⟨q, eq⟩
  have bq : q.val < 2 ^ 32 := by rw [eq, v4, Nat.sqrt_lt']; omega
  have vp : (UScalar.hcast .I64 q).val = q.val := by rw [UScalar.hcast_val_eq]; exact bmod_id' (n := 63) (by omega)
  have le : q.val * q.val ≤ l.val.toNat := by rw [eq, v4]; exact Nat.sqrt_le _
  have ep : (UScalar.hcast .I64 q).val = l.val.sqrt := by rw [vp, eq, v4]; rfl
  have m := mul64 (UScalar.hcast .I64 q) (UScalar.hcast .I64 q) (by rw [vp, abs_lt]; constructor <;> (norm_cast; omega))
  refine ⟨ep, ?_⟩
  rw [sub64' _ _ (by rw [m, vp, ← Nat.cast_mul]; omega), m, ep, pow_two]
theorem equal_spec (x y : I64) : relation.values.equal x y ⦃ r => r.val = if x.val = y.val then 1 else 0 ⦄ := GlazeJoined.Prover.equal_spec x y
theorem whole_spec (k : Slice I64) (hl : k.length = 128) (hk : ∀ x ∈ k.val, |x.val| < 2 ^ 62) : relation.values.whole k ⦃ r => ip r.val = adjoined (ints k.val) ⦄ := by
  have hl' : k.val.length = 128 := hl
  unfold relation.values.whole relation.values.whole_loop
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step as ⟨x, ex⟩
  step as ⟨a, ea⟩
  refine index_loop _ (fun j (o : zeroize.Zeroizing (Std.Array I64 256#usize)) => 1 ≤ j ∧ ∀ t < 256, o.val.val[t]!.val =
    if t < j then (ints k.val)[t]! else if 256 - j < t then -(ints k.val)[256 - t]! else 0) _ _ _ _ (by simp) ⟨le_rfl, ?start⟩ ?_ ?_
  case start =>
    intro t ht; dsimp only; rw [ea]
    by_cases c : t = 0
    · subst c; simp [-List.reduceReplicate, ints_get k.val 0 (by omega), ex]
    · rw [if_neg (by simp; omega), if_neg (by simp; omega)]; simp [-List.reduceReplicate, List.getElem_set_ne (Ne.symm c), ht]
  · rintro i it it' ⟨o⟩ hi e ⟨h1, h⟩
    have hi : i.val < 128 := hi
    simp only [relation.values.whole_loop.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, core.num.I64.wrapping_neg]
    step as ⟨y, ey⟩
    step as ⟨a1, e1⟩
    step as ⟨z, ez⟩
    step as ⟨j, ej⟩
    step as ⟨a2, e2⟩
    have gy : (ints k.val)[i.val]! = y.val := by rw [ints_get _ _ (by omega), ey]
    have by' := abs_lt.1 (hk y (ey ▸ List.getElem_mem _))
    refine ⟨_, rfl, by omega, fun t ht => ?_⟩
    have lo : o.val.length = 256 := o.property
    dsimp only at h ⊢
    rw [e2, e1]
    simp only [Array.set_val_eq, List.getElem!_eq_getElem?_getD] at h gy ⊢
    by_cases c1 : t = j.val
    · rw [c1, List.getElem?_set_self (by simp; omega), if_neg (by omega), if_pos (by omega), show 256 - j.val = i.val by omega, gy, ez, ← ey]
      show (-y.bv).toInt = _
      rw [BitVec.toInt_neg, IScalar.bv_toInt_eq]; simp only [Int.bmod]; omega
    · rw [List.getElem?_set_ne (Ne.symm c1)]
      by_cases c2 : t = i.val
      · rw [c2, List.getElem?_set_self (by omega), if_pos (by omega), gy]; rfl
      · rw [List.getElem?_set_ne (Ne.symm c2), h t ht]; split_ifs <;> first | rfl | omega
  · rintro it it' o e ⟨-, h⟩
    simp only [relation.values.whole_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Vector.ext fun t ht => ?_⟩
    simp only [ip, adjoined, Vector.getElem_ofFn]
    rw [h t ht]; split_ifs <;> first | rfl | omega | (simp at *; omega)

end Refine.GlazeSamples.Score.Val
