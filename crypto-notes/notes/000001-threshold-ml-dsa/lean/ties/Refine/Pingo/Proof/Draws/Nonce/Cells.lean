import Refine.Pingo.Proof.Draws.Nonce.Base
import Refine.Glaze.Proof.Nonce.Build
import Fips204.Proof.Model
/-! # The draw, the image and the cells -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Nc
open Dr Rn Sq
open Refine.Glaze.Nonce (rows_spec wipe_rows)

theorem draw_runs (hx : Laws) {s r} (hs : Ready s r) {d f i} (h : Gives d f i) :
    Runs (nonce.Samplers.draw s d) (firstKept 64 (baseOf r) f i) fun x y => x.1.val.length = 11 ∧ joined x.1.val.val = y.1 ∧
      InRange r y.1 ∧ (∀ k, |y.1 k| < 2 ^ 21) ∧ Gives x.2 f y.2 := by
  unfold nonce.Samplers.draw
  refine Runs.step (spec_mono (Gauss.blocks_spec hs.2.1) fun n hn => ?_)
  refine Runs.step (spec_mono (rows_spec core.clone.CloneU8 (fun _ => rfl) _ n) fun b lb => ?_)
  simp only [zeroize.Zeroizing.new, bind_tc_ok, L_eq, K_eq, eleven]
  refine Runs.step (spec_mono (rows_spec core.clone.CloneI32 (fun _ => rfl) _ 11#usize) fun m lm => ?_)
  unfold nonce.Samplers.draw_loop0
  refine Runs.firstKept _ 64 _ f (fun (x : glaze.draw.Draw × Blocks × zeroize.Zeroizing (alloc.vec.Vec (Std.Array I32 256#usize))) j =>
    Gives x.1 f j ∧ x.2.1.val.length = 320 ∧ x.2.2.val.length = 11) _ _ i ⟨h, lb.trans hn, lm⟩ ?_
  rintro ⟨d, b, m⟩ j ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [nonce.Samplers.draw_loop0.body, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, lift, L_eq, K_eq, eleven, ct.open, alloc.vec.Vec.deref_mut]
  step with secret_spec h1 as ⟨z, d', e1, e2⟩
  step with private_spec hx (named_draw "pingo/sample" (by simp)) z.val as ⟨four, hf⟩
  have := LANES_val
  step as ⟨q, eq⟩
  step with blocks_fill hx q (by scalar_tac) b h2 four _ hf as ⟨b', lb', hb⟩
  have lm : m.val.slice.length = 11 := h3
  refine spec_bind (core.slice.Slice.split_at_mut.spec m.val.slice 5#usize (by rw [lm]; decide)) ?_
  rintro ⟨⟨one, two⟩, back⟩ ⟨l1, l2, -, -, hback⟩
  rw [lm] at l2 hback
  simp only [uncurry_apply_pair]
  step with Gauss.sample_spec hs.2.1 (alloc.vec.Vec.deref b'.val) one two (by simpa using lb') l1 l2 as ⟨g, one', two', hd⟩
  obtain ⟨e3, e4⟩ := hback one' two' hd.lengths.1 hd.lengths.2
  have st : Gauss.strings (alloc.vec.Vec.deref b'.val).val =
      fun n : Fin 320 => fix 136 (read (lanes "pingo/sample" (read f j 64) (n % 4)) (136 * (n / 4)) 136) := funext fun n => by
    rw [← e1]; unfold lanes; rw [← hb n.val n.2]; simp [Gauss.strings, Rust.fixed]
  have ag := Gauss.agrees _ _ _ _ _ _ hd
  rw [st] at ag
  have base : baseOf r (read f j 64) = if g then some (ofPair (Gauss.flat 5 one'.val, Gauss.flat 6 two'.val)) else none := by
    unfold baseOf; rw [ag]; split <;> rfl
  rw [base]
  split
  · next c =>
    step with rows_spec core.clone.CloneI64 (fun _ => rfl) _ 11#usize as ⟨o, lo⟩
    step with widen_all 11#usize rfl ⟨⟨back (one', two')⟩⟩ e4 ⟨o⟩ lo as ⟨o', lo', ho⟩
    have co (k : Fin (11 * 256)) : ofPair (Gauss.flat 5 one'.val, Gauss.flat 6 two'.val) k =
        if k.val < 5 * 256 then Gauss.coeff one'.val (k.val / 256) (k.val % 256) else Gauss.coeff two'.val (k.val / 256 - 5) (k.val % 256) := by
      unfold ofPair; split
      · rfl
      · show Gauss.coeff _ ((k.val - 5 * 256) / 256) ((k.val - 5 * 256) % 256) = _
        rw [show (k.val - 5 * 256) / 256 = k.val / 256 - 5 by omega, show (k.val - 5 * 256) % 256 = k.val % 256 by omega]
    have bd (k : Fin (11 * 256)) : |ofPair (Gauss.flat 5 one'.val, Gauss.flat 6 two'.val) k| ≤
        Rime.Lemmas.Sampler.bound (variance r (decide (5 * 256 ≤ k.val))).toNat 1 := by
      have := k.2
      rw [co]; split
      · rw [decide_eq_false (show ¬ 5 * 256 ≤ k.val by omega)]; exact hd.one_le.2 _ (by omega) _ (by omega)
      · rw [decide_eq_true (show 5 * 256 ≤ k.val by omega)]; exact hd.two_le.2 _ (by omega) _ (by omega)
    refine ⟨_, rfl, lo', funext fun k => ?_, bd, fun k => (bd k).trans_lt ?_, e2⟩
    · have := k.2
      have l5 := hd.lengths.1
      show val _ k.val = _
      rw [ho k.val k.2, co]
      show ((((back (one', two')).val)[k.val / 256]!).val[k.val % 256]!).val = _
      rw [e3]; unfold Gauss.coeff
      split
      · rw [List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      · rw [List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD, l5]
    · cases decide (5 * 256 ≤ k.val)
      exacts [by exact_mod_cast hd.one_le.1, by exact_mod_cast hd.two_le.1]
  · exact (spec_ok _).2 ⟨_, rfl, e2, lb', e4⟩

theorem cell_spec (w : U32) (h : w.val < 8380417) : nonce.cell w ⦃ c => c.val = w.val / 8184 ⦄ := by
  unfold nonce.cell
  have inv : nonce.cell.INVERSE ⦃ v => v.val = 134348929 ⦄ := by
    unfold nonce.cell.INVERSE
    have c : (IScalar.hcast .U64 params.CELL).val = 8184 := by simp [params.CELL, IScalar.hcast_val_eq]
    simp only [lift, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    have : a.val = 2 ^ 40 := by rw [ea]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
    step as ⟨v, ev⟩
    rw [ev, eb, this, c]; norm_num
  have c : (UScalar.cast .U64 w).val = w.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  simp only [lift, bind_tc_ok]
  step with inv as ⟨v, ev⟩
  step as ⟨p, ep⟩
  step as ⟨q, eq⟩
  rw [UScalar.cast_val_eq, eq, ep, c, ev, Nat.shiftRight_eq_div_pow]
  show w.val * 134348929 / 2 ^ 40 % 2 ^ 16 = _
  rw [show w.val * 134348929 / 2 ^ 40 = w.val / 8184 by omega]
  omega

def nat {ty} (v : List (Std.Array (UScalar ty) 256#usize)) (p : ℕ) : ℕ := ((v[p / 256]!).val[p % 256]!).val
theorem flat_nat {ty} (v : List (Std.Array (UScalar ty) 256#usize)) (n : ℕ) (h : v.length = n) :
    v.flatMap (nats ·.val) = List.ofFn fun k : Fin (n * 256) => nat v k := by
  subst h
  induction v with
  | nil => simp
  | cons a l ih =>
    have la : a.val.length = 256 := a.property
    rw [List.flatMap_cons, ih]
    refine List.ext_getElem (by rw [List.length_append, List.length_ofFn, List.length_ofFn, nats, List.length_map, la, List.length_cons]; omega)
      fun k k1 k2 => ?_
    rw [List.getElem_ofFn]
    by_cases c : k < 256
    · rw [List.getElem_append_left (by simpa [nats, la] using c), nat, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, List.getElem!_cons_zero,
        getElem!_pos a.val k (by omega)]; simp [nats]
    · have ln : (nats a.val).length = 256 := by simp [nats, la]
      rw [List.getElem_append_right (by omega), List.getElem_ofFn]
      simp only [nat, ln]
      rw [show k / 256 = (k - 256) / 256 + 1 by omega, List.getElem!_cons_succ, show k % 256 = (k - 256) % 256 by omega]
theorem cells_spec (w : Slice (Std.Array U32 256#usize)) (o : Slice (Std.Array U16 256#usize)) (lw : w.length = 6) (lo : o.length = 6)
    (hw : ∀ p < 1536, nat w.val p < 8380417) : nonce.cells w o ⦃ top r => r.length = 6 ∧ (top = true ↔ ∃ p < 1536, nat w.val p = 8380416) ∧
      ∀ p < 1536, nat r.val p = nat w.val p / 8184 ⦄ := by
  unfold nonce.cells nonce.cells_loop0
  simp only [K_eq, bind_tc_ok]
  let I (n : ℕ) (x : Slice (Std.Array U16 256#usize) × Bool) := x.1.length = 6 ∧ (x.2 = true ↔ ∃ p < n, nat w.val p = 8380416) ∧
    ∀ p < n, nat x.1.val p = nat w.val p / 8184
  refine index_loop _ (fun j x => I (256 * j) x) _ _ _ _ (by simp) ⟨lo, by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨r, t⟩ hj e h
    have hj : j.val < 6 := hj
    simp only [nonce.cells_loop0.body, e, bind_tc_ok]
    have inner : nonce.cells_loop0_loop0 ⟨0#usize, 256#usize⟩ w r t j ⦃ r' t' => I (256 * j.val + 256) (r', t') ⦄ := by
      unfold nonce.cells_loop0_loop0
      refine index_loop _ (fun i x => I (256 * j.val + i) x) _ _ _ _ (by simp) h ?_ ?_
      · rintro i it it' ⟨r, t⟩ hi e ⟨k1, k2, k3⟩
        have hi : i.val < 256 := hi
        dsimp only at k1 k2 k3
        have Q : params.Q.val = 8380417 := by simp [params.Q]
        simp only [nonce.cells_loop0_loop0.body, e, bind_tc_ok, lift]
        step with slice_get w j (by scalar_tac) as ⟨a, ea⟩
        step with get_spec a i hi as ⟨v, ev⟩
        have vv : v.val = nat w.val (256 * j.val + i.val) := by
          rw [nat, show (256 * j.val + i.val) / 256 = j.val by omega, show (256 * j.val + i.val) % 256 = i.val by omega, ← ea, ← ev]
        have bv := hw (256 * j.val + i.val) (by omega)
        step as ⟨q, eq⟩
        step with slice_get w j (by scalar_tac) as ⟨a', ea'⟩
        step with get_spec a' i hi as ⟨v', ev'⟩
        rw [ea', ← ea, ← ev] at ev'
        step with cell_spec v' (by rw [ev']; omega) as ⟨c, ec⟩
        step as ⟨x, back, ex, eb⟩
        step with upd_spec x i c hi as ⟨x1, e1⟩
        refine ⟨_, rfl, by simpa [eb] using k1, ?_, fun p hp => ?_⟩
        · have hv : (UScalar.hcast .I64 v).val = v.val := by rw [UScalar.hcast_val_eq]; exact b64 (by omega) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, k2, IScalar.eq_equiv, hv, eq, Q]
          constructor
          · rintro (⟨p, h1, h2⟩ | h)
            exacts [⟨p, by omega, h2⟩, ⟨256 * j.val + i.val, by omega, by omega⟩]
          · rintro ⟨p, h1, h2⟩
            by_cases c : p = 256 * j.val + i.val
            · exact .inr (by rw [c] at h2; omega)
            · exact .inl ⟨p, by omega, h2⟩
        · simp only [eb, e1, ex, Slice.set_val_eq, nat]
          by_cases c1 : p / 256 = j.val
          · rw [c1, getElem!_pos (List.set _ _ _) _ (by rw [List.length_set]; scalar_tac), List.getElem_set_self, set_get _ _ _ _ hi]
            split
            · rw [ec, ev', vv, show 256 * j.val + i.val = p by omega, nat, c1]
            · have := k3 p (by omega)
              rwa [nat, nat, c1, getElem!_pos r.val _ (by scalar_tac)] at this
          · rw [List.getElem!_eq_getElem?_getD (l := List.set _ _ _), List.getElem?_set_ne (Ne.symm c1), ← List.getElem!_eq_getElem?_getD]
            exact k3 p (by omega)
      · rintro it it' ⟨r, t⟩ e k
        simp only [nonce.cells_loop0_loop0.body, e, bind_tc_ok]
        exact ⟨_, rfl, k⟩
    refine spec_bind inner ?_
    rintro ⟨r', t'⟩ m
    exact (spec_ok _).2 ⟨_, rfl, m⟩
  · rintro it it' ⟨r, t⟩ e h
    simp only [nonce.cells_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

/-- Glaze's image on the transforms is the model's image. -/
theorem image_eq (A : Vector (Vector Fips204.Rq 5) 6) (y : List Ints) (h : y.length = 11) : Glaze.Nonce.image A (y.map Glaze.ip) =
    List.ofFn fun k => (Common.image (Fips204.toMat A) (JointTest.parts (joined y)) k).val := by
  have p : JointTest.parts (joined y) = (Fips204.toVec (Vector.ofFn fun j : Fin 5 => (y.map Glaze.ip)[j.val]!),
      Fips204.toVec (Vector.ofFn fun j : Fin 6 => (y.map Glaze.ip)[5 + j.val]!)) := by
    rw [show (fun j : Fin 5 => (y.map Glaze.ip)[j.val]!) = fun j => Glaze.ip y[j.val]! from funext fun j => Glaze.Nonce.map_ip _ _ (by omega),
      show (fun j : Fin 6 => (y.map Glaze.ip)[5 + j.val]!) = fun j => Glaze.ip y[5 + j.val]! from funext fun j => Glaze.Nonce.map_ip _ _ (by omega)]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simp only [JointTest.parts, Fips204.toVec, Fin.getElem_fin, Vector.getElem_ofFn, Glaze.ip, joined]; rfl
    · simp only [JointTest.parts, Fips204.toVec, Fin.getElem_fin, Vector.getElem_ofFn, Glaze.ip, joined]
      rw [show (5 * 256 + k.val) / 256 = 5 + k.val / 256 by omega, show (5 * 256 + k.val) % 256 = k.val % 256 by omega]; rfl
  rw [p, Common.image]
  dsimp only
  rw [Fips204.app_toMat, ← Fips204.matrixVectorNTT_intt, Fips204.toVec_eq, Fips204.toVec_eq, ← Fips204.flat_modq,
    ← Fips204.flat_add, Glaze.Nonce.image]
  generalize Fips204.add _ _ = v
  rw [List.ofFn_mul, List.flatMap_def]
  refine congrArg List.flatten (List.ext_getElem (by rw [List.length_map, Vector.length_toList, List.length_ofFn]) fun j j1 j2 => ?_)
  rw [List.getElem_map, List.getElem_ofFn]
  refine List.ext_getElem (by rw [List.length_map, Vector.length_toList, List.length_ofFn]) fun i i1 i2 => ?_
  rw [List.length_ofFn] at i2
  rw [List.getElem_map, List.getElem_ofFn]
  simp only [Vector.getElem_toList, Fips204.flat, Fin.getElem_fin, Fin.divNat, Fin.modNat, show (j * 256 + i) / 256 = j by omega, show (j * 256 + i) % 256 = i by omega]
end Nc

end Refine.Pingo
