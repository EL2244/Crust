import Refine.GyreHelped.Proof.Field
import Refine.GyreHelped.Proof.Wire
/-! # Names, requests, digests and oracles of signing -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

/-- The three values hold the name `n`. -/
def IsName (l : Array U8 64#usize) (g s : U32) (n : Name) : Prop := bytes l.val = ofFn n.1 ∧ g.val = n.2.1 ∧ s.val = n.2.2

theorem Name.bytes_length (n : Name) : n.bytes.length = 72 := by
  simp only [Name.bytes, List.length_append, List.length_ofFn, le_length]
theorem Name.bytes_append_inj {n n' : Name} {a b : Bytes} (h : n.bytes ++ a = n'.bytes ++ b) : n = n' ∧ a = b := by
  simp only [Name.bytes, List.append_assoc] at h
  obtain ⟨h1, h⟩ := List.append_inj h (by simp only [List.length_ofFn])
  obtain ⟨h2, h⟩ := le4_append_inj n.2.1.2 n'.2.1.2 h
  obtain ⟨h3, h⟩ := le4_append_inj n.2.2.2 n'.2.2.2 h
  exact ⟨Prod.ext (List.ofFn_injective h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)), h⟩
theorem wipe_list {Z : Type} {inst : zeroize.Zeroize Z} {d : Z} (h : ∀ x, inst.zeroize x = ok d) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v = ok (alloc.vec.Vec.new Z) := by
  have : ∀ l : List Z, zeroize.each inst.zeroize l = ok ⟨List.replicate l.length d, by simp⟩ := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [zeroize.each, h, ih, bind_tc_ok]; rfl
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, this, bind_tc_ok]
variable [Wide]
theorem read_name_spec {rest} (r : wire.Reader) (h : At r rest) : sign.read_name r ⦃ x r' =>
    Reads (fun a n => IsName a.1 a.2.1 a.2.2 n) (fun _ => True) Name.bytes rest x r' ⦄ := by
  have top : (UScalar.cast .Usize core.num.U32.MAX).val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
  have narrow (u : Usize) (h : u.val < 2 ^ 32) : (UScalar.cast .U32 u).val = u.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
  unfold sign.read_name
  step with digest_spec r h as ⟨x, r1, hx⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (WP.spec_ok _).2 ⟨hx.1, fun n rest' _ e => hx.2 (ofFn n.1) _ (by simp only [List.length_ofFn])
      (by rw [e, Name.bytes, List.append_assoc, List.append_assoc]; rfl)⟩
  | Ok l =>
    obtain ⟨y, rest1, e1, e2, rfl, e4⟩ := hx
    have cut (n : Name) (rest') (e : id y ++ rest1 = n.bytes ++ rest') : rest1 = le 4 n.2.1 ++ (le 4 n.2.2 ++ rest') := by
      rw [Name.bytes, List.append_assoc, List.append_assoc] at e
      exact (List.append_inj e (by simpa only [List.length_ofFn, id] using e2)).2
    simp only [branch_Ok, bind_tc_ok, Std.lift]
    step with number_spec r1 _ e4 as ⟨x, r2, hx⟩
    cases x with
    | Err e =>
      simp only [branch_Err, bind_tc_ok, residual_Err]
      exact (WP.spec_ok _).2 ⟨hx.1, fun n rest' _ e => hx.2 n.2.1 _ ⟨by have := n.2.1.2; omega, n.2.1.2⟩ (cut n rest' e)⟩
    | Ok g =>
      obtain ⟨_, rest2, rfl, ⟨-, g2⟩, rfl, g4⟩ := hx
      simp only [branch_Ok, bind_tc_ok]
      step with number_spec r2 _ g4 as ⟨x, r3, hx⟩
      cases x with
      | Err e =>
        simp only [branch_Err, bind_tc_ok, residual_Err]
        exact (WP.spec_ok _).2 ⟨hx.1, fun n rest' _ e => hx.2 n.2.2 _ ⟨by have := n.2.2.2; omega, n.2.2.2⟩
          (le4_append_inj g2 n.2.1.2 (cut n rest' e)).2⟩
      | Ok s =>
        obtain ⟨_, rest3, rfl, ⟨-, s2⟩, rfl, s4⟩ := hx
        simp only [branch_Ok, bind_tc_ok]
        have hy : ofFn (fix 64 y) = y := ofFn_fix 64 y e2
        refine (WP.spec_ok _).2 ⟨(fix 64 y, ⟨_, g2⟩, ⟨_, s2⟩), rest3, ⟨e1.trans hy.symm, narrow _ g2, narrow _ s2⟩, trivial, ?_, s4⟩
        simp only [Name.bytes, hy, List.append_assoc, id]
theorem put_name_spec {n} (w : wire.Writer) (l g s) (h : IsName l g s n) (hw : w.out.val = []) :
    sign.put_name w l g s ⦃ w' => bytes w'.out.val = n.bytes ∧ w'.out.val.length = 72 ⦄ := by
  unfold sign.put_name
  simp only [Std.lift, bind_tc_ok]
  step with put_bytes_spec w l.to_slice (by simp [hw]) (by simp) as ⟨w1, h1⟩
  have l1 : w1.out.val.length = 64 := by simpa [hw] using congrArg List.length h1
  step with put_number_spec w1 _ (by omega) as ⟨w2, h2⟩
  have l2 : w2.out.val.length = 68 := by simpa [l1] using congrArg List.length h2
  step with put_number_spec w2 _ (by omega) as ⟨w3, h3⟩
  refine ⟨?_, by simpa [l2] using congrArg List.length h3⟩
  rw [h3, h2, h1, hw, to_slice_val, h.1, Name.bytes, ← h.2.1, ← h.2.2]
  simp
theorem made {T : Type} (n : Usize) (l : List T) (h) : (Array.make n l h).val = l := by simp [Array.make]
theorem three_length (x : List Fq) : (three x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => simp only [three, List.flatMap_cons, List.length_append, le_length, List.length_cons] at *; omega
theorem request_one_spec {n} (l g s) (m : Slice U8) (h : IsName l g s n) (hm : Small m.val) :
    sign.request_one l g s m ⦃ b => bytes b.val = request1 (n, bytes m.val) ⦄ := by
  unfold sign.request_one
  unfold Small at hm
  step as ⟨w, hw⟩
  step with put_name_spec w l g s h hw as ⟨w1, h1, l1⟩
  step with put_number_spec w1 _ (by omega) as ⟨w2, h2⟩
  have l2 : w2.out.val.length = 76 := by simpa [l1] using congrArg List.length h2
  step with put_bytes_spec w2 m (by omega) (by omega) as ⟨w3, h3⟩
  step as ⟨b, hb⟩
  rw [hb, h3, h2, h1, request1]
  simp
theorem request_two_spec {n e} (l g s) (v : Slice U32) (h : IsName l g s n) (hv : Holds v.val (ofFn e)) :
    sign.request_two l g s v ⦃ b => bytes b.val = request2 (n, e) ⦄ := by
  unfold sign.request_two
  step as ⟨w, hw⟩
  step with put_name_spec w l g s h hw as ⟨w1, h1, l1⟩
  step with put_values_spec w1 v (by omega) hv (by rw [Small, List.length_ofFn]; norm_num) as ⟨w2, h2⟩
  step as ⟨b, hb⟩
  rw [hb, h2, h1, request2]
theorem request_three_spec {n x y} (l g s) (u v : Slice U32) (h : IsName l g s n) (hu : Holds u.val (ofFn x))
    (hv : Holds v.val (ofFn y)) : sign.request_three l g s u v ⦃ b => bytes b.val = request3 (n, x, y) ⦄ := by
  unfold sign.request_three
  step as ⟨w, hw⟩
  step with put_name_spec w l g s h hw as ⟨w1, h1, l1⟩
  step with put_values_spec w1 u (by omega) hu (by rw [Small, List.length_ofFn]; norm_num) as ⟨w2, h2⟩
  have l2 : w2.out.val.length < 2 ^ 50 := by
    have := congrArg List.length h2
    rw [List.length_append, wire_length, List.length_ofFn, bytes_length, bytes_length] at this
    omega
  step with put_values_spec w2 v l2 hv (by rw [Small, List.length_ofFn]; norm_num) as ⟨w3, h3⟩
  step as ⟨b, hb⟩
  rw [hb, h3, h2, h1, request3]
theorem formats : Formats := by
  intro ctx m hm
  have := Wide.max
  unfold Small at hm
  unfold sign.formatted
  dsimp only
  split
  · rw [WP.spec_ok, if_neg (by scalar_tac)]; rfl
  · have hc : ctx.val.length ≤ 255 := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    simp only [Std.lift, bind_tc_ok]
    step with alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity U8 j) _ (by simp; omega) as ⟨o1, h1⟩
    step with alloc.vec.Vec.push_spec o1 _ (by simp [h1]; omega) as ⟨o2, h2⟩
    step with extend_spec o2 ctx (by simp [h2, h1]; omega) as ⟨o3, h3⟩
    step with extend_spec o3 m (by simp [h3, h2, h1]; omega) as ⟨o4, h4⟩
    have e : (UScalar.cast .U8 ctx.len).val = ctx.val.length := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    rw [if_pos hc, ← e, le_one, Option.map_some, h4, h3, h2, h1]
    simp; rfl
variable [X : Ext] {O : Oracles} (hX : Plays X O)
include hX
theorem first_link_spec {n} (l g s) (m : Slice U8) (h : IsName l g s n) (hm : Small m.val) :
    sign.first_link l g s m ⦃ d => bytes d.val = firstLink O n (bytes m.val) ⦄ := by
  unfold sign.first_link hash.digest
  simp only [Std.lift, bind_tc_ok]
  refine WP.spec_mono (hX.digest _ _ ⟨by simp [Small, Array.make], ?_⟩) fun r hr => ?_
  · simpa [Small, Array.make] using hm
  · rw [hr, firstLink, ← h.1, ← h.2.1, ← h.2.2, ← u32_to_le, ← u32_to_le]
    simp only [made, parts, List.map_cons, List.map_nil, to_slice_val]
    congr 2
theorem next_link_spec {x} (d) (v : Slice U32) (hv : Holds v.val x) (hx : x.length < 2 ^ 30) :
    sign.next_link d v ⦃ r => bytes r.val = nextLink O (bytes d.val) x ⦄ := by
  unfold sign.next_link hash.digest
  simp only [Std.lift, bind_tc_ok]
  step with bytes_of_spec v hv (by unfold Small; omega) as ⟨b, hb⟩
  have hl : b.val.length = 3 * x.length := by rw [← bytes_length, hb, three_length]
  refine WP.spec_mono (hX.digest _ _ ⟨by simp [Small, Array.make], ?_⟩) fun r hr => ?_
  · simp [Small, Array.make]; omega
  · rw [hr, nextLink, ← hb, ← deref_val b]
    simp only [made, parts, List.map_cons, List.map_nil, to_slice_val]
    congr 2
theorem unlocking_spec {y} (d) (j : U32) (g) (hg : IsF g y) :
    sign.unlocking d j g ⦃ r => Holds r.val (ofFn (unlocking O (bytes d.val) j.val y)) ⦄ := by
  unfold sign.unlocking hash.values
  simp only [Std.lift, bind_tc_ok]
  step with bytes_of_spec g.to_slice (x := ofFn (coords y)) (by rwa [to_slice_val]) (by rw [Small, List.length_ofFn]; norm_num) as ⟨b, hb⟩
  have hl : b.val.length = 33 := by rw [← bytes_length, hb, three_length, List.length_ofFn]
  have hM : key.M_VALUES.val = 640 := by simp [key.M_VALUES]
  refine WP.spec_bind (hX.values _ _ _ ⟨by simp [Small, Array.make], ?_⟩ (by omega)) fun r hr => ?_
  · simp [Small, Array.make]; omega
  · rw [wipe_list (d := 0#u8) (fun _ => rfl), bind_tc_ok, WP.spec_ok]
    unfold unlocking
    rw [ofFn_range, ← hb, ← deref_val b, ← u32_to_le, ← hM]
    simp only [made, parts, List.map_cons, List.map_nil, to_slice_val] at hr
    exact hr
theorem draw_spec (k d) (j : U32) :
    sign.draw k d j ⦃ r => IsF r (elem fun b => O.values (label "draw") [bytes k.val, bytes d.val, le 4 j.val] b) ⦄ := by
  unfold sign.draw hash.values
  simp only [Std.lift, bind_tc_ok]
  refine WP.spec_bind (hX.values _ _ _ ⟨by simp [Small, Array.make], by simp [Small, Array.make]⟩ (by simp)) fun v hv => ?_
  refine WP.spec_bind (at_spec v.deref 0#usize (by rwa [deref_val]) (by simp)) fun r hr => ?_
  rw [wipe_list (d := 0#u32) (fun _ => rfl), bind_tc_ok, WP.spec_ok]
  rw [← u32_to_le]
  convert hr using 3 with b
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  simp only [show (0#usize : Usize).val = 0 from rfl, zero_add, made, parts, List.map_cons, List.map_nil, to_slice_val]
  rfl
end Refine.GyreHelped
