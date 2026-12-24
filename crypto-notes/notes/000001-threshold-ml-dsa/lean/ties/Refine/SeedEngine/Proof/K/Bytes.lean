import Refine.SeedEngine.Proof.K.Basic
import Refine.Mldsa.Proof.Keccak
/-! # Elements of K as bytes -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine
open Refine.Mldsa (Gives read)

private theorem number_join (a b : Common.Bytes) : number (a ++ b) = number a + 256 ^ a.length * number b := by
  simp [Rust.number, Nat.ofDigits_append]
private theorem wide_of_bytes (l : List U64) (b : Common.Bytes) (hb : 8 * l.length ≤ b.length)
    (h : ∀ j < l.length, l[j]!.val = number ((b.drop (8 * j)).take 8)) : wide l = number (b.take (8 * l.length)) := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons] at hb h
    have h0 : x.val = number (b.take 8) := by simpa using h 0 (by omega)
    rw [wide_cons, List.length_cons, show 8 * (l.length + 1) = 8 + 8 * l.length by omega, List.take_add, number_join, h0,
      ih (b.drop 8) (by rw [List.length_drop]; omega) fun j hj => ?_, List.length_take, min_eq_left (by omega)]
    · norm_num
    · rw [List.drop_drop, show 8 + 8 * j = 8 * (j + 1) by omega, ← h (j + 1) (by omega)]; simp
private theorem le_join {m a : ℕ} (n b : ℕ) (h : a < 256 ^ m) : le (m + n) (a + 256 ^ m * b) = le m a ++ le n b := by
  induction m generalizing a with
  | zero => obtain rfl : a = 0 := by simpa using h
            simp [le]
  | succ m ih =>
    rw [pow_succ'] at h
    rw [Nat.add_right_comm, le_succ, le_succ, pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by norm_num), ih (by omega),
      List.cons_append]
    congr 1
    exact Fin.ext (Nat.add_mul_mod_self_left ..)
private theorem le_wide (l : List U64) : le (8 * l.length) (wide l) = l.flatMap fun x => le 8 x.val := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx : x.val < 2 ^ 64 := x.hBounds
    rw [wide_cons, List.length_cons, show 8 * (l.length + 1) = 8 + 8 * l.length by omega, show 2 ^ 64 = 256 ^ 8 by norm_num,
      le_join _ _ (by omega), ih, List.flatMap_cons]

theorem decode_loop_spec (x : Slice U8) (h : 32 ≤ x.val.length) (out : Array U64 4#usize) :
    k.K.decode_loop ⟨0#usize, 4#usize⟩ x out ⦃ r => elK r = kOf ((bytes x.val).take 32) ⦄ := by
  unfold k.K.decode_loop
  refine spec_mono (fill_loop _ (fun j v => v.val = number (((bytes x.val).drop (8 * j)).take 8)) _ _ out (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' y _ hi e _ _
    have hi : i.val < 4 := hi
    simp only [k.K.decode_loop.body, e, bind_tc_ok]
    step*
    refine ⟨i4, ?_, by rw [a_post]⟩
    have e1 : i4 = core.num.U64.from_le_bytes (to_slice_mut_back s2) :=
      UScalar.eq_of_val_eq (by show i4.bv.toNat = _; rw [i4_post]; rfl)
    have e2 : (to_slice_mut_back s2).val = s1.val := by
      rw [to_slice_mut_back_post, s2_post]
      exact Array.from_slice_val _ _ (by scalar_tac)
    rw [e1, u64_from_le, e2, s1_post, List.slice, bytes_take, bytes_drop, i1_post, show i3.val - 8 * i.val = 8 by omega]
  · intro it it' y e
    simp [k.K.decode_loop.body, e]
  · intro r hr
    have hl : r.val.length = 4 := by simp
    rw [elK, kOf, wide_of_bytes r.val (bytes x.val) (by simp; omega) fun j hj => hr.1 j (by simp) (by simpa using hj), hl]
@[step] theorem decodeK_spec (x : Slice U8) (h : 32 ≤ x.val.length) : k.K.decode x ⦃ r => elK r = kOf ((bytes x.val).take 32) ⦄ := by
  unfold k.K.decode
  first
  | exact decode_loop_spec x h _
  | exact spec_bind (decode_loop_spec x h _) fun _ h => by simpa using h
@[step] theorem encodeK_spec (a : k.K) (out : alloc.vec.Vec U8) (h : out.val.length + 32 ≤ Usize.max) :
    k.K.encode a out ⦃ r => bytes r.val = bytes out.val ++ kBytes (elK a) ⦄ := by
  unfold k.K.encode k.K.encode_loop
  refine index_loop _ (fun j (s : k.K × alloc.vec.Vec U8) => s.1 = a ∧ s.2.val.length = out.val.length + 8 * j ∧
    bytes s.2.val = bytes out.val ++ (a.val.take j).flatMap fun x => le 8 x.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨s, v⟩ hi e ⟨rfl, h1, h2⟩
    have hi : i.val < 4 := hi
    dsimp only at h1 h2
    simp only [k.K.encode_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨b, hb⟩
    step as ⟨p, hp⟩
    step as ⟨v', hv⟩
    have e1 : bytes p.val = le 8 w.val := by
      rw [← u64_to_le, hp, Array.val_to_slice, hb]; simp [core.num.U64.to_le_bytes]
    refine ⟨_, rfl, rfl, ?_, ?_⟩
    · have := congrArg List.length e1
      simp only [bytes_length, le_length] at this
      simp only [hv, List.length_append]; omega
    · rw [hv, bytes_append, h2, e1, List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, hw]; simp
  · rintro it it' ⟨s, v⟩ e ⟨rfl, -, h2⟩
    simp only [k.K.encode_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    have hl : s.val.length = 4 := by simp
    rw [h2, kBytes_elK, List.take_of_length_le (by simp), ← le_wide, hl]
@[step] theorem drawK_spec {t j} (st : mldsa.keccak.Stream) (h : Gives st t j) :
    k.K.draw st ⦃ r st' => elK r = kOf (read t j 32) ∧ Gives st' t (j + 32) ⦄ := by
  unfold k.K.draw
  step as ⟨s, back, hs, hback⟩
  have l : s.val.length = 32 := by simp [hs]
  step as ⟨st', y, hy, ey, hg⟩
  rw [l] at hy ey hg
  step as ⟨p, hp⟩
  have e : p.val = y.val := by
    rw [hp, Array.val_to_slice, hback]
    exact Array.from_slice_val _ _ (by simpa using hy)
  step as ⟨r, hr⟩
  rw [hr, e, ey, List.take_of_length_le (by simp [Refine.Mldsa.read])]
  exact ⟨rfl, hg⟩

end Refine.SeedEngine.Proof
