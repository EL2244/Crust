import Refine.PingoHelped.Proof.Dealt.Cells
import Refine.PingoHelped.Proof.Dealt.Bodies
/-! # Values of five bits, and the readers of a deal -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt

theorem five : gf.SMALL.val = 5 := by simp [gf.SMALL]
theorem number_drop (b : Bytes) (k : ℕ) (h : k ≤ b.length) : number b / 2 ^ (8 * k) = number (b.drop k) := by
  have lt := number_lt (b.take k)
  rw [List.length_take, min_eq_left h, pow256] at lt
  conv_lhs => rw [← List.take_append_drop k b, number_append, List.length_take, min_eq_left h]
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, Nat.zero_add]
theorem number_set (b : Bytes) (j : ℕ) (h : j < b.length) (y : Fin 256) : number (b.set j y) + b[j].val * 256 ^ j = number b + y.val * 256 ^ j := by
  induction b generalizing j with
  | nil => simp at h
  | cons a b ih =>
    cases j with
    | zero => simp [number_cons]; omega
    | succ j =>
      have := ih j (by simpa using h)
      simp only [List.set_cons_succ, number_cons, List.getElem_cons_succ, pow_succ]
      nlinarith

theorem below_next {V P l : ℕ} (pos : 0 < P) (h : V / P + l < 256) : V + l * P < P * 256 := by
  have := Nat.div_add_mod V P
  have := Nat.mod_lt V pos
  nlinarith
theorem two_bytes (V w P : ℕ) : V + w % 256 * P + w / 256 * (P * 256) = V + w * P := by
  conv_rhs => rw [← Nat.div_add_mod w 256]
  ring

theorem take_is (hw : Words64) (t : Slice U8) (i : Usize) (h : 5 * i.val + 5 ≤ 8 * t.length) (hi : i.val < 2 ^ 40) :
    deal.take t i ⦃ r => r.val = number (bytes t.val) / 2 ^ (5 * i.val) % 32 ⦄ := by
  have m := hw.max
  have f := five
  have nb : UScalarTy.U16.numBits = 16 := rfl
  have sz : U16.size = 2 ^ 16 := by simp [U16.size, U16.numBits]
  have h : 5 * i.val + 5 ≤ 8 * t.val.length := h
  unfold deal.take
  step as ⟨a, ha⟩
  step as ⟨B, hB⟩
  step as ⟨a', ha'⟩
  step as ⟨s, hs⟩
  step as ⟨c, hc⟩
  rw [f] at ha ha' hc
  have lB : B.val < t.val.length := by omega
  have e0 : number (bytes t.val) / 2 ^ (5 * i.val) = ((t.val[B.val]).val + 256 * number ((bytes t.val).drop (B.val + 1))) / 2 ^ s.val := by
    rw [show 5 * i.val = 8 * B.val + s.val by omega, pow_add, ← Nat.div_div_eq_div_mul, number_drop _ _ (by simpa using lB.le),
      List.drop_eq_getElem_cons (by simpa using lB), number_cons]
    simp [bytes]
  refine spec_bind (Pₘ := fun x : U16 => x.val < 256 ∧ (s.val ≤ 3 ∨ number ((bytes t.val).drop (B.val + 1)) % 256 = x.val)) ?_ fun x ⟨x1, x2⟩ => ?_
  · split
    · rename_i q
      have q : 8 < c.val := q
      step as ⟨j, hj⟩
      step as ⟨y, hy⟩
      have : y.val < 256 := y.hBounds
      have e : (UScalar.cast .U16 y).val = y.val := by simp
      refine ⟨by omega, .inr ?_⟩
      rw [List.drop_eq_getElem_cons (by rw [bytes_length]; scalar_tac), number_cons, e, hy]
      simp [bytes, hj]
    · rename_i q
      have q : ¬ 8 < c.val := q
      exact (spec_ok _).2 ⟨by simp, .inl (by omega)⟩
  step as ⟨y, hy⟩
  simp only [lift, bind_tc_ok]
  step as ⟨z, hz, _⟩
  have y8 : y.val < 2 ^ 8 := y.hBounds
  have vz : z.val = x.val * 2 ^ 8 := by rw [hz, Nat.shiftLeft_eq, sz]; simp; omega
  have vo := Scalar.or_high (x := UScalar.cast .U16 y) (show (UScalar.cast .U16 y).val < 2 ^ 8 by simpa using y8) vz
  step as ⟨w, hw'⟩
  rw [Scalar.and_low (k := 5) (by simp), UScalar.cast_val_eq, hw', vo, Nat.shiftRight_eq_div_pow, e0, ← hy,
    show (UScalar.cast .U16 y).val = y.val by simp]
  have : s.val < 8 := by omega
  show _ % 2 ^ 8 % 2 ^ 5 = _
  generalize s.val = k at *
  interval_cases k <;> omega

theorem pack_is (hw : Words64) (v : Slice U8) (out : alloc.vec.Vec U8) (hv : ∀ x ∈ v.val, x.val < 32) (hl : v.length < 2 ^ 40) (ho : out.length < 2 ^ 60) :
    deal.pack v out ⦃ r => bytes r.val = bytes out.val ++ putBits (.replicate v.length 5) (nats v.val) ⦄ := by
  have m := hw.max
  have f := five
  have nb : UScalarTy.U16.numBits = 16 := rfl
  have sz : U16.size = 2 ^ 16 := by simp [U16.size, U16.numBits]
  have hl : v.val.length < 2 ^ 40 := hl
  have ho : out.val.length < 2 ^ 60 := ho
  set W := List.replicate v.length 5
  have lo : out.len.val = out.val.length := by simp
  have lv : v.len.val = v.val.length := by simp
  unfold deal.pack
  step as ⟨a, ha⟩
  step as ⟨n, hn⟩
  step as ⟨e, he⟩
  rw [f] at ha
  step with alloc.vec.Vec.resize_spec core.clone.CloneU8 out e 0#u8 rfl as ⟨o, eo⟩
  have eo' : o.val = out.val ++ List.replicate n.val 0#u8 := by rw [eo, List.resize]; simp [he, lo]
  have small (i) (hi : i < v.val.length) : (nats v.val)[i]! < 2 ^ W[i]! := by
    rw [getElem!_pos _ _ (by simpa using hi), getElem!_pos W _ (by simpa [W] using hi)]
    simpa [W, nats] using hv _ (List.getElem_mem hi)
  unfold deal.pack_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.length = out.val.length + n.val ∧ r.val.take out.val.length = out.val ∧
    number ((bytes r.val).drop out.val.length) = upTo W (nats v.val) k) _ _ _ _ (by simp) ⟨by simp [eo'], by simp [eo'], ?_⟩ ?_ ?_
  · rw [eo', ← bytes_drop, List.drop_left]
    generalize n.val = k
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ]; simp only [bytes, List.map_cons, number_cons] at ih ⊢; rw [ih]; rfl
  · intro i it it' r hi e ⟨r1, r2, r3⟩
    have hi : i.val < v.val.length := by simpa using hi
    have r1 : r.val.length = out.val.length + n.val := r1
    have lt := upTo_lt W (nats v.val) i.val (by simp [W]; omega) fun j hj => small j (by omega)
    rw [off_replicate _ _ _ hi.le] at lt
    rw [upTo_succ, off_replicate _ _ _ hi.le, ← r3]
    rw [← r3] at lt
    simp only [deal.pack_loop.body, e, bind_tc_ok, lift]
    step as ⟨b, hb⟩
    step as ⟨B, hB⟩
    step as ⟨p, hp⟩
    step as ⟨x, hx⟩
    step as ⟨b', hb'⟩
    step as ⟨s, hs⟩
    rw [f] at hb hb'
    step as ⟨w, hw', _⟩
    have x32 : x.val < 32 := hv _ (hx ▸ List.getElem_mem hi)
    have s8 : s.val < 8 := by omega
    have p7 : 2 ^ s.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have vw : w.val = x.val * 2 ^ s.val := by
      rw [hw', show (UScalar.cast .U16 x).val = x.val by simp, Nat.shiftLeft_eq, sz]; exact Nat.mod_eq_of_lt ((Nat.mul_le_mul_left _ p7).trans_lt (by omega))
    have ex : (nats v.val)[i.val]! = x.val := by rw [getElem!_pos _ _ (by simpa using hi), hx]; simp [nats]
    have e5 : i.val * 5 = 8 * B.val + s.val := by omega
    rw [e5, pow_add, ← pow256] at lt ⊢
    rw [ex]
    step as ⟨y, put, hy, hput⟩
    have key (l : List U8) (j : ℕ) (hj : out.val.length + j < l.length) (z : U8) :
        number ((bytes (l.set (out.val.length + j) z)).drop out.val.length) + (l[out.val.length + j]).val * 256 ^ j =
          number ((bytes l).drop out.val.length) + z.val * 256 ^ j ∧ number ((bytes l).drop out.val.length) / 256 ^ j % 256 = (l[out.val.length + j]).val := by
      have h1 := number_set ((bytes l).drop out.val.length) j (by simp; omega) (byte z)
      have h2 := number_digit ((bytes l).drop out.val.length) j (by simp; omega)
      simp only [bytes, List.map_set, List.drop_set, Nat.add_sub_cancel_left, show ¬ out.val.length + j < out.val.length by omega, if_false,
        List.getElem_drop, List.getElem_map, byte_val] at h1 h2 ⊢
      exact ⟨h1, h2⟩
    have ep : p.val = out.val.length + B.val := by omega
    obtain ⟨k1, k2⟩ := key r.val B.val (by omega) (y ||| UScalar.cast .U8 w)
    simp only [← ep] at k1 k2
    rw [← hy] at k1 k2
    generalize hV : number ((bytes r.val).drop out.val.length) = V at *
    have pos : 0 < 256 ^ B.val := by positivity
    have y1 : V / 256 ^ B.val < 2 ^ s.val := Nat.div_lt_of_lt_mul lt
    have y2 : y.val = V / 256 ^ B.val := by rw [← k2]; exact Nat.mod_eq_of_lt (by omega)
    have c8 : (UScalar.cast .U8 w).val = x.val % 2 ^ (8 - s.val) * 2 ^ s.val := by
      rw [UScalar.cast_val_eq, vw, ← Nat.mul_mod_mul_right, ← pow_add, show 8 - s.val + s.val = 8 by omega]; rfl
    rw [Scalar.or_high (y2 ▸ y1) c8, ← c8] at k1
    step as ⟨b'', hb''⟩
    step as ⟨s', hs'⟩
    step as ⟨c, hc⟩
    rw [f] at hb'' hc
    rw [show s'.val = s.val by rw [hs', hs, hb'', hb']] at hc
    have tk (l : List U8) (j z) (hj : out.val.length ≤ j) : (l.set j z).take out.val.length = l.take out.val.length := List.take_set_of_le hj
    split
    · rename_i q
      have q : 8 < c.val := q
      step as ⟨u, hu⟩
      step as ⟨p1, hp1⟩
      have : (put (y ||| UScalar.cast .U8 w)).length = r.length := by simp [hput]
      step as ⟨y', put', hy', hput'⟩
      refine ⟨_, rfl, by simp [hput', hput]; exact r1, by rw [hput', hput, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, tk _ _ _ (by omega),
        tk _ _ _ (by omega), r2], ?_⟩
      obtain ⟨k3, k4⟩ := key (put (y ||| UScalar.cast .U8 w)).val (B.val + 1) (by scalar_tac) (y' ||| UScalar.cast .U8 u)
      simp only [show out.val.length + (B.val + 1) = p1.val by omega] at k3 k4
      rw [← hy'] at k3 k4
      rw [hput', alloc.vec.Vec.set_val_eq]
      rw [hput, alloc.vec.Vec.set_val_eq] at k3 k4 ⊢
      generalize number ((bytes (r.val.set p.val (y ||| UScalar.cast .U8 w))).drop out.val.length) = V' at *
      have w8 : (UScalar.cast .U8 w).val = w.val % 256 := UScalar.cast_val_eq ..
      have y8 : y.val + w.val % 256 < 256 := by rw [← w8, c8, ← Scalar.or_high (y2 ▸ y1) c8]; exact (y ||| UScalar.cast .U8 w).hBounds
      have V1 : V' = V + w.val % 256 * 256 ^ B.val := by rw [w8, Nat.add_mul] at k1; omega
      have z0 : y'.val = 0 := by
        rw [← k4, Nat.div_eq_of_lt]
        rw [V1, pow_succ]; exact below_next pos (y2 ▸ y8)
      have u8 : (y' ||| UScalar.cast .U8 u).val = w.val / 256 := by
        rw [UScalar.val_or, z0, Nat.zero_or, UScalar.cast_val_eq, hu, Nat.shiftRight_eq_div_pow]
        have : w.val < 2 ^ 16 := w.hBounds
        show w.val / 2 ^ 8 % 2 ^ 8 = _
        omega
      rw [z0, u8, V1, pow_succ] at k3
      rw [Nat.mul_comm (256 ^ B.val) (2 ^ s.val), ← Nat.mul_assoc, ← vw, ← two_bytes]
      simpa using k3
    · rename_i q
      have q : ¬ 8 < c.val := q
      refine (spec_ok _).2 ⟨_, rfl, by simp [hput]; exact r1, by rw [hput, alloc.vec.Vec.set_val_eq, tk _ _ _ (by omega), r2], ?_⟩
      rw [hput, alloc.vec.Vec.set_val_eq]
      have : 2 ^ s.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have w8 : (UScalar.cast .U8 w).val = w.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (vw ▸ (Nat.mul_le_mul_left _ this).trans_lt (show x.val * 2 ^ 3 < 2 ^ 8 by omega))
      rw [w8, Nat.add_mul] at k1
      rw [Nat.mul_comm (256 ^ B.val) (2 ^ s.val), ← Nat.mul_assoc, ← vw]
      omega
  · intro it it' r e ⟨r1, r2, r3⟩
    simp only [deal.pack_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [putBits_eq, show W.length = v.len.val by simp [W], ← r3, show (W.sum + 7) / 8 = ((bytes r.val).drop out.val.length).length by
      simp [W]; scalar_tac, le_number]
    conv_lhs => rw [← List.take_append_drop out.val.length (bytes r.val), ← bytes_take, r2]

variable {r : pingo.wire.Reader} {s : Bytes}
theorem read_residues_eq : deal.read_residues = relation.residues := rfl
def smalls (m : ℕ) : P (List ℕ) := do orElse .Malformed (getBits (.replicate m 5) (← take ((5 * m + 7) / 8)))
theorem small_reads (hw : Words64) (h : Left r s) (n : Usize) (hn : n.val < 2 ^ 56) :
    Reading (fun a b => nats a.val = b ∧ b.length = n.val ∧ ∀ x ∈ b, x < 32) (deal.read_small r n) r (smalls n.val) s := by
  have m := hw.max
  have f := five
  unfold deal.read_small Reading smalls
  refine Runs.step ?_
  step as ⟨i, hi⟩
  refine Runs.step ?_
  step as ⟨j, hj⟩
  rw [f] at hi
  rw [run_bind, show (5 * n.val + 7) / 8 = j.val by scalar_tac]
  refine (take_reads h j).bind (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
  · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_orElse, lift]
    have c : (UScalar.cast .U32 gf.SMALL).val = 5 := by rw [UScalar.cast_val_eq, f]; rfl
    refine Runs.some (spec_bind (unpack_spec hw _ (by omega) u n hn) fun x hx => (spec_ok _).2 ⟨b1, ?_⟩)
    rw [c, b2.1] at hx
    rcases e : getBits (List.replicate n.val 5) v with _ | y <;> rw [e] at hx <;> rcases x with x | x <;> try exact hx.elim
    · exact hx
    · obtain ⟨a1, a2, -⟩ := (getBits_iff _ _ _).1 e
      rw [List.length_replicate] at a1 a2
      refine ⟨hx, a1, fun z hz => ?_, b3⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      simpa [hk, a1 ▸ hk] using a2 k (a1 ▸ hk)
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact Runs.some ((spec_ok _).2 ⟨b1, rfl⟩)

end Refine.PingoHelped.Dealt
