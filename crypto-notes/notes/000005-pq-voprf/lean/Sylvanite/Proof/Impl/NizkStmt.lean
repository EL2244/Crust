import Sylvanite.Proof.Impl.NizkStmtNtt
import Sylvanite.Proof.Impl.NizkStmtMul
/-! The client's statement map and its adjoint. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
variable {q N logn : ℕ} {ψ : ZMod q} {z : zq.Zq} {t : ntt.Ntt}

theorem full_col (s : nizk_stmt.Shape) (hs : Shape.WF s N) (M x0 x1) (b : ℕ → Neg (ZMod q) N) (j : ℕ) :
    ∑ i ∈ range (s.n.val + s.m.val + s.nx.val), Shape.full s M x0 x1 i j * b i =
      ∑ i ∈ range (s.n.val + s.m.val), M i j * b i +
        if s.n.val ≤ j ∧ j < s.n.val + s.nx.val then x0 * b (s.m.val + j)
        else if s.n.val + s.m.val ≤ j ∧ j < s.n.val + s.m.val + s.nx.val then x1 * b j else 0 := by
  have ht := hs.tag
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [Shape.full, if_pos (mem_range.1 hi)]
  split_ifs with c1 c2
  · rw [sum_eq_single (j - s.n.val)]
    · rw [Shape.full, if_neg (by omega), if_pos (by omega)]; congr 2; omega
    · intro i hi hne; have := mem_range.1 hi
      rw [Shape.full, if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]
    · intro hi; exact absurd (mem_range.2 (by omega)) hi
  · rw [sum_eq_single (j - s.n.val - s.m.val)]
    · rw [Shape.full, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 2; omega
    · intro i hi hne; have := mem_range.1 hi
      rw [Shape.full, if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]
    · intro hi; exact absurd (mem_range.2 (by omega)) hi
  · refine sum_eq_zero fun i hi => ?_
    have := mem_range.1 hi
    rw [Shape.full, if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]

theorem full_row (s : nizk_stmt.Shape) (hs : Shape.WF s N) (M x0 x1) (a : ℕ → Neg (ZMod q) N) {i : ℕ}
    (hi : i < s.nx.val) :
    ∑ j ∈ range (s.n.val + s.nb.val), Shape.full s M x0 x1 (s.n.val + s.m.val + i) j * a j =
      x0 * a (s.n.val + i) + x1 * a (s.n.val + s.m.val + i) := by
  have ht := hs.tag
  rw [sum_eq_add (s.n.val + i) (s.n.val + s.m.val + i) (by omega)]
  · rw [Shape.full, Shape.full, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      if_pos rfl]
  · intro c _ hc
    rw [Shape.full, if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]
  · intro h; exact absurd (mem_range.2 (by omega)) h
  · intro h; exact absurd (mem_range.2 (by omega)) h

/-- One more copy of `n` blocks. -/
theorem Blk.copy {g n a b} {A : ℕ → ℕ → ℕ → ZMod q} (ha : Blk q N (g * n) a fun i => A (i / n) (i % n))
    (hb : Blk q N n b (A g)) : Blk q N ((g + 1) * n) (a ++ b) fun i => A (i / n) (i % n) := by
  rw [add_mul, one_mul]
  exact ha.append hb fun i hi c _ => by simp only [(divmod_lt g hi).1, (divmod_lt g hi).2]

theorem Blk.hat {h : ψ ^ N = -1} {k l a} (hb : Blk q N k l fun i u => nv logn h u (a i)) : HatFlat logn h k l a := hb

variable [NeZero N]

theorem Blk.coef {k l} {a : ℕ → Neg (ZMod q) N} (hb : Blk q N k l fun i => ext0 (Neg.coeff (a i))) :
    IsVec q (k * N) l (coefF a) := hb

theorem adjoint_spec (h : NttOk z t q N logn ψ) (s : nizk_stmt.Shape) (key : Slice (alloc.vec.Vec VecU))
    (x0 x1 ge : Slice U64) {M a0 a1 f} (hs : Shape.WF s N) (hM : KeyMat logn h.root s key.val M)
    (h0 : HatV logn h.root x0.val a0) (h1 : HatV logn h.root x1.val a1)
    (hg : IsVec q (s.copies.val * (s.n.val + s.m.val + s.nx.val) * N) ge.val f) :
    nizk_stmt.adjoint z t s key x0 x1 ge ⦃ o => ∃ a,
      IsVec q (s.copies.val * (s.n.val + s.nb.val) * N) o.val (coefF a) ∧
      ∀ g < s.copies.val, ∀ j < s.n.val + s.nb.val, a (Shape.wpos s g j) = Neg.conj
        (∑ i ∈ range (s.n.val + s.m.val + s.nx.val),
          Shape.full s M a0 a1 i j * Neg.conj (ringF N f (Shape.epos s g i))) ⦄ := by
  obtain ⟨hd, ⟨hN, hc, hn, hm, hnb⟩, ht⟩ := id hs
  have hnx : s.nx.val ≤ 16 := by omega
  have hd' : s.deg.val ≤ 1024 := by omega
  have := usize_max_ge
  generalize hA : (fun g j => Neg.conj (∑ i ∈ range (s.n.val + s.m.val + s.nx.val),
    Shape.full s M a0 a1 i j * Neg.conj (ringF N f (Shape.epos s g i)))) = A
  unfold nizk_stmt.adjoint
  step with mul_le_spec _ _ hn hd' (by norm_num) as ⟨a, ha, ha'⟩
  step with mul_le_spec _ _ hnb hd' (by norm_num) as ⟨b, hb, hb'⟩
  step as ⟨i, hi⟩
  step with mul_le_spec s.copies i (y := 48 * 1024) hc (by omega) (by norm_num) as ⟨i1, _, _⟩
  step with mul_le_spec _ _ hc hb' (by norm_num) as ⟨i2, _, _⟩
  rw [hd] at ha hb
  have lp : nizk_stmt.adjoint_loop z t s.deg s.copies s.n s.m s.nb s.nx key x0 x1 ge a b
      (alloc.vec.Vec.with_capacity U64 i1) (alloc.vec.Vec.with_capacity U64 i2) 0#usize ⦃ o ob =>
      (Blk q N (s.copies.val * s.n.val) o.val fun i => ext0 (Neg.coeff (A (i / s.n.val) (i % s.n.val)))) ∧
      Blk q N (s.copies.val * s.nb.val) ob.val
        fun i => ext0 (Neg.coeff (A (i / s.nb.val) (s.n.val + i % s.nb.val))) ⦄ := by
    unfold nizk_stmt.adjoint_loop
    apply loop.spec_decr_nat (fun (p : VecU × VecU × Usize) => s.copies.val - p.2.2.val)
      (fun p => p.2.2.val ≤ s.copies.val ∧
        (Blk q N (p.2.2.val * s.n.val) p.1.val fun i => ext0 (Neg.coeff (A (i / s.n.val) (i % s.n.val)))) ∧
        Blk q N (p.2.2.val * s.nb.val) p.2.1.val
          fun i => ext0 (Neg.coeff (A (i / s.nb.val) (s.n.val + i % s.nb.val))))
    · rintro ⟨o, ob, g⟩ ⟨h2, h3, h4⟩
      dsimp only at h2 h3 h4 ⊢
      unfold nizk_stmt.adjoint_loop.body
      split
      · have hg' : g.val < s.copies.val := by scalar_tac
        step with derived_of_spec s hs ge g hg hg' as ⟨v, hv⟩
        step as ⟨i6, h6⟩
        step as ⟨i7, h7⟩
        step with ntt_many_spec h v.deref s.deg i7 true hd (by rw [val_deref, h7, h6]; exact hv) as ⟨gh, hgh⟩
        rw [h7, h6] at hgh
        step with transpose_mul_spec h.zq s hs key x0 x1 gh.deref hM.1 hM.2 h0 h1 (by rw [val_deref]; exact hgh)
          as ⟨v1, hv1⟩
        step as ⟨i8, h8⟩
        step with intt_many_spec h v1.deref s.deg i8 true (a := fun j => ∑ i ∈ range (s.n.val + s.m.val + s.nx.val),
            Shape.full s M a0 a1 i j * Neg.conj (ringF N f (Shape.epos s g.val i))) hd (by
          rw [val_deref, h8]
          refine Blk.hat (Blk.congr hv1 fun j _ u _ => ?_)
          rw [full_col s hs M a0 a1 _ j]
          simp only [ringF_blk (fun i c => f (Shape.epos s g.val i * N + c)), cj, if_true, map_add, map_sum, map_mul,
            apply_ite (nv logn h.root u), map_zero]
          rfl) as ⟨v2, hv2⟩
        have B2 : Blk q N (s.n.val + s.nb.val) v2.val fun j => ext0 (Neg.coeff (A g.val j)) := by
          rw [h8] at hv2; rw [← hA]; exact hv2
        have l2 := B2.len
        rw [add_mul] at l2
        step with vrange_spec v2 0#usize a (by simp) (by omega) as ⟨s3, hs3⟩
        have c3 := B2.slice 0 s.n.val (lo := 0) (hi := a.val) (by omega) (by simp) (by simp [ha])
        have g1 : g.val * s.n.val * N ≤ 16 * 16 * 1024 := by gcongr; omega
        have g2 : g.val * s.nb.val * N ≤ 16 * 32 * 1024 := by gcongr; omega
        step with extend_u64 o s3 (by rw [hs3, c3.len, h3.len]; omega) as ⟨o1, ho1⟩
        step as ⟨i9, h9⟩
        step with vrange_spec v2 a i9 (by omega) (by omega) as ⟨s4, hs4⟩
        have c4 := B2.slice s.n.val s.nb.val (lo := a.val) (hi := i9.val) le_rfl ha (by rw [add_mul]; omega)
        step with extend_u64 ob s4 (by rw [hs4, c4.len, h4.len]; omega) as ⟨ob1, hob1⟩
        step as ⟨g1, hg1⟩
        rw [hg1, ho1, hob1, hs3, hs4]
        simp only [zero_add] at c3
        exact ⟨by omega, Blk.copy (A := fun g j => ext0 (Neg.coeff (A g j))) h3 c3,
          Blk.copy (A := fun g j => ext0 (Neg.coeff (A g (s.n.val + j)))) h4 c4, by omega⟩
      · have : g.val = s.copies.val := by scalar_tac
        simp only [WP.spec_ok]
        exact this ▸ ⟨h3, h4⟩
    · exact ⟨by simp, by simpa using Blk.nil _, by simpa using Blk.nil _⟩
  step with lp as ⟨o, ob, h3, h4⟩
  have g1 : s.copies.val * s.n.val * N ≤ 16 * 16 * 1024 := by gcongr
  have g2 : s.copies.val * s.nb.val * N ≤ 16 * 32 * 1024 := by gcongr
  step with extend_u64 o ob.deref (by rw [val_deref, h3.len, h4.len]; omega) as ⟨r, hr⟩
  refine ⟨fun i => if i < s.copies.val * s.n.val then A (i / s.n.val) (i % s.n.val)
    else A ((i - s.copies.val * s.n.val) / s.nb.val) (s.n.val + (i - s.copies.val * s.n.val) % s.nb.val), ?_, ?_⟩
  · rw [hr, val_deref, mul_add]
    refine Blk.coef (Blk.append (h3.congr fun i hi c _ => ?_) h4 fun i hi c _ => ?_)
    · rw [if_pos hi]
    · rw [if_neg (by omega), Nat.add_sub_cancel_left]
  · intro g hg' j hj
    have e1 := Nat.mul_le_mul_right s.n.val hg'
    rw [Nat.succ_mul] at e1
    refine Eq.trans ?_ (congrFun₂ hA g j).symm
    unfold Shape.wpos
    by_cases c : j < s.n.val
    · simp only [if_pos c]; rw [if_pos (by omega), (divmod_lt g c).1, (divmod_lt g c).2]
    · have c' : j - s.n.val < s.nb.val := by omega
      simp only [if_neg c]
      rw [if_neg (by omega), add_assoc, Nat.add_sub_cancel_left, (divmod_lt g c').1, (divmod_lt g c').2]
      congr 1; omega

set_option maxHeartbeats 600000 in
theorem forward_spec (h : NttOk z t q N logn ψ) (s : nizk_stmt.Shape) (key : Slice (alloc.vec.Vec VecU))
    (x0 x1 w : Slice U64) {M a0 a1 f} (hs : Shape.WF s N) (hM : KeyMat logn h.root s key.val M)
    (h0 : HatV logn h.root x0.val a0) (h1 : HatV logn h.root x1.val a1)
    (hw : IsVec q (s.copies.val * (s.n.val + s.nb.val) * N) w.val f) :
    nizk_stmt.forward z t s key x0 x1 w ⦃ o => ∃ b,
      IsVec q (s.copies.val * (s.n.val + s.m.val + s.nx.val) * N) o.val (coefF b) ∧
      ∀ g < s.copies.val, ∀ i < s.n.val + s.m.val + s.nx.val, b (Shape.epos s g i) =
        ∑ j ∈ range (s.n.val + s.nb.val), Shape.full s M a0 a1 i j * ringF N f (Shape.wpos s g j) ⦄ := by
  obtain ⟨hd, ⟨hN, hc, hn, hm, hnb⟩, ht⟩ := id hs
  have hnx : s.nx.val ≤ 16 := by omega
  have hd' : s.deg.val ≤ 1024 := by omega
  have := usize_max_ge
  have hB := Blk.of hw
  have hl := hw.len
  generalize hA : (fun g i => ∑ j ∈ range (s.n.val + s.nb.val),
    Shape.full s M a0 a1 i j * ringF N f (Shape.wpos s g j)) = A
  unfold nizk_stmt.forward
  step with mul_le_spec _ _ hn hd' (by norm_num) as ⟨a, ha, ha'⟩
  step with mul_le_spec _ _ hnb hd' (by norm_num) as ⟨b, hb, hb'⟩
  step with mul_le_spec _ _ hm hd' (by norm_num) as ⟨c, hcc, hc'⟩
  step with mul_le_spec _ _ hnx hd' (by norm_num) as ⟨x, hx, hx'⟩
  step with mul_le_spec _ _ hc ha' (by norm_num) as ⟨ob, hob, hob'⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with mul_le_spec s.copies i1 (y := 48 * 1024) hc (by omega) (by norm_num) as ⟨i2, _, _⟩
  step with mul_le_spec _ _ hc hc' (by norm_num) as ⟨i3, _, _⟩
  step with mul_le_spec _ _ hc hx' (by norm_num) as ⟨i4, _, _⟩
  rw [hd] at ha hb hcc hx
  have lp : nizk_stmt.forward_loop z t s.deg s.copies s.n s.m s.nb s.nx key x0 x1 w a b c x ob
      (alloc.vec.Vec.with_capacity U64 i2) (alloc.vec.Vec.with_capacity U64 i3)
      (alloc.vec.Vec.with_capacity U64 i4) 0#usize ⦃ o oc ox =>
      (Blk q N (s.copies.val * s.n.val) o.val fun i => ext0 (Neg.coeff (A (i / s.n.val) (i % s.n.val)))) ∧
      (Blk q N (s.copies.val * s.m.val) oc.val
        fun i => ext0 (Neg.coeff (A (i / s.m.val) (s.n.val + i % s.m.val)))) ∧
      Blk q N (s.copies.val * s.nx.val) ox.val
        fun i => ext0 (Neg.coeff (A (i / s.nx.val) (s.n.val + s.m.val + i % s.nx.val))) ⦄ := by
    unfold nizk_stmt.forward_loop
    apply loop.spec_decr_nat (fun (p : VecU × VecU × VecU × Usize) => s.copies.val - p.2.2.2.val)
      (fun p => p.2.2.2.val ≤ s.copies.val ∧
        (Blk q N (p.2.2.2.val * s.n.val) p.1.val fun i => ext0 (Neg.coeff (A (i / s.n.val) (i % s.n.val)))) ∧
        (Blk q N (p.2.2.2.val * s.m.val) p.2.1.val
          fun i => ext0 (Neg.coeff (A (i / s.m.val) (s.n.val + i % s.m.val)))) ∧
        Blk q N (p.2.2.2.val * s.nx.val) p.2.2.1.val
          fun i => ext0 (Neg.coeff (A (i / s.nx.val) (s.n.val + s.m.val + i % s.nx.val))))
    · rintro ⟨o, oc, ox, g⟩ ⟨h2, h3, h4, h5⟩
      dsimp only at h2 h3 h4 h5 ⊢
      unfold nizk_stmt.forward_loop.body
      split
      · have hg' : g.val < s.copies.val := by scalar_tac
        have g1 := Nat.mul_le_mul_right s.n.val hg'
        have g2 := Nat.mul_le_mul_right s.nb.val hg'
        simp only [Nat.succ_mul] at g1 g2
        have tot := mul_add s.copies.val s.n.val s.nb.val
        step with mul_le_spec g a (x := 16) (by omega) ha' (by norm_num) as ⟨i6, h6, h6'⟩
        step as ⟨i7, h7⟩
        step with mul_le_spec i7 a (x := 16) (by omega) ha' (by norm_num) as ⟨i8, h8, h8'⟩
        have e6 : i6.val = (g.val * s.n.val) * N := by rw [h6, ha]; ring
        have e8 : i8.val = (g.val * s.n.val + s.n.val) * N := by rw [h8, h7, ha]; ring
        step with range_spec w i6 i8 (by rw [e6, e8]; exact Nat.mul_le_mul_right _ (by omega))
          (by rw [e8, hl]; exact Nat.mul_le_mul_right _ (by omega)) as ⟨s1, hs1⟩
        have b1 := hB.slice _ _ (by omega) e6 e8
        step with to_vec_u64 as ⟨wg, hwg⟩
        step with mul_le_spec g b (x := 16) (by omega) hb' (by norm_num) as ⟨i9, h9, h9'⟩
        step as ⟨i10, h10⟩
        step with mul_le_spec i7 b (x := 16) (by omega) hb' (by norm_num) as ⟨i11, h11, h11'⟩
        step as ⟨i12, h12⟩
        have e10 : i10.val = (s.copies.val * s.n.val + g.val * s.nb.val) * N := by
          rw [h10, hob, h9, ha, hb]; ring
        have e12 : i12.val = (s.copies.val * s.n.val + g.val * s.nb.val + s.nb.val) * N := by
          rw [h12, hob, h11, h7, ha, hb]; ring
        step with range_spec w i10 i12 (by rw [e10, e12]; exact Nat.mul_le_mul_right _ (by omega))
          (by rw [e12, hl]; exact Nat.mul_le_mul_right _ (by omega)) as ⟨s2, hs2⟩
        have b2 := hB.slice _ _ (by omega) e10 e12
        step with extend_u64 wg s2 (by rw [hwg, hs1, hs2, b1.len, b2.len]; omega) as ⟨wg1, hwg1⟩
        have b12 : Blk q N (s.n.val + s.nb.val) wg1.val fun j u => f (Shape.wpos s g.val j * N + u) := by
          rw [hwg1, hwg, hs1, hs2]
          refine (b1.congr fun i hi c _ => ?_).append b2 fun i hi c _ => ?_
          · simp only [Shape.wpos, if_pos hi]
          · simp only [Shape.wpos]; rw [if_neg (by omega), Nat.add_sub_cancel_left]
        step as ⟨i13, h13⟩
        step with ntt_many_spec h wg1.deref s.deg i13 false hd (by rw [val_deref, h13]; exact b12) as ⟨wh, hwh⟩
        rw [h13] at hwh
        have hwh' : IsMat q (s.n.val + s.nb.val) N wh.deref.val
            fun j u => nv logn h.root u (ringF N f (Shape.wpos s g.val j)) := by
          rw [val_deref]
          refine IsMat.congr hwh fun j _ u _ => ?_
          simp only [ringF_blk (fun i c => f (Shape.wpos s g.val i * N + c)), cj, Bool.false_eq_true, if_false]
          rfl
        step with key_mul_spec h.zq key wh.deref s.deg hd hM.1 hM.2 hwh' (by omega) (by omega) hN as ⟨y, hy⟩
        step with tag_mul_spec h.zq s hs x0 x1 wh.deref y (G := fun i u => nv logn h.root u (A g.val i)) h0 h1 hwh'
          (hy.congr fun i hi u _ => by simp only [← hA, Shape.full, if_pos hi, map_sum, map_mul])
          (fun i hi u => by simp only [← hA]; rw [full_row s hs M a0 a1 _ hi, map_add, map_mul, map_mul])
          as ⟨y1, hy1⟩
        step as ⟨i14, h14⟩
        step as ⟨i15, h15⟩
        step with intt_many_spec h y1.deref s.deg i15 false (a := A g.val) hd
          (by rw [val_deref, h15, h14]; exact hy1) as ⟨v, hv⟩
        have B2 : Blk q N (s.n.val + s.m.val + s.nx.val) v.val fun j => ext0 (Neg.coeff (A g.val j)) := by
          rw [h15, h14] at hv; exact hv
        have l2 := B2.len
        rw [add_mul, add_mul] at l2
        have k1 : g.val * s.n.val * N ≤ 16 * 16 * 1024 := by gcongr; omega
        have k2 : g.val * s.m.val * N ≤ 16 * 16 * 1024 := by gcongr; omega
        have k3 : g.val * s.nx.val * N ≤ 16 * 16 * 1024 := by gcongr; omega
        step with vrange_spec v 0#usize a (by simp) (by omega) as ⟨s6, hs6⟩
        have c6 := B2.slice 0 s.n.val (lo := 0) (hi := a.val) (by omega) (by simp) (by simp [ha])
        step with extend_u64 o s6 (by rw [hs6, c6.len, h3.len]; omega) as ⟨o1, ho1⟩
        step as ⟨i16, h16⟩
        step with vrange_spec v a i16 (by omega) (by omega) as ⟨s7, hs7⟩
        have c7 := B2.slice s.n.val s.m.val (lo := a.val) (hi := i16.val) (by omega) ha (by rw [add_mul]; omega)
        step with extend_u64 oc s7 (by rw [hs7, c7.len, h4.len]; omega) as ⟨oc1, hoc1⟩
        step as ⟨i17, h17⟩
        step with vrange_spec v i16 i17 (by omega) (by omega) as ⟨s8, hs8⟩
        have c8 := B2.slice (s.n.val + s.m.val) s.nx.val (lo := i16.val) (hi := i17.val) le_rfl
          (by rw [add_mul]; omega) (by rw [add_mul, add_mul]; omega)
        step with extend_u64 ox s8 (by rw [hs8, c8.len, h5.len]; omega) as ⟨ox1, hox1⟩
        rw [h7, ho1, hoc1, hox1, hs6, hs7, hs8]
        simp only [zero_add] at c6
        exact ⟨by omega, Blk.copy (A := fun g j => ext0 (Neg.coeff (A g j))) h3 c6,
          Blk.copy (A := fun g j => ext0 (Neg.coeff (A g (s.n.val + j)))) h4 c7,
          Blk.copy (A := fun g j => ext0 (Neg.coeff (A g (s.n.val + s.m.val + j)))) h5 c8, by omega⟩
      · have : g.val = s.copies.val := by scalar_tac
        simp only [WP.spec_ok]
        exact this ▸ ⟨h3, h4, h5⟩
    · exact ⟨by simp, by simpa using Blk.nil _, by simpa using Blk.nil _, by simpa using Blk.nil _⟩
  step with lp as ⟨o, oc, ox, h3, h4, h5⟩
  have g1 : s.copies.val * s.n.val * N ≤ 16 * 16 * 1024 := by gcongr
  have g2 : s.copies.val * s.m.val * N ≤ 16 * 16 * 1024 := by gcongr
  have g3 : s.copies.val * s.nx.val * N ≤ 16 * 16 * 1024 := by gcongr
  step with extend_u64 o oc.deref (by rw [val_deref, h3.len, h4.len]; omega) as ⟨r1, hr1⟩
  step with extend_u64 r1 ox.deref
    (by rw [hr1, List.length_append, val_deref, val_deref, h3.len, h4.len, h5.len]; omega) as ⟨r, hr⟩
  refine ⟨fun i => if i < s.copies.val * s.n.val then A (i / s.n.val) (i % s.n.val)
    else if i < s.copies.val * s.n.val + s.copies.val * s.m.val then
      A ((i - s.copies.val * s.n.val) / s.m.val) (s.n.val + (i - s.copies.val * s.n.val) % s.m.val)
    else A ((i - (s.copies.val * s.n.val + s.copies.val * s.m.val)) / s.nx.val)
      (s.n.val + s.m.val + (i - (s.copies.val * s.n.val + s.copies.val * s.m.val)) % s.nx.val), ?_, ?_⟩
  · rw [hr, hr1, val_deref, val_deref, mul_add, mul_add]
    refine Blk.coef (Blk.append
      (Blk.append (h3.congr fun i hi c _ => ?_) h4 fun i hi c _ => ?_) h5 fun i hi c _ => ?_)
    · rw [if_pos hi]
    · rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  · intro g hg' j hj
    have e1 := Nat.mul_le_mul_right s.n.val hg'
    have e2 := Nat.mul_le_mul_right s.m.val hg'
    rw [Nat.succ_mul] at e1 e2
    refine Eq.trans ?_ (congrFun₂ hA g j).symm
    unfold Shape.epos
    by_cases c : j < s.n.val
    · simp only [if_pos c]; rw [if_pos (by omega), (divmod_lt g c).1, (divmod_lt g c).2]
    by_cases c2 : j < s.n.val + s.m.val
    · have c' : j - s.n.val < s.m.val := by omega
      simp only [if_neg c, if_pos c2]
      rw [if_neg (by omega), if_pos (by omega), add_assoc, Nat.add_sub_cancel_left, (divmod_lt g c').1,
        (divmod_lt g c').2]
      congr 1; omega
    · have c' : j - s.n.val - s.m.val < s.nx.val := by omega
      simp only [if_neg c, if_neg c2]
      rw [if_neg (by omega), if_neg (by omega), add_assoc _ (g * _), Nat.add_sub_cancel_left, (divmod_lt g c').1,
        (divmod_lt g c').2]
      congr 1; omega

end Sylvanite.Impl
