import Sylvanite.Proof.Impl.NizkPkFormMath
import Sylvanite.Proof.Impl.NizkVecF
import Sylvanite.Gen.NizkPk
/-! The helpers of `pk_form` for the linear constraints. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk KeyLayout
variable {q : ℕ} {z : zq.Zq}

theorem grid_lt {a b i j : ℕ} (hi : i < a) (hj : j < b) : i * b + j < a * b :=
  calc i * b + j < (i + 1) * b := by rw [Nat.succ_mul]; omega
    _ ≤ a * b := Nat.mul_le_mul_right _ hi

theorem IsVec.der {n f} {v : VecU} (h : IsVec q n v.val f) : IsVec q n v.deref.val f := by rwa [deref_val]
theorem IsMat.der {r c f} {v : alloc.vec.Vec VecU} (h : IsMat q r c v.val f) : IsMat q r c v.deref.val f := by
  rwa [deref_val]

theorem add_off_subring_spec (h : Zq.WF z q) (g x : Slice U64) (off len s : Usize) {n nx f xf}
    (hg : IsVec q n g.val f) (hx : IsVec q nx x.val xf) (hs : 0 < s.val) (hl : off.val + len.val ≤ n)
    (hn : offCount s.val len.val ≤ nx) :
    nizk_pk.add_off_subring z g off len s x ⦃ r => IsVec q n r.val fun i =>
      f i + if off.val ≤ i ∧ i < off.val + len.val ∧ ¬ s.val ∣ i - off.val
        then xf (offCount s.val (i - off.val)) else 0 ⦄ := by
  unfold nizk_pk.add_off_subring nizk_pk.add_off_subring_loop
  apply loop.spec_decr_nat (fun (p : Slice U64 × Usize × Usize) => len.val - p.2.2.val)
    (fun p => p.2.2.val ≤ len.val ∧ p.2.1.val = offCount s.val p.2.2.val ∧ IsVec q n p.1.val fun i =>
      f i + if off.val ≤ i ∧ i < off.val + p.2.2.val ∧ ¬ s.val ∣ i - off.val
        then xf (offCount s.val (i - off.val)) else 0)
  · rintro ⟨a, o, j⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold nizk_pk.add_off_subring_loop.body
    have la := h3.len
    have lx := hx.len
    have : n ≤ Usize.max := la ▸ a.property
    have : nx ≤ Usize.max := lx ▸ x.property
    split
    · have hj : j.val < len.val := by scalar_tac
      step as ⟨i, hi⟩
      have hc := offCount_succ s.val j.val
      have hm := offCount_mono s.val (Nat.succ_le_of_lt hj)
      split
      · have hd : ¬ s.val ∣ j.val := by
          rw [Nat.dvd_iff_mod_eq_zero, ← hi]; scalar_tac
        rw [if_neg hd] at hc
        simp only [Nat.succ_eq_add_one] at hm
        step as ⟨i1, hi1⟩
        step with idx_spec as ⟨u, hu⟩
        step with idx_spec as ⟨v, hv⟩
        have hu' := hu ▸ h3.get (i := i1.val) (by omega)
        have hv' := hv ▸ hx.get (i := o.val) (by omega)
        step with add_spec h u v hu'.1 hv'.1 as ⟨y, hy, hy'⟩
        step with upd_spec as ⟨a1, ha1⟩
        step as ⟨o1, ho1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, by rw [hj1]; omega, ?_, by omega⟩
        rw [ha1]
        refine (h3.set (i := i1.val) (by omega) hy).congr fun k _ => ?_
        by_cases e : k = i1.val
        · rw [if_pos e, hy', hu'.2, hv'.2, e, hi1, if_neg (by omega), Nat.add_sub_cancel_left,
            if_pos ⟨by omega, by omega, hd⟩, h2, add_zero]
        · rw [if_neg e]; congr 1
          exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨a, by omega, c⟩, fun ⟨a, b, c⟩ => ⟨a, by omega, c⟩⟩ rfl rfl
      · have hd : s.val ∣ j.val := by
          rw [Nat.dvd_iff_mod_eq_zero, ← hi]; scalar_tac
        rw [if_pos hd] at hc
        step as ⟨j1, hj1⟩
        refine ⟨by omega, by rw [hj1]; omega, h3.congr fun k _ => ?_, by omega⟩
        congr 1
        refine if_congr ⟨fun ⟨a, b, c⟩ => ⟨a, by omega, c⟩, fun ⟨a, b, c⟩ => ⟨a, ?_, c⟩⟩ rfl rfl
        by_contra hb
        exact c (by rw [show k - off.val = j.val by omega]; exact hd)
    · have : j.val = len.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h3
  · exact ⟨by simp, by simp [offCount], hg.congr fun i _ => by
      rw [if_neg (by simp only [UScalar.ofNatCore_val_eq]; omega), add_zero]⟩

theorem mac_column_spec (h : Zq.WF z q) {acc : zq.AccVec} {N k r : ℕ} {f M X} (mat x : Slice VecU)
    (l w cols j : Usize) (ha : AccVec.Rep q acc N k f) (hM : IsMat q (r * w.val) N mat.val M)
    (hX : IsMat q (w.val * cols.val) N x.val X) (hl : l.val < r) (hj : j.val < cols.val) (hk : k + w.val ≤ 2 ^ 15) :
    nizk_pk.mac_column z acc mat l w x cols j ⦃ a => AccVec.Rep q a N (k + w.val) fun c =>
      f c + ∑ i ∈ range w.val, M (l.val * w.val + i) c * X (i * cols.val + j.val) c ⦄ := by
  unfold nizk_pk.mac_column nizk_pk.mac_column_loop
  apply loop.spec_decr_nat (fun (p : zq.AccVec × Usize) => w.val - p.2.val)
    (fun p => p.2.val ≤ w.val ∧ AccVec.Rep q p.1 N (k + p.2.val) fun c =>
      f c + ∑ i ∈ range p.2.val, M (l.val * w.val + i) c * X (i * cols.val + j.val) c)
  · rintro ⟨a, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_pk.mac_column_loop.body
    have l1 := hM.len
    have l2 := hX.len
    have := mat.property
    have := x.property
    split
    · have hi : i.val < w.val := by scalar_tac
      have b1 := grid_lt hl hi
      have b2 := grid_lt hi hj
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with idx_spec as ⟨u, hu⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step with idx_spec as ⟨v, hv⟩
      have hu' := hu ▸ hM.row i2.val (by omega)
      have hv' := hv ▸ hX.row i4.val (by omega)
      step with mac_isVec h h2 (by omega) u.deref v.deref hu'.der hv'.der as ⟨a1, ha1⟩
      step as ⟨i5, hi5⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi5, ← add_assoc]
      exact ha1.congr fun c _ => by rw [sum_range_succ, hi2, hi1, hi4, hi3, add_assoc]
    · have : i.val = w.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, by simpa using ha⟩

theorem dot_all_spec (h : Zq.WF z q) (x v : Slice VecU) {r N X V} (hX : IsMat q r N x.val X)
    (hV : IsMat q r N v.val V) (hN : N ≤ 2 ^ 15) :
    nizk_pk.dot_all z x v ⦃ s => s.val < q ∧
      (s.val : ZMod q) = ∑ i ∈ range r, ∑ c ∈ range N, X i c * V i c ⦄ := by
  unfold nizk_pk.dot_all nizk_pk.dot_all_loop
  apply loop.spec_decr_nat (fun (p : U64 × Usize) => r - p.2.val)
    (fun p => p.2.val ≤ r ∧ p.1.val < q ∧ (p.1.val : ZMod q) = ∑ i ∈ range p.2.val, ∑ c ∈ range N, X i c * V i c)
  · rintro ⟨a, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold nizk_pk.dot_all_loop.body
    have l1 := hX.len
    have l2 := hV.len
    dsimp only
    split
    · have hi : i.val < r := by scalar_tac
      step with idx_spec as ⟨u, hu⟩
      step with idx_spec as ⟨y, hy⟩
      step with dot_isVec h u.deref y.deref (hu ▸ hX.row _ hi).der (hy ▸ hV.row _ hi).der le_rfl hN as ⟨d, hd, hd'⟩
      step with add_spec h a d h2 hd as ⟨s, hs, hs'⟩
      step as ⟨i1, hi1⟩
      exact ⟨by omega, hs, by rw [hs', hi1, sum_range_succ, h3, hd'], by omega⟩
    · have : i.val = r := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨h2, this ▸ h3⟩
  · exact ⟨by simp, h.pos, by simp⟩

variable {P : Params} {p : nizk_pk.ParamsPk} {L : KeyLayout P} {st : nizk_pk.PkStmt}
  {Af Bf X Y : ℕ → ℕ → ZMod P.q} {tf : ℕ → ZMod P.q}

theorem nT_le (hp : LayoutRep p L) : nT P ≤ 32 := by
  obtain ⟨-, -, h1, h2, -⟩ := hp.small
  exact Nat.mul_le_mul (show P.e + 1 ≤ 2 by omega) h1

theorem link_r_spec (h : Zq.WF z P.q) (hp : LayoutRep p L) (xu xv : Slice VecU)
    (hA : IsMat P.q (P.n * P.n) P.N st.a.val Af) (hB : IsMat P.q (P.n * P.m) P.N st.b.val Bf)
    (hX : IsMat P.q (P.n * nT P) P.N xu.val X) (hY : IsMat P.q (P.m * nT P) P.N xv.val Y) :
    nizk_pk.link_r z p st xu xv ⦃ o => IsMat P.q (P.n * nT P) P.N o.val (linkF P Af Bf X Y tf) ⦄ := by
  obtain ⟨d1, -, d3, d4, d5, -⟩ := hp.dims
  obtain ⟨-, s2, s3, -⟩ := hp.small
  have hT := nT_le hp
  have hnT : P.n * nT P ≤ 16 * 32 := Nat.mul_le_mul s2 hT
  have := usize_max_ge
  unfold nizk_pk.link_r
  step as ⟨cols, hc⟩
  rw [d4, d5] at hc
  change cols.val = nT P at hc
  unfold nizk_pk.link_r_loop
  apply loop.spec_decr_nat (fun (s : alloc.vec.Vec VecU × Usize) => P.n * nT P - s.2.val)
    (fun s => s.2.val ≤ P.n * nT P ∧ IsMat P.q s.2.val P.N s.1.val (linkF P Af Bf X Y tf))
  · rintro ⟨o, e⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_pk.link_r_loop.body
    have : p.n.val * cols.val ≤ Usize.max := by rw [d3, hc]; omega
    step as ⟨i3, hi3⟩
    rw [d3, hc] at hi3
    split
    · have he : e.val < P.n * nT P := by scalar_tac
      have hpos : 0 < nT P := Nat.pos_of_mul_pos_left (a := P.n) (by omega)
      step with AccVec.new_spec P.q as ⟨acc, ha⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      rw [hc] at hi4 hi5
      have b4 : i4.val < P.n := by rw [hi4]; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact he)
      have b5 : i5.val < cols.val := by rw [hi5, hc]; exact Nat.mod_lt _ hpos
      rw [d1] at ha
      step with mac_column_spec h st.a.deref xu i4 p.n cols i5 ha (by rw [d3]; exact hA.der) (by rw [d3, hc]; exact hX) b4 b5
        (by omega) as ⟨a1, ha1⟩
      step with mac_column_spec h st.b.deref xv i4 p.m cols i5 ha1 (by rw [d4]; exact hB.der) (by rw [d4, hc]; exact hY) b4 b5
        (by omega) as ⟨a2, ha2⟩
      step with finish_isVec h ha2 (by omega) as ⟨v, hv⟩
      have := h2.len
      step as ⟨o1, ho1⟩
      step as ⟨e1, he1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [he1, ho1]
      exact h2.push (hv.congr fun c _ => by rw [linkF, if_pos he, d3, d4, hc, hi4, hi5, zero_add])
    · have : e.val = P.n * nT P := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, IsMat.nil _ _⟩

theorem link_k_spec (h : Zq.WF z P.q) (hp : LayoutRep p L) (tinv : Slice U64) (xv : Slice VecU) (b : Usize)
    (ht : IsVec P.q P.N tinv.val tf) (hY : IsMat P.q (P.m * nT P) P.N xv.val Y) (hb : b.val < P.e + 1) :
    nizk_pk.link_k z p tinv xv b ⦃ o => IsVec P.q P.N o.val fun c =>
      ∑ i ∈ range P.m, tf c * Y (i * nT P + b.val * P.m + i) c ⦄ := by
  obtain ⟨d1, -, d3, d4, d5, -⟩ := hp.dims
  obtain ⟨-, s2, s3, -⟩ := hp.small
  have hT := nT_le hp
  have := usize_max_ge
  unfold nizk_pk.link_k
  step with AccVec.new_spec P.q as ⟨acc, ha⟩
  rw [d1] at ha
  have key : nizk_pk.link_k_loop z p.m p.tau tinv xv b acc 0#usize ⦃ a => AccVec.Rep P.q a P.N P.m fun c =>
      ∑ i ∈ range P.m, tf c * Y (i * nT P + b.val * P.m + i) c ⦄ := by
    unfold nizk_pk.link_k_loop
    apply loop.spec_decr_nat (fun (s : zq.AccVec × Usize) => P.m - s.2.val)
      (fun s => s.2.val ≤ P.m ∧ AccVec.Rep P.q s.1 P.N s.2.val fun c =>
        ∑ i ∈ range s.2.val, tf c * Y (i * nT P + b.val * P.m + i) c)
    · rintro ⟨a, i⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      unfold nizk_pk.link_k_loop.body
      have l2 := hY.len
      have := xv.property
      split
      · have hi : i.val < P.m := by scalar_tac
        have b1 : b.val * P.m + i.val < nT P := grid_lt hb hi
        have b2 := grid_lt hi b1
        step as ⟨i3, hi3⟩
        rw [d4, d5] at hi3
        change i3.val = nT P at hi3
        have : i.val * i3.val ≤ Usize.max := by rw [hi3]; omega
        have : b.val * p.m.val ≤ Usize.max := by rw [d4]; omega
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        rw [hi3] at hi4
        rw [d4] at hi5
        step as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        step with idx_spec as ⟨v, hv⟩
        step with mac_isVec h h2 (by omega) tinv v.deref ht (hv ▸ hY.row i7.val (by omega)).der as ⟨a1, ha1⟩
        step as ⟨i8, hi8⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi8]
        exact ha1.congr fun c _ => by rw [sum_range_succ, hi7, hi6, hi4, hi5]
      · have : i.val = P.m := by scalar_tac
        simp only [WP.spec_ok]
        exact this ▸ h2
    · exact ⟨by simp, by simpa using ha⟩
  step with key as ⟨a, ha'⟩
  exact finish_isVec h ha' (by omega)

theorem link_spec (h : Zq.WF z P.q) (hp : LayoutRep p L) (xu xv : Slice VecU)
    (hA : IsMat P.q (P.n * P.n) P.N st.a.val Af) (hB : IsMat P.q (P.n * P.m) P.N st.b.val Bf)
    (ht : IsVec P.q P.N st.tinv.val tf)
    (hX : IsMat P.q (P.n * nT P) P.N xu.val X) (hY : IsMat P.q (P.m * nT P) P.N xv.val Y) :
    nizk_pk.link z p st xu xv ⦃ o => IsMat P.q (ne P) P.N o.val (linkF P Af Bf X Y tf) ⦄ := by
  obtain ⟨-, -, -, -, d5, -⟩ := hp.dims
  obtain ⟨-, s2, s3, s4, -⟩ := hp.small
  have hT := nT_le hp
  have hnT : P.n * nT P ≤ 16 * 32 := Nat.mul_le_mul s2 hT
  have hmT : P.m * nT P ≤ 16 * 32 := Nat.mul_le_mul s3 hT
  have e1 : first₁ P = P.n * nT P + P.n * nT P := rfl
  have e2 : first₂ P = first₁ P + P.m * nT P := rfl
  have := usize_max_ge
  unfold nizk_pk.link
  step with link_r_spec (tf := tf) h hp xu xv hA hB hX hY as ⟨o, ho⟩
  have := ho.len
  have := hX.len
  have := hY.len
  step with extend_rows as ⟨o1, ho1⟩
  step with extend_rows as ⟨o2, ho2⟩
  have h0 : IsMat P.q (first₂ P) P.N o2.val (linkF P Af Bf X Y tf) := by
    rw [ho2, ho1]
    refine ((ho.append hX).append hY).congr fun i hi c _ => ?_
    unfold linkF
    split_ifs <;> first | rfl | omega
  unfold nizk_pk.link_loop
  apply loop.spec_decr_nat (fun (s : alloc.vec.Vec VecU × Usize) => P.e + 1 - s.2.val)
    (fun s => s.2.val ≤ P.e + 1 ∧ IsMat P.q (first₂ P + s.2.val) P.N s.1.val (linkF P Af Bf X Y tf))
  · rintro ⟨o, b⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_pk.link_loop.body
    split
    · have hb : b.val < P.e + 1 := by scalar_tac
      step with link_k_spec h hp st.tinv.deref xv b ht.der hY hb as ⟨v, hv⟩
      have := h2.len
      step as ⟨o1, ho1⟩
      step as ⟨b1, hb1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hb1, ho1, ← add_assoc]
      exact h2.push (hv.congr fun c _ => by
        rw [linkF, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left])
    · have : b.val = P.e + 1 := by scalar_tac
      simp only [WP.spec_ok]
      exact (this ▸ h2).cast (add_assoc ..) rfl
  · exact ⟨by simp, h0⟩

end Sylvanite.Impl
