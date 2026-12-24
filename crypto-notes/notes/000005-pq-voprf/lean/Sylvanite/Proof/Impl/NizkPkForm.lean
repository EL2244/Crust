import Sylvanite.Proof.Impl.NizkPkFormLink
import Sylvanite.Proof.Impl.NizkPkFormSum
import Sylvanite.Proof.Impl.NizkPkFold
import Sylvanite.Proof.Impl.NizkPkGroup
import Sylvanite.Proof.Impl.NizkStmtNtt
/-! One batched form of the key proof. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Math.PkCert KeyLayout
variable {P : Params} {z : zq.Zq} {t : ntt.Ntt} {p : nizk_pk.ParamsPk} {L : KeyLayout P}

/-- The entries of a list of vectors. -/
def mv (q : ℕ) (M : List VecU) (u c : ℕ) : ZMod q := vw q M[u]!.val c

theorem isMat_of_hat {M : List VecU} {a b : ℕ} (hl : M.length = a * b)
    (h : ∀ i < a, ∀ j < b, ∃ x, HatAt L M (i * b + j) x) : IsMat P.q (a * b) P.N M (mv P.q M) :=
  ⟨hl, fun u hu => by
    have hb : 0 < b := Nat.pos_of_mul_pos_left (a := a) (by omega)
    obtain ⟨x, hx⟩ := h (u / b) (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) (u % b) (Nat.mod_lt _ hb)
    rw [Nat.div_add_mod'] at hx
    exact ⟨hx.len, hx.bd, fun _ _ => rfl⟩⟩

theorem exists_col {j : ℕ} (hj : j < nT P) : ∃ c : P.Col, j = c.1 * P.m + c.2 := by
  have hb : 0 < P.m := Nat.pos_of_mul_pos_left (a := P.e + 1) (by unfold nT at hj; omega)
  exact ⟨(⟨j / P.m, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩, ⟨j % P.m, Nat.mod_lt _ hb⟩),
    (Nat.div_add_mod' _ _).symm⟩

theorem root_of (L : KeyLayout P) : L.ψ ^ P.N = -1 := by simpa using slot_pow L.hψ 0

theorem element_weights_spec (h : Zq.WF z P.q) {r N : ℕ} (hN : N % 2 = 0) (gh lk : Slice VecU) {G M}
    (hG : IsMat P.q r N gh.val G) (hM : IsMat P.q r N lk.val M) (hl : r * N ≤ Usize.max) :
    nizk_pk.element_weights z gh lk ⦃ o => IsVec P.q (r * N) o.val
      fun i => G (i / N) (perm N (i % N)) + M (i / N) (perm N (i % N)) ⦄ := by
  unfold nizk_pk.element_weights nizk_pk.element_weights_loop
  have l1 := hG.len
  have l2 := hM.len
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => r - p.2.val)
    (fun p => p.2.val ≤ r ∧ IsVec P.q (p.2.val * N) p.1.val
      fun i => G (i / N) (perm N (i % N)) + M (i / N) (perm N (i % N)))
  · rintro ⟨o, e⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_pk.element_weights_loop.body
    dsimp only
    split
    · have he : e.val < r := by scalar_tac
      have hm : (e.val + 1) * N ≤ r * N := Nat.mul_le_mul_right _ he
      step with idx_spec as ⟨u, hu⟩
      step with idx_spec as ⟨v, hv⟩
      step with nvadd_spec h u.deref v.deref (hu ▸ hG.row _ he).der (hv ▸ hM.row _ he).der as ⟨y, hy⟩
      step with push_folded_spec _ o hy.der h2 hN (by rw [Nat.succ_mul] at hm; omega) as ⟨o1, ho1⟩
      step as ⟨e1, he1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [he1, Nat.succ_mul]
      refine ho1.congr fun i hi => ?_
      unfold glue
      split
      · rfl
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show e.val * N ≤ i by omega)
        rw [Nat.add_sub_cancel_left, (div_pair e.val (j := c) (by omega)).1, (div_pair e.val (j := c) (by omega)).2]
    · have : e.val = r := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, by simpa using IsVec.nil _⟩

theorem rows_le (hp : LayoutRep p L) : L.nr * L.k ≤ 2 ^ 23 := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hp.small
  have hT := nT_le hp
  have hnT : P.n * nT P ≤ 16 * 32 := Nat.mul_le_mul s2 hT
  have hmT : P.m * nT P ≤ 16 * 32 := Nat.mul_le_mul s3 hT
  have hne : ne P = first₂ P + (P.e + 1) := (add_assoc ..).symm
  have b7 : L.go₀ = ne P * P.N := rfl
  have hbo : L.bo₀ ≤ 2 ^ 22 := by
    have : ne P * P.N ≤ 1538 * 1024 := Nat.mul_le_mul (by simp only [hne, first₂, first₁, nT] at *; omega) s1
    have : L.bo₀ ≤ L.yo + L.J + L.k - 1 := Nat.div_mul_le_self _ _
    have : ∀ G, gl P G ≤ P.N := fun G => by unfold gl; split <;> omega
    have := this L.C.g₀; have := this; unfold yo go₂ go₁ at *
    have := ‹∀ G, gl P G ≤ P.N› L.C.g₁; have := ‹∀ G, gl P G ≤ P.N› L.C.g₂; omega
  have hnk : L.nr * L.k ≤ 2 ^ 23 := by
    have : L.nr * L.k ≤ L.bo₂ + bl P L.C.g₂ + L.k - 1 := Nat.div_mul_le_self _ _
    have key : ∀ G : Grp, G.fb ≤ 64 → G.nb ≤ 64 → bl P G ≤ 64 + 512 * 64 := fun G a b => by
      have : gl P G * G.nb ≤ 512 * 64 := Nat.mul_le_mul (by unfold gl; split <;> omega) b
      unfold bl; omega
    have := key _ hp.g₀.fb.2 hp.g₀.nb.2
    have := key _ hp.g₁.fb.2 hp.g₁.nb.2
    have := key _ hp.g₂.fb.2 hp.g₂.nb.2
    unfold bo₂ bo₁ at *; omega
  exact hnk

theorem assemble {q a b j r h bo : ℕ} (hq : 0 < q) {l1 l2 l3 l4 l5 l6 f1 f2 f3 f4 f5 f6} (h1 : IsVec q a l1 f1)
    (h2 : IsVec q b l2 f2) (h3 : IsVec q j l3 f3) (h4 : IsVec q r l4 f4) (h5 : IsVec q h l5 f5)
    (h6 : IsVec q r l6 f6) (hb : a + b + j ≤ bo) : ((l1 ++ l2 ++ l3).resize bo 0#u64).length = bo ∧
    ∃ cf, IsVec q (bo + r + h + r) ((l1 ++ l2 ++ l3).resize bo 0#u64 ++ l4 ++ l5 ++ l6) cf ∧
      (∀ i < a, cf i = f1 i) ∧ (∀ i < b, cf (a + i) = f2 i) ∧ (∀ i < j, cf (a + b + i) = f3 i) ∧
      (∀ i, a + b + j ≤ i → i < bo → cf i = 0) ∧ (∀ i < r, cf (bo + i) = f4 i) ∧
      (∀ i < h, cf (bo + r + i) = f5 i) ∧ ∀ i < r, cf (bo + r + h + i) = f6 i := by
  have w := ((h1.append h2).append h3).resize hq hb
  refine ⟨w.len, _, ((w.append h4).append h5).append h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    split_ifs <;> first | omega | rfl | rw [Nat.add_sub_cancel_left]

set_option maxHeartbeats 1000000 in
theorem pk_form_spec (h : Zq.WF z P.q) (ht : Ntt.Does t z P.q L.C.logN L.ψ) (hp : LayoutRep p L)
    {st : nizk_pk.PkStmt} {K : P.FullKey} (hs : KeyRepPk L st K) (x g0 zv : Slice U64) {xf gf zf}
    (hx : IsVec P.q (L.J + L.nc) x.val xf) (hg : IsVec P.q (ne P * P.N) g0.val gf) (hz : IsVec P.q L.J zv.val zf) :
    nizk_pk.pk_form z t p st x g0 zv ⦃ co tv => ∃ cf : ℕ → ZMod P.q,
      IsVec P.q ((L.nr + (quadTerms L).length) * L.k) co.val cf ∧ tv.val < P.q ∧
      (∀ w, ∑ i ∈ range (L.nr * L.k), cf i * w i =
        ∑ j ∈ range (ne P * P.N), gf j * L.coef (j / P.N) (j % P.N) w + ∑ r ∈ range L.J, xf r * w (L.yo + r) +
        (batch (L.cons K) fun u => xf (L.J + u)).lin w) ∧
      (∀ w, (batch (L.cons K) fun u => xf (L.J + u)).quad w =
        ∑ u ∈ range (quadTerms L).length, ∑ c ∈ range L.k, cf ((L.nr + u) * L.k + c) *
          (((quadTerms L)[u]!).map fun uv => w (uv.1 * L.k + c)).sum) ∧
      (tv.val : ZMod P.q) = ∑ r ∈ range L.J, xf r * zf r + (batch (L.cons K) fun u => xf (L.J + u)).rhs ⦄ := by
  have hA := isMat_of_hat (L := L) hs.len.1 fun i hi j hj => ⟨_, hs.a ⟨i, hi⟩ ⟨j, hj⟩⟩
  have hB := isMat_of_hat (L := L) hs.len.2.1 fun i hi j hj => ⟨_, hs.b ⟨i, hi⟩ ⟨j, hj⟩⟩
  have hU := isMat_of_hat (L := L) hs.len.2.2.1 fun i hi j hj => by
    obtain ⟨c, rfl⟩ := exists_col hj; exact ⟨_, hs.u ⟨i, hi⟩ c⟩
  have hV := isMat_of_hat (L := L) hs.len.2.2.2 fun i hi j hj => by
    obtain ⟨c, rfl⟩ := exists_col hj; exact ⟨_, hs.v ⟨i, hi⟩ c⟩
  have hK : KeyFns L K (mv P.q st.a.val) (mv P.q st.b.val) (mv P.q st.u.val) (mv P.q st.v.val)
      fun c => L.hat c P.tinv :=
    ⟨fun a i => (hs.a a i).val, fun a i => (hs.b a i).val, fun a i => (hs.u a i).val, fun a i => (hs.v a i).val,
      fun _ _ => rfl⟩
  obtain ⟨k0, k1, k2, k3⟩ := batch_keyCons hK xf
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hp.dims
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hp.small
  have hT := nT_le hp
  have hJ := hp.guard.1
  have hmax : L.J + L.nc ≤ Usize.max := hx.len ▸ x.property
  have hmax' : ne P * P.N ≤ Usize.max := hg.len ▸ g0.property
  have hu := usize_max_ge
  have hs0 := s_pos P
  have hnT : P.n * nT P ≤ 16 * 32 := Nat.mul_le_mul s2 hT
  have hmT : P.m * nT P ≤ 16 * 32 := Nat.mul_le_mul s3 hT
  have hne : ne P = first₂ P + (P.e + 1) := (add_assoc ..).symm
  have hneN : ne P * P.N = first₂ P * P.N + (P.e + 1) * P.N := by rw [hne, add_mul]
  have hdN : P.N / P.s = P.d := by rw [P.hN, Nat.mul_div_cancel_left _ hs0]
  have hdle : P.d ≤ P.N := hdN ▸ Nat.div_le_self _ _
  have hoff : offCount P.s ((P.e + 1) * P.N) = (P.e + 1) * (P.N - P.d) := by
    have := offCount_mul hs0 ((P.e + 1) * P.d)
    rw [show (P.e + 1) * P.d * P.s = (P.e + 1) * P.N by rw [P.hN]; ring] at this
    rw [Nat.mul_sub]; omega
  have oU : offU L = L.J + (P.e + 1) * (P.N - P.d) := by rw [offU, hoff]
  have oV : offV L = offU L + P.n * nT P * P.N := rfl
  have oG : offG L = offV L + P.m * nT P * P.N := rfl
  have oB : offB L = offG L + (grpAll L).length := rfl
  have q48 := h.lt48
  unfold nizk_pk.pk_form
  have : p.tau.val * p.m.val ≤ Usize.max := by rw [d4, d5]; exact hT.trans (by omega)
  step as ⟨cols, hc⟩
  rw [d4, d5] at hc
  change cols.val = nT P at hc
  step as ⟨i, hi⟩
  rw [d1, d2, hdN] at hi
  step as ⟨i1, hi1⟩
  have : p.tau.val * i1.val ≤ Usize.max := by rw [d5, hi1, d1, hi]; omega
  step as ⟨i2, hi2⟩
  rw [d5, hi1, d1, hi] at hi2
  step as ⟨ou, hou⟩
  have hou' : ou.val = offU L := by omega
  have : p.n.val * cols.val ≤ Usize.max := by rw [d3, hc]; omega
  step as ⟨i3, hi3⟩
  rw [d3, hc] at hi3
  have : i3.val * p.deg.val ≤ Usize.max := by rw [d1, hi3]; omega
  step as ⟨i4, hi4⟩
  rw [d1, hi3] at hi4
  step as ⟨ov, hov⟩
  have hov' : ov.val = offV L := by omega
  have : p.m.val * cols.val ≤ Usize.max := by rw [d4, hc]; omega
  step as ⟨i5, hi5⟩
  rw [d4, hc] at hi5
  have : i5.val * p.deg.val ≤ Usize.max := by rw [d1, hi5]; omega
  step as ⟨i6, hi6⟩
  rw [d1, hi5] at hi6
  step as ⟨og, hog⟩
  have hog' : og.val = offG L := by omega
  step with to_vec_u64 as ⟨g, hg1⟩
  step with deref_mut_spec as ⟨s, back, hs1, hback⟩
  step as ⟨i7, hi7⟩
  have hi7' : i7.val = first₂ P := by omega
  have : i7.val * p.deg.val ≤ Usize.max := by rw [d1, hi7']; omega
  step as ⟨i8, hi8⟩
  rw [d1, hi7'] at hi8
  have : p.tau.val * p.deg.val ≤ Usize.max := by rw [d1, d5]; omega
  step as ⟨i9, hi9⟩
  rw [d1, d5] at hi9
  have lx := hx.len
  step with range_spec x p.guard.rows ou (by omega) (by omega) as ⟨s1', hs1'⟩
  have v1 := hs1' ▸ hx.slice (lo := p.guard.rows.val) (hi := ou.val) (by omega)
  step with add_off_subring_spec h s s1' i8 i9 p.s (by rw [hs1, hg1]; exact hg) v1 (by omega) (by omega)
    (by rw [d2, hi9]; omega) as ⟨s2', hs2⟩
  rw [hi8, hi9, d2, hJ] at hs2
  have hq := h.q_eq
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  have hodd : P.q % 2 = 1 := by rcases h.ok with ⟨a, -⟩ | ⟨a, -⟩ <;> omega
  have hq3 : 2 < P.q := by rcases h.ok with ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> omega
  step with mul_spec h p.hinv i11 hp.hinv.1 (by omega) as ⟨i12, hi12, hi12'⟩
  have hinv : (i12.val : ZMod P.q) = (P.N : ZMod P.q)⁻¹ := by
    have e2 : ((i11.val * 2 : ℕ) : ZMod P.q) = 1 := by
      rw [show i11.val * 2 = P.q + 1 by omega]; simp
    refine eq_inv_of_mul_eq_one_left ?_
    rw [hi12', show (P.N : ZMod P.q) = ((2 * (P.N / 2) : ℕ) : ZMod P.q) by rw [← hp.ok.even]]
    have := hp.hinv.2
    push_cast at e2 ⊢
    linear_combination (i11.val * 2 : ZMod P.q) * this + e2
  step with nvscale_spec h (back s2').deref i12 (by rw [deref_val, hback]; exact hs2) (by omega) as ⟨v, hv⟩
  have nok : NttOk z t P.q P.N L.C.logN L.ψ := ⟨Fact.out, h, hp.ok.pow, root_of L, ht⟩
  step with ntt_many_spec nok v.deref p.deg p.nel true d1 (by rw [d6]; exact hv.der) as ⟨gh, hgh⟩
  rw [HatRows, d6, hinv] at hgh
  replace hgh := hgh.congr fun e _ c _ => nv_conj (root_of L) _ e c
  step with cut_spec x ou i3 p.deg hx (by rw [d1, hi3]; omega) as ⟨xu, hxu⟩
  step with cut_spec x ov i5 p.deg hx (by rw [d1, hi5]; omega) as ⟨xv, hxv⟩
  rw [d1, hi3, hou'] at hxu
  rw [d1, hi5, hov'] at hxv
  step with group_forms_spec h ht hp x og hx (by omega) as ⟨gr, bt, qd, f, f1, f2, f3, f4, f5, f6, f7, f8⟩
  rw [hog'] at f5 f6 f7 f8
  have hnc := hp.nc
  step with range_spec x f.used p.nc (by omega) (by omega) as ⟨dl, hdl⟩
  have vd : IsVec P.q (L.nr * L.k - L.bo₀) dl.val fun i => xf (offB L + i) := by
    have := hdl ▸ hx.slice (lo := f.used.val) (hi := p.nc.val) (by omega)
    rw [f5] at this
    exact this.cast (by omega)
  step with link_spec h hp xu.deref xv.deref hA hB hs.tinv hxu.der hxv.der as ⟨lk, hlk⟩
  step with element_weights_spec h (by have := hp.ok.even; omega) gh.deref lk.deref hgh.der hlk.der hmax' as ⟨co, hco⟩
  have b1 := L.go₀_le_bo₀
  have b2 := L.le_bo₀
  have b3 := L.bo₀_le
  have b4 := L.bits_le
  have b5 : L.go₀ ≤ L.yo := by unfold yo go₂ go₁; omega
  have b6 : L.bo₀ ≤ L.bo₂ := by unfold bo₂ bo₁; omega
  have b7 : L.go₀ = ne P * P.N := rfl
  have hnk := rows_le hp
  have l0 := hco.len
  have l1 := f1.len
  have l2 := f3.len
  have l3 := vd.len
  step with extend_u64 co f.gram.deref (by rw [deref_val]; omega) as ⟨co1, e1⟩
  rw [deref_val] at e1
  step with range_spec x 0#usize p.guard.rows (by simp) (by omega) as ⟨s10, hs10⟩
  have vJ : IsVec P.q L.J s10.val xf := by
    have := hs10 ▸ hx.slice (lo := (0#usize : Usize).val) (hi := p.guard.rows.val) (by omega)
    simpa [hJ] using this
  have l4 := vJ.len
  step with extend_u64 co1 s10 (by rw [e1, List.length_append]; omega) as ⟨co2, e2⟩
  step with alloc.vec.Vec.resize_spec as ⟨co3, e3⟩
  have ld : (Slice.len dl).val = L.nr * L.k - L.bo₀ := by simpa using vd.len
  step with placed_spec h f.bits.deref 0#usize (Slice.len dl) f2.der (by rw [ld]; simp; omega) as ⟨v2, hv2⟩
  rw [ld] at hv2
  step with nvsub_spec h v2.deref dl hv2.der vd as ⟨v3, hv3⟩
  rw [e2, e1, hp.bo] at e3
  obtain ⟨l5, cf, w6, c1, c2, c3, c4, c5, q6, q7⟩ := assemble h.pos hco f1 vJ hv3 f3 vd (bo := L.bo₀) (by omega)
  rw [← e3] at l5 w6
  have l6 := hv3.len
  step with extend_u64 co3 v3.deref (by rw [deref_val]; omega) as ⟨co4, e4⟩
  rw [deref_val] at e4
  step with extend_u64 co4 f.quad.deref (by rw [deref_val, e4, List.length_append]; omega) as ⟨co5, e5⟩
  rw [deref_val] at e5
  step with extend_u64 co5 dl (by rw [e5, e4, List.length_append, List.length_append]; omega) as ⟨co6, e6⟩
  rw [← e4, ← e5, ← e6] at w6
  step with dot_all_spec h xu.deref st.u.deref hxu.der hU.der (by omega) as ⟨t1, ht1, ht1'⟩
  step with dot_all_spec h xv.deref st.v.deref hxv.der hV.der (by omega) as ⟨t2, ht2, ht2'⟩
  step with add_spec h t1 t2 ht1 ht2 as ⟨tl, htl, htl'⟩
  step with dot_isVec h s10 zv vJ hz le_rfl (by omega) as ⟨t3, ht3, ht3'⟩
  step with add_spec h t3 tl ht3 htl as ⟨t4, ht4, ht4'⟩
  step with add_spec h t4 f.t ht4 f4 as ⟨t5, ht5, ht5'⟩
  rw [Nat.add_sub_cancel' b3] at w6 q6 q7
  refine ⟨cf, w6.cast (quad_sum hp.ok cf qd _ 0 q6 q7).1.symm, ht5, fun w => ?_, fun w => ?_, ?_⟩
  · rw [k1, f6]
    exact lin_sum' hp.ok cf w gf (fun u => xf (L.J + u)) gr bt xf (fun u => xf (offB L + u)) _ _ (by omega)
      (fun _ _ => rfl) c1 c2 c3 c4
      fun i hi => by simpa using c5 i hi
  · rw [k2, f7, (quad_sum hp.ok cf qd _ w q6 q7).2]
  · rw [ht5', ht4', htl', ht3', ht1', ht2', k3, f8, add_assoc]

end Sylvanite.Impl
