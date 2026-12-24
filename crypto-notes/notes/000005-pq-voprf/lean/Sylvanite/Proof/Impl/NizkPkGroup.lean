import Sylvanite.Proof.Impl.NizkPkFold
import Sylvanite.Proof.Impl.NizkPkGroupMath
import Sylvanite.Proof.Impl.NizkVecF
import Sylvanite.Proof.Impl.ZqMul
import Sylvanite.Gen.NizkPk
/-! The part of a batched form that comes from the norm groups. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Math.PkCert KeyLayout

section
variable {q : ℕ} {z : zq.Zq}

theorem push_doubles_spec (h : Zq.WF z q) (x : U64) (nb : Usize) (out : VecU) (hx : x.val < q)
    (hl : out.val.length + nb.val ≤ Usize.max) :
    nizk_pk.push_doubles z x nb out ⦃ r => ∃ e, r.val = out.val ++ e ∧
      IsVec q nb.val e fun u => 2 ^ u * (x.val : ZMod q) ⦄ := by
  unfold nizk_pk.push_doubles nizk_pk.push_doubles_loop
  apply loop.spec_decr_nat (fun (p : VecU × U64 × Usize) => nb.val - p.2.2.val)
    (fun p => p.2.2.val ≤ nb.val ∧ p.2.1.val < q ∧ (p.2.1.val : ZMod q) = 2 ^ p.2.2.val * x.val ∧
      ∃ e, p.1.val = out.val ++ e ∧ IsVec q p.2.2.val e fun u => 2 ^ u * (x.val : ZMod q))
  · rintro ⟨o, v, i⟩ ⟨h1, h2, h3, e, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold nizk_pk.push_doubles_loop.body
    split
    · have hi : i.val < nb.val := by scalar_tac
      have : o.val.length < Usize.max := by rw [h4, List.length_append, h5.len]; omega
      step as ⟨o1, ho1⟩
      step with add_spec h as ⟨v1, hv, hv'⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, hv, by rw [hv', h3, hi1]; ring, ⟨e ++ [v], by rw [ho1, h4, List.append_assoc], ?_⟩, by omega⟩
      rw [hi1]; exact h5.push h2 h3
    · simp only [WP.spec_ok]
      have : i.val = nb.val := by scalar_tac
      exact ⟨e, h4, this ▸ h5⟩
  · exact ⟨by simp, hx, by simp, [], by simp, by simpa using IsVec.nil _⟩

theorem push_all_doubles_spec (h : Zq.WF z q) (xs : Slice U64) (nb : Usize) (out : VecU) {n f}
    (hx : IsVec q n xs.val f) (hl : out.val.length + n * nb.val ≤ Usize.max) :
    nizk_pk.push_all_doubles z xs nb out ⦃ r => ∃ e, r.val = out.val ++ e ∧
      IsVec q (n * nb.val) e fun p => 2 ^ (p % nb.val) * f (p / nb.val) ⦄ := by
  unfold nizk_pk.push_all_doubles nizk_pk.push_all_doubles_loop
  have l := hx.len
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => n - p.2.val)
    (fun p => p.2.val ≤ n ∧ ∃ e, p.1.val = out.val ++ e ∧
      IsVec q (p.2.val * nb.val) e fun p => 2 ^ (p % nb.val) * f (p / nb.val))
  · rintro ⟨o, i⟩ ⟨h1, e, h4, h5⟩
    dsimp only at h1 h4 h5 ⊢
    unfold nizk_pk.push_all_doubles_loop.body
    dsimp only
    split
    · have hi : i.val < n := by scalar_tac
      have hm : (i.val + 1) * nb.val ≤ n * nb.val := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, Nat.one_mul] at hm
      step with idx_spec as ⟨x, hx'⟩
      have hg := hx' ▸ hx.get hi
      step with push_doubles_spec h x nb o hg.1 (by rw [h4, List.length_append, h5.len]; omega) as ⟨e', o1, ho1, he⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ⟨e ++ e', by rw [ho1, h4, List.append_assoc], ?_⟩, by omega⟩
      rw [hi1, Nat.add_mul, Nat.one_mul]
      refine h5.extend he fun j hj => ?_
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, hg.2]
      rfl
    · simp only [WP.spec_ok]
      have : i.val = n := by scalar_tac
      exact ⟨e, h4, this ▸ h5⟩
  · exact ⟨by simp, [], by simp, by simpa using IsVec.nil _⟩

end

variable {P : Params} {z : zq.Zq} {t : ntt.Ntt} {p : nizk_pk.ParamsPk} {L : KeyLayout P}

theorem half_facts (h : Zq.WF z P.q) (ok : L.Ok) (hs : P.N ≤ 1024) :
    0 < P.N / 2 ∧ ((P.N / 2 : ℕ) : ZMod P.q) ≠ 0 ∧ (P.N : ZMod P.q) ≠ 0 ∧ (2 : ZMod P.q) ≠ 0 := by
  have := ok.even
  have := NeZero.ne P.N
  have hq : 2 ^ 27 < P.q := by have := h.ok; unfold QOk at this; omega
  have ne : ∀ a : ℕ, 0 < a → a ≤ 1024 → (a : ZMod P.q) ≠ 0 := fun a h1 h2 e =>
    absurd (Nat.le_of_dvd h1 ((ZMod.natCast_eq_zero_iff _ _).1 e)) (by omega)
  exact ⟨by omega, ne _ (by omega) (by omega), ne _ (by omega) hs, by exact_mod_cast ne 2 (by omega) (by omega)⟩

theorem gram_weights_spec (h : Zq.WF z P.q) (ht : Ntt.Does t z P.q L.C.logN L.ψ) (ok : L.Ok)
    (hs : P.N ≤ 1024) (al : Slice U64) {f} (ha : IsVec P.q (P.N / 2) al.val f) :
    nizk_pk.gram_weights z t al ⦃ r => IsVec P.q (P.N / 2) r.val (gramW L f) ⦄ := by
  obtain ⟨h0, hh, hN, h2⟩ := half_facts h ok hs
  have he := ok.even
  have l := ha.len
  have hq : 2 ^ 27 < P.q := by have := h.ok; unfold QOk at this; omega
  have um := usize_max_ge
  unfold nizk_pk.gram_weights
  dsimp only
  step with to_vec_u64 as ⟨b, hb⟩
  step with reversed_spec al ha as ⟨v, hv⟩
  step with extend_u64 b v.deref (by rw [val_deref, hb, l, hv.len]; omega) as ⟨b1, hb1⟩
  step with deref_mut_spec as ⟨s1, back, hs1, hback⟩
  have hb' : IsVec P.q P.N s1.val (glue (P.N / 2) f fun i => f (P.N / 2 - 1 - i)) := by
    rw [hs1, hb1, hb, val_deref]; exact (ha.glue hv).cast (by omega)
  step with ht.inv s1 1 (fun _ => invC L (glue (P.N / 2) f fun i => f (P.N / 2 - 1 - i)))
    (by rw [hb'.len, ← ok.pow, mul_one]) hb'.bd (fun i hi l hl => by
      obtain rfl : l = 0 := by omega
      rw [← ok.pow] at hi ⊢
      rw [mul_one, add_zero, hb'.val i hi]; exact invC_eval L ok _ hi) as ⟨s2, l2, bd2, v2⟩
  have hc : IsVec P.q P.N (back s2).val (invC L (glue (P.N / 2) f fun i => f (P.N / 2 - 1 - i))) := by
    rw [hback]
    exact ⟨l2.trans hb'.len, bd2, fun j hj => by simpa using v2 j (ok.pow ▸ hj) 0 one_pos⟩
  have ll : al.len.val = P.N / 2 := by simp [l]
  step with vrange_spec (back s2) 0#usize al.len (by simp) (by rw [hc.len, ll]; omega) as ⟨s3, hs3⟩
  have h3 := hs3 ▸ hc.slice (lo := (0#usize).val) (hi := al.len.val) (by omega)
  step as ⟨i, hi⟩
  have hi' : i.val = P.N / 2 := by rw [hi, UScalar.cast_val_eq, ll]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  step as ⟨i1, hi1⟩
  step with nvscale_spec h s3 i1 h3 (by omega) as ⟨o, ho⟩
  step with vidx_spec (back s2) 0#usize (by have := hc.len; simp only [alloc.vec.Vec.length]; rw [this]; exact by simpa using Nat.pos_of_ne_zero (NeZero.ne _)) as ⟨i2, hi2⟩
  have g2 := hi2 ▸ hc.get (i := (0#usize).val) (by simp; omega)
  step as ⟨i3, hi3⟩
  have hi3' : i3.val = P.N / 2 := by rw [hi3, ← hi, hi']
  step with mul_spec h i2 i3 g2.1 (by omega) as ⟨i4, b4, h4⟩
  have lo := ho.len
  step with vget_mut_spec o 0#usize (by simp at lo ⊢; omega) as ⟨y, bk, _, hbk⟩
  rw [hbk]
  refine ((ho.set (i := (0#usize).val) (by simp; omega) b4).cast (by simp [l])).congr fun j hj => ?_
  have key := invC_sym L ok hN f
  have eN : (P.N : ZMod P.q) = 2 * (P.N / 2 : ℕ) := by exact_mod_cast congrArg Nat.cast he
  unfold gramW
  by_cases hj0 : j = 0
  · subst hj0
    have := key 0
    simp only [pow_zero, ← sum_mul] at this
    rw [if_pos (by simp), if_pos rfl, h4, g2.2, hi3']
    apply mul_left_cancel₀ h2
    rw [eN] at this
    simp only [show (0#usize).val = 0 from rfl]
    linear_combination this
  · rw [if_neg (by simpa using hj0), if_neg hj0, ← key j, hi1, hi', eN]
    simp

theorem group_form_step (h : Zq.WF z P.q) (ht : Ntt.Does t z P.q L.C.logN L.ψ) (hp : LayoutRep p L)
    (x : Slice U64) {n xf} (hx : IsVec P.q n x.val xf) (hf A B Q : _) (T : U64) (o i : Usize) {G a c}
    (hh : hf.val = P.N / 2) (hi : i.val < 3) (hg : GroupRep P p.groups.val[i.val]! p.bd.val[i.val]!.val G a c)
    (ho : o.val + gLen P G ≤ n) (hT : T.val < P.q)
    (hl : A.val.length ≤ 2 ^ 20 ∧ B.val.length ≤ 2 ^ 20 ∧ Q.val.length ≤ 2 ^ 20) :
    nizk_pk.group_forms_loop.body z t p.groups p.cos p.bd p.hinv x hf A B Q T o i ⦃ r => ∃ A' B' Q' T' o' i' a b c,
      r = .cont (A', B', Q', T', o', i') ∧ A'.val = A.val ++ a ∧ B'.val = B.val ++ b ∧ Q'.val = Q.val ++ c ∧
      IsVec P.q (gl P G) a (gA L fun u => xf (o.val + u)) ∧ IsVec P.q (bl P G) b (gB P G fun u => xf (o.val + u)) ∧
      IsVec P.q (P.N / 2) c (gQ P G fun u => xf (o.val + u)) ∧ T'.val < P.q ∧
      (T'.val : ZMod P.q) = T.val + gT P G (fun u => xf (o.val + u)) ∧ o'.val = o.val + gLen P G ∧
      i'.val = i.val + 1 ⦄ := by
  obtain ⟨h0, hhn, hN, h2⟩ := half_facts h hp.ok hp.small.1
  have hs := hp.small.1
  have um := usize_max_ge
  have lx := hx.len
  have lm : x.val.length ≤ Usize.max := x.property
  obtain ⟨l1, l2⟩ := hp.len
  have f2 : (p.groups.val[i.val]!.f2.val : ZMod P.q) = G.F2 := by rw [← hg.f2.1]; simp
  have fb := hg.fb
  have nb := hg.nb
  have nbh : P.N / 2 * G.nb ≤ 512 * 64 := Nat.mul_le_mul (by omega) nb.2
  unfold nizk_pk.group_forms_loop.body
  dsimp only
  rw [if_pos (by scalar_tac)]
  step with vidx_spec as ⟨g, eg⟩
  rw [← eg] at hg f2 fb nb
  unfold gLen gl at ho
  unfold gLen gT gQ gB bl gl
  have hsp := hg.spectral
  cases hG : G.spectral <;> rw [hG] at hsp ho <;> simp only [hsp, Bool.false_eq_true, if_false, if_true] at ho ⊢
  · step with idx_spec as ⟨xv, exv⟩
    have gx := exv ▸ hx.get (i := o.val) (by omega)
    step as ⟨i7, e7⟩
    step with mul_spec h xv p.hinv gx.1 hp.hinv.1 as ⟨y, by1, ey⟩
    step with alloc.vec.Vec.resize_spec as ⟨Q', eQ⟩
    replace eQ : Q'.val = Q.val ++ List.replicate hf.val y := by
      have : i7.val = Q.val.length + hf.val := by simpa using e7
      simp [eQ, List.resize, this]
    step with push_doubles_spec h xv g.fb B gx.1 (by omega) as ⟨b, B', eB, hb⟩
    step with mul_spec h xv g.f2 gx.1 hg.f2.2 as ⟨m, bm, em⟩
    step with add_spec h T m hT bm as ⟨T', bT, eT⟩
    step as ⟨o', eo⟩
    step as ⟨i', ei⟩
    refine ⟨A, B', Q', T', o', i', [], b, _, rfl, by simp, eB, eQ, .nil _, ?_, ?_, bT, ?_, by omega, ei⟩
    · refine (hb.cast (by omega)).congr fun u hu => ?_
      rw [glue_left _ _ (by omega), gx.2]; rfl
    · rw [hh]
      refine .of_get List.length_replicate fun u hu => ?_
      rw [get_replicate _ hu, ey, gx.2, eq_inv_of_mul_eq_one_left hp.hinv.2]; exact ⟨by1, rfl⟩
    · rw [eT, em, gx.2, f2]; simp
  · step as ⟨i6, e6⟩
    step with range_spec x o i6 (by omega) (by omega) as ⟨al, eal⟩
    have hal := (eal ▸ hx.slice (lo := o.val) (hi := i6.val) (by omega)).cast (n' := P.N / 2) (by omega)
    step with idx_spec as ⟨xv, exv⟩
    have gx := exv ▸ hx.get (i := i6.val) (by omega)
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step with range_spec x i7 i10 (by omega) (by omega) as ⟨xe, exe⟩
    have hxe := (exe ▸ hx.slice (lo := i7.val) (hi := i10.val) (by omega)).cast (n' := P.N / 2) (by omega)
    have r7 : ∀ u, xf (i7.val + u) = xf (o.val + (P.N / 2 + 1 + u)) := fun u => by congr 1; omega
    simp only [r7] at hxe
    step with lincomb_spec h xe p.cos.deref hf hxe (by rw [val_deref]; exact hp.cos) le_rfl hh.le (by omega) as ⟨v9, h9⟩
    step with gram_weights_spec h ht hp.ok hs al hal as ⟨v10, h10⟩
    rw [hh] at h9
    step with nvsub_spec h v9.deref v10.deref (by rw [val_deref]; exact h9) (by rw [val_deref]; exact h10) as ⟨a0, ha0⟩
    have la := ha0.len
    step with vidx_spec a0 0#usize (by simp only [alloc.vec.Vec.length]; rw [la]; exact h0) as ⟨i11, e11⟩
    have g11 := e11 ▸ ha0.get (i := (0#usize).val) h0
    step with add_spec h i11 xv g11.1 gx.1 as ⟨i12, b12, e12⟩
    step with vget_mut_spec a0 0#usize (by rw [la]; exact h0) as ⟨y, _, hbk⟩
    obtain ⟨y, bk⟩ := y
    dsimp only at hbk ⊢
    have ha1 := hbk i12 ▸ ha0.set (i := (0#usize).val) h0 b12
    step with extend_u64 A (bk i12).deref (by rw [val_deref, ha1.len]; omega) as ⟨A', eA⟩
    step with extend_u64 Q al (by rw [hal.len]; omega) as ⟨Q', eQ⟩
    step with push_doubles_spec h xv g.fb B gx.1 (by omega) as ⟨b1, B1, eB1, hb1⟩
    step with push_all_doubles_spec h xe g.nb B1 hxe
      (by rw [eB1, List.length_append, hb1.len, nb.1]; omega) as ⟨b2, B2, eB2, hb2⟩
    step with mul_spec h xv g.f2 gx.1 hg.f2.2 as ⟨m, bm, em⟩
    step with vidx_spec as ⟨bd, ebd⟩
    have hbd := hg.bd hG
    rw [← ebd] at hbd
    step with dot_isVec h xe bd.deref hxe (by rw [val_deref]; exact hbd) le_rfl (by omega) as ⟨d, bd', ed⟩
    step with add_spec h m d bm bd' as ⟨s, bs, es⟩
    step with add_spec h T s hT bs as ⟨T', bT, eT⟩
    step as ⟨i17, e17⟩
    step as ⟨o', eo⟩
    step as ⟨i', ei⟩
    have e6' : i6.val = o.val + P.N / 2 := by omega
    refine ⟨A', B2, Q', T', o', i', _, b1 ++ b2, _, rfl, eA, by rw [eB2, eB1, List.append_assoc], eQ, ?_, ?_, hal,
      bT, by rw [eT, es, em, ed, gx.2, f2, e6'], by omega, ei⟩
    · rw [val_deref]
      refine ha1.congr fun j _ => ?_
      unfold gA cosW
      by_cases hj : j = 0
      · subst hj; rw [if_pos rfl, e12, g11.2, gx.2, e6']; rfl
      · rw [if_neg hj, add_zero]; exact if_neg hj
    · rw [fb.1, gx.2, e6'] at hb1
      rw [nb.1] at hb2
      exact hb1.glue hb2

theorem loop_step {α β γ} {body : α → Result (ControlFlow α β)} {x : α} {k : β → Result γ} {Q : γ → Prop}
    {R : ControlFlow α β → Prop} (h : body x ⦃ R ⦄)
    (hk : ∀ r, R r → ∃ y, r = .cont y ∧ (loop body y >>= k) ⦃ Q ⦄) : (loop body x >>= k) ⦃ Q ⦄ := by
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists h
  obtain ⟨y, rfl, hy⟩ := hk r hr
  rw [loop.eq_def, e]
  simpa using hy

theorem loop_done {α β γ} {body : α → Result (ControlFlow α β)} {x : α} {k : β → Result γ} {Q : γ → Prop} {y : β}
    (h : body x = .ok (.done y)) (hk : k y ⦃ Q ⦄) : (loop body x >>= k) ⦃ Q ⦄ := by
  rw [loop.eq_def, h]
  simpa using hk

theorem sum_elems {F : Type} [AddCommMonoid F] {ι : Type} [Fintype ι] {k : ℕ} (e : ι ≃ Fin k) (a : ℕ) (g : ι → ℕ)
    (hg : ∀ i, g i = a + e i) (f : ℕ → F) : ∑ i, f (g i) = ∑ u ∈ Ico a (a + k), f u := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_range, ← e.sum_comp]
  exact sum_congr rfl fun i _ => by rw [hg]

theorem group_forms_spec (h : Zq.WF z P.q) (ht : Ntt.Does t z P.q L.C.logN L.ψ) (hp : LayoutRep p L)
    (x : Slice U64) (first : Usize) {n xf} (hx : IsVec P.q n x.val xf)
    (hn : first.val + (grpAll L).length ≤ n) :
    nizk_pk.group_forms z t p x first ⦃ f => ∃ gr bt qd,
      IsVec P.q (L.yo - L.go₀) f.gram.val gr ∧ IsVec P.q (L.bo₂ + bl P L.C.g₂ - L.bo₀) f.bits.val bt ∧
      IsVec P.q (3 * (P.N / 2)) f.quad.val qd ∧ f.t.val < P.q ∧ f.used.val = first.val + (grpAll L).length ∧
      (∀ w, (batch (grpAll L) fun u => xf (first.val + u)).lin w =
        ∑ i ∈ range (L.yo - L.go₀), gr i * w (L.go₀ + i) +
        ∑ i ∈ range (L.bo₂ + bl P L.C.g₂ - L.bo₀), bt i * w (L.bo₀ + i)) ∧
      (∀ w, (batch (grpAll L) fun u => xf (first.val + u)).quad w = ∑ c ∈ range (P.N / 2),
        (qd c * ∑ e ∈ Ico 0 (first₁ P), w (e * P.N + c) +
         qd (P.N / 2 + c) * ∑ e ∈ Ico (first₁ P) (first₂ P), w (e * P.N + c) +
         qd (2 * (P.N / 2) + c) * ∑ e ∈ Ico (first₂ P) (ne P), w (e * P.N + c))) ∧
      (f.t.val : ZMod P.q) = (batch (grpAll L) fun u => xf (first.val + u)).rhs ⦄ := by
  obtain ⟨h0, -⟩ := half_facts h hp.ok hp.small.1
  have hs := hp.small.1
  have len : (grpAll L).length = gLen P L.C.g₀ + gLen P L.C.g₁ + gLen P L.C.g₂ := by
    simp only [grpAll, List.length_append, length_grpCons]
  have bnd : ∀ {g bd G a c}, GroupRep P g bd G a c → gl P G ≤ 512 ∧ bl P G ≤ 64 + 512 * 64 := fun {_ _ G _ _} r => by
    have : gl P G ≤ 512 := by unfold gl; split <;> omega
    exact ⟨this, add_le_add r.fb.2 (Nat.mul_le_mul this r.nb.2)⟩
  have b0 := bnd hp.g₀
  have b1 := bnd hp.g₁
  unfold nizk_pk.group_forms
  step as ⟨hf, hh⟩
  rw [hp.dims.1] at hh
  unfold nizk_pk.group_forms_loop
  refine loop_step (group_form_step h ht hp x hx hf (.new _) (.new _) (.new _) 0#u64 first 0#usize hh (by simp) hp.g₀ (by omega) h.pos (by simp)) ?_
  rintro _ ⟨A1, B1, Q1, T1, o1, i1, a0, s0, c0, rfl, eA1, eB1, eQ1, ha0, hs0, hc0, bT1, eT1, eo1, ei1⟩
  refine ⟨_, rfl, ?_⟩
  simp only [val_new, List.nil_append] at eA1 eB1 eQ1
  replace ei1 : i1.val = 1 := ei1
  refine loop_step (group_form_step h ht hp x hx hf A1 B1 Q1 T1 o1 i1 hh (by omega) (ei1 ▸ hp.g₁) (by omega) bT1
    (by rw [eA1, eB1, eQ1, ha0.len, hs0.len, hc0.len]; omega)) ?_
  rintro _ ⟨A2, B2, Q2, T2, o2, i2, a1, s1, c1, rfl, eA2, eB2, eQ2, ha1, hs1, hc1, bT2, eT2, eo2, ei2⟩
  refine ⟨_, rfl, ?_⟩
  refine loop_step (group_form_step h ht hp x hx hf A2 B2 Q2 T2 o2 i2 hh (by omega) ((show i2.val = 2 by omega) ▸ hp.g₂)
    (by omega) bT2 (by simp only [eA2, eB2, eQ2, eA1, eB1, eQ1, List.length_append, ha0.len, hs0.len, hc0.len,
      ha1.len, hs1.len, hc1.len]; omega)) ?_
  rintro _ ⟨A3, B3, Q3, T3, o3, i3, a2, s2, c2, rfl, eA3, eB3, eQ3, ha2, hs2, hc2, bT3, eT3, eo3, ei3⟩
  refine ⟨_, rfl, ?_⟩
  have l1 := hp.len.1
  refine loop_done (y := (A3, B3, Q3, T3, o3)) (by
    unfold nizk_pk.group_forms_loop.body
    dsimp only
    rw [if_neg (by scalar_tac)]) ?_
  refine (WP.spec_ok _).2 ?_
  dsimp only
  have x1 : (fun u => xf (o1.val + u)) = fun u => xf (first.val + (gLen P L.C.g₀ + u)) := by
    funext u; rw [eo1, add_assoc]
  have x2 : (fun u => xf (o2.val + u)) = fun u => xf (first.val + (gLen P L.C.g₀ + gLen P L.C.g₁ + u)) := by
    funext u; rw [eo2, eo1]; simp only [add_assoc]
  rw [x1] at ha1 hs1 hc1 eT2
  rw [x2] at ha2 hs2 hc2 eT3
  have n1 : L.yo - L.go₀ = gl P L.C.g₀ + gl P L.C.g₁ + gl P L.C.g₂ := by unfold yo go₂ go₁; omega
  have n2 : L.bo₂ + bl P L.C.g₂ - L.bo₀ = bl P L.C.g₀ + bl P L.C.g₁ + bl P L.C.g₂ := by unfold bo₂ bo₁; omega
  obtain ⟨p1, p2, p3⟩ := batch_append (L.grpCons L.C.g₀ .inl L.go₀ L.bo₀ ++ L.grpCons L.C.g₁ (.inr ∘ .inl) L.go₁ L.bo₁)
    (L.grpCons L.C.g₂ (.inr ∘ .inr) L.go₂ L.bo₂) fun u => xf (first.val + u)
  obtain ⟨q1, q2, q3⟩ := batch_append (L.grpCons L.C.g₀ .inl L.go₀ L.bo₀) (L.grpCons L.C.g₁ (.inr ∘ .inl) L.go₁ L.bo₁)
    fun u => xf (first.val + u)
  simp only [List.length_append, length_grpCons] at p1 p2 p3 q1 q2 q3
  refine ⟨_, _, _, n1 ▸ eA3 ▸ eA2 ▸ eA1 ▸ (ha0.glue ha1).glue ha2, n2 ▸ eB3 ▸ eB2 ▸ eB1 ▸ (hs0.glue hs1).glue hs2,
    (eQ3 ▸ eQ2 ▸ eQ1 ▸ (hc0.glue hc1).glue hc2).cast (by omega), bT3, by omega, fun w => ?_, fun w => ?_, ?_⟩
  · rw [grpAll, p1, q1, n1, n2, sum_glue_pk _ _ _ _ fun i => w (L.go₀ + i), sum_glue_pk _ _ _ _ fun i => w (L.go₀ + i),
      sum_glue_pk _ _ _ _ fun i => w (L.bo₀ + i), sum_glue_pk _ _ _ _ fun i => w (L.bo₀ + i)]
    simp only [LinearMap.add_apply, (grp_batch L h0 ..).1, go₂, go₁, bo₂, bo₁, Nat.add_assoc]
    ring
  · rw [grpAll, p2, q2]
    simp only [LinearMap.add_apply, (grp_batch L h0 ..).2.1, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    have hc := mem_range.1 hc
    rw [glue_left _ _ (show c < P.N / 2 + P.N / 2 by omega), glue_left _ _ hc,
      glue_left _ _ (show P.N / 2 + c < P.N / 2 + P.N / 2 by omega), glue_right, two_mul, glue_right]
    simp only [posE, perm, if_pos hc]
    rw [sum_elems (((matIx P _).sumCongr (matIx P _)).trans finSumFinEquiv) 0 (fun a => eIx P (.inl a))
        (fun a => by simp [eIx]) fun e => w (e * P.N + c),
      sum_elems (matIx P _) (first₁ P) (fun a => eIx P ((.inr ∘ .inl) a)) (fun a => by simp [eIx])
        fun e => w (e * P.N + c),
      sum_elems (Equiv.refl _) (first₂ P) (fun a => eIx P ((.inr ∘ .inr) a)) (fun a => by simp [eIx, add_assoc])
        fun e => w (e * P.N + c), zero_add, add_assoc (first₁ P)]
  · rw [grpAll, p3, q3, eT3, eT2, eT1]
    simp [(grp_batch L h0 _ _ _ _ _ 0).2.2]

end Sylvanite.Impl
