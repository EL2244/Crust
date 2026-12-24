import Sylvanite.Proof.Impl.NizkPkBits
import Sylvanite.Proof.Impl.NizkPkWrap
/-! The committed vector of the key proof. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Math.PkCert KeyLayout
variable {P : Params} {z : zq.Zq} {t : ntt.Ntt} {p : nizk_pk.ParamsPk} {L : KeyLayout P}

/-- The Gram coefficients modulo `q`. -/
noncomputable def gramF {ι : Type} [Fintype ι] (E : ι → P.Rz) (j : ℕ) : ZMod P.q := (Math.PkCert.cf (gram E) j : ℤ)

/-- The bits that the code computes for a group. -/
noncomputable def modBits (L : KeyLayout P) {ι : Type} [Fintype ι] (G : Grp) (E : ι → P.Rz) : ℕ → ZMod P.q :=
  glue G.fb (bitN P.q ((G.F2 - Math.PkCert.cf (gram E) 0 : ℤ) : ZMod P.q).val) fun u =>
    bitN P.q ((G.bd (u / G.nb) - tabSum P.N (P.N / 2) L.C.κ L.C.T (Math.PkCert.cf (gram E)) (u / G.nb) : ℤ) :
      ZMod P.q).val (u % G.nb)

theorem modBits_eq {ι : Type} [Fintype ι] {G : Grp} {E : ι → P.Rz}
    (h : Exact P.q (P.N / 2) L.C.κ L.C.T G E) {u : ℕ} (hu : u < bl P G) : modBits L G E u = L.grpBits G E u := by
  unfold modBits grpBits glue
  split_ifs with c
  · rw [h.1]; rfl
  · unfold bl gl at hu
    split_ifs at hu with hs
    · have : (u - G.fb) / G.nb < P.N / 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      dsimp only; rw [h.2 hs _ this]; rfl
    · omega

theorem sum_Ico_equiv {ι M : Type} [Fintype ι] [AddCommMonoid M] {c : ℕ} (e : ι ≃ Fin c) (f : ℕ) (φ : ℕ → M) :
    ∑ u ∈ Ico f (f + c), φ u = ∑ a, φ (f + e a) := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range (fun u => φ (f + u)),
    ← e.sum_comp]

theorem gram_values (ok : L.Ok) {ι : Type} [Fintype ι] (E : ι → P.Rz) {i : ℕ} (hi : i < P.N) :
    ∑ a, L.hat i (P.red (E a)) * L.hat (P.N - 1 - i) (P.red (E a)) =
      ∑ j ∈ range P.N, gramF E j * nttPoint L.C.logN L.ψ i ^ j := by
  have e := pairSum_eq L.hψ ok.pow (fun a => P.red (E a)) hi
  rw [pairSum] at e
  rw [e, ← Fin.sum_univ_eq_sum_range fun j => gramF E j * nttPoint L.C.logN L.ψ i ^ j]
  have := map_gram (Int.castRingHom (ZMod P.q)) E
  rw [show (gram fun a => P.red (E a)) = _ from this.symm, Math.PkCert.hat, slotEval, Math.PkCert.evalAt_eq_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Math.PkCert.coeff_map]; rfl

theorem group_step (h : Zq.WF z P.q) (ht : Ntt.Does t z P.q L.C.logN L.ψ) (hp : LayoutRep p L)
    (xs : Slice VecU) {M} (hx : IsMat P.q (ne P) P.N xs.val M) (H i : Usize) (hH : H.val = P.N / 2)
    (hi : i.val < 3) {G : Grp} {first count : ℕ}
    (hg : GroupRep P p.groups.val[i.val]! p.bd.val[i.val]!.val G first count) (hc : first + count ≤ ne P)
    {ι : Type} [Fintype ι] (E : ι → P.Rz) (e : ι ≃ Fin count)
    (hE : ∀ a, ∀ c < P.N, M (first + e a) c = L.hat c (P.red (E a)))
    (w bits : VecU) (bad : U64) {n m f g} (hw : IsVec P.q n w.val f) (hb : IsVec P.q m bits.val g)
    (hn : n ≤ 2 ^ 30) (hm : m ≤ 2 ^ 30) :
    nizk_pk.pk_witness_loop.body z t p.deg p.groups p.cos p.bd xs H w bits bad i ⦃ r => ∃ w' b' bad' i',
      r = .cont (w', b', bad', i') ∧ i'.val = i.val + 1 ∧
      IsVec P.q (n + gl P G) w'.val (glue n f (gramF E)) ∧
      IsVec P.q (m + bl P G) b'.val (glue m g (modBits L G E)) ∧
      (bad'.val = 0 ↔ bad.val = 0 ∧ ModTest P.q (P.N / 2) L.C.κ L.C.T G E) ⦄ := by
  unfold nizk_pk.pk_witness_loop.body
  obtain ⟨lg, lb⟩ := hp.len
  obtain ⟨s1, s2, s3, s4, -, -⟩ := hp.small
  have big := usize_max_ge
  have hd := hp.dims.1
  have hN0 : 0 < P.N := Nat.pos_of_ne_zero (NeZero.ne _)
  have hh : 0 < P.N / 2 := by have := hp.ok.even; omega
  have hne : ne P ≤ 2 ^ 15 := by
    have : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) s3
    have a := Nat.mul_le_mul s2 this; have b := Nat.mul_le_mul s3 this
    unfold ne; omega
  dsimp only
  rw [if_pos (by scalar_tac)]
  step with vidx_spec as ⟨gp, hgp⟩
  rw [← hgp] at hg
  step with gram_spec h ht gp xs p.deg (gramF E) (hd.trans hp.ok.pow) (hd ▸ hx)
    (by rw [hg.first, hg.count]; exact hc) (by rw [hg.count]; omega) (fun c hc => by
      rw [hd] at hc ⊢
      rw [hg.first, hg.count, sum_Ico_equiv e, ← gram_values hp.ok E hc]
      exact sum_congr rfl fun a _ => by rw [hE a c hc, hE a _ (by omega)]) as ⟨a, ha⟩
  rw [hd] at ha
  have la := ha.len
  step with vidx_spec as ⟨a0, ha0⟩
  have k0 := ha0 ▸ ha.get (i := 0) hN0
  step with sub_spec h gp.f2 a0 hg.f2.2 k0.1 as ⟨u, hu, hu'⟩
  have hu2 : u.val = ((G.F2 - Math.PkCert.cf (gram E) 0 : ℤ) : ZMod P.q).val := by
    rw [Int.cast_sub, ← hg.f2.1, Int.cast_natCast, ← ZMod.val_cast_of_lt hu, hu', k0.2]; rfl
  have f1 := hg.fb; have f2 := hg.nb
  step with push_bits_spec u gp.fb bits hb (by omega) as ⟨y, b1, hy, hb1⟩
  step as ⟨bad1, hbad1⟩
  have t1 : bad1.val = 0 ↔ bad.val = 0 ∧ ((G.F2 - Math.PkCert.cf (gram E) 0 : ℤ) : ZMod P.q).val < 2 ^ G.fb := by
    rw [or_zero _ _ _ hbad1, hy, Nat.div_eq_zero_iff_lt (by positivity), hu2, f1.1]
  rw [f1.1, hu2] at hb1
  by_cases hs : G.spectral = true
  · rw [if_pos (hg.spectral.trans hs)]
    step with vrange_spec a 0#usize H (by simp) (by omega) as ⟨s, hs1⟩
    have hs2 : IsVec P.q (P.N / 2) s.val (gramF E) := by
      have := ha.slice (lo := 0) (Nat.div_le_self P.N 2)
      simpa [hs1, hH] using this
    step with extend_u64 w s (by rw [hw.len, hs2.len]; omega) as ⟨w2, hw2⟩
    step with vidx_spec as ⟨bd, hbd⟩
    have hbd2 := hg.bd hs
    rw [← hbd, ← deref_val bd] at hbd2
    have hm2 : P.N / 2 * gp.nb.val ≤ 512 * 64 := Nat.mul_le_mul (by omega) (by omega)
    step with embedding_bits_spec h _ _ gp.nb s b1 (by rw [deref_val]; exact hp.cos) hbd2 hs2 hb1 (by omega)
      (by omega) as ⟨r, hy2, hb3⟩
    obtain ⟨y2, b3⟩ := r
    dsimp only at hy2 hb3 ⊢
    have tab : ∀ i, (G.bd i : ZMod P.q) - ∑ j ∈ range (P.N / 2),
        (if j = 0 then 2 ^ L.C.κ else (L.C.T (j * (2 * i + 1) % (2 * P.N)) : ZMod P.q)) * gramF E j =
        ((G.bd i - tabSum P.N (P.N / 2) L.C.κ L.C.T (Math.PkCert.cf (gram E)) i : ℤ) : ZMod P.q) := fun i => by
      rw [Int.cast_sub, ← Grp.tabSum_cast (g := gramF E) hh (fun _ _ => rfl), tabSum, range_eq_Ico,
        sum_eq_sum_Ico_succ_bot hh, if_pos rfl]
      congr 2
      exact sum_congr rfl fun j hj => by rw [if_neg (by have := (mem_Ico.1 hj).1; omega)]
    simp only [tab, f2.1] at hy2 hb3
    step as ⟨bad3, hbad3⟩
    step as ⟨i1, hi1⟩
    refine ⟨_, _, _, _, rfl, hi1, ?_, ?_, ?_⟩
    · rw [hw2, gl, if_pos hs]; exact hw.glue hs2
    · rw [bl, gl, if_pos hs, ← add_assoc]
      refine hb3.congr fun k _ => ?_
      simp only [glue, modBits]
      split_ifs <;> first | omega | rfl | rw [Nat.sub_sub]
    · rw [or_zero _ _ _ hbad3, t1, hy2, ModTest]; simp [hs, and_assoc]
  · rw [if_neg (by rw [hg.spectral]; exact hs)]
    step as ⟨i1, hi1⟩
    refine ⟨_, _, _, _, rfl, hi1, ?_, ?_, ?_⟩
    · rw [gl, if_neg hs]; exact hw.congr fun k hk => (glue_left _ _ hk).symm
    · rw [bl, gl, if_neg hs, zero_mul, add_zero]
      refine hb1.congr fun k _ => ?_
      simp only [glue, modBits]
      split_ifs <;> first | omega | rfl
    · rw [t1, ModTest]; simp [hs]

/-- The elements of group 0, its two matrix blocks, in table order. -/
def ix₀ (P : Params) : (Fin P.n × P.Col) ⊕ (Fin P.n × P.Col) ≃ Fin (first₁ P) :=
  ((matIx P _).sumCongr (matIx P _)).trans finSumFinEquiv

theorem eIx_inl (a) : (eIx P (.inl a)).val = 0 + ix₀ P a := by simp [eIx, ix₀]
theorem eIx_inr_inl (a) : (eIx P (.inr (.inl a))).val = first₁ P + matIx P _ a := by simp [eIx]
theorem eIx_inr_inr (a) : (eIx P (.inr (.inr a))).val = first₂ P + (Equiv.refl _ a : Fin (P.e + 1)) := by
  simp [eIx, add_assoc]

theorem glue_congr {F : Type} {n : ℕ} {f f' g g' : ℕ → F} (h : ∀ u, u < n → f u = f' u) (h' : ∀ u, g u = g' u)
    (u : ℕ) : glue n f g u = glue n f' g' u := by
  unfold glue; split_ifs with c; exacts [h u c, h' _]

theorem vec_shape {F : Type} [Field F] {n a b c J bo x y z : ℕ} {f g₀ g₁ g₂ v h₀ h₁ h₂ : ℕ → F}
    (h : n + a + b + c + J ≤ bo) (i : ℕ) :
    (if i < bo + (0 + x + y + z) then glue bo (fun i => if i < n + a + b + c + J then
        glue (n + a + b + c) (glue (n + a + b) (glue (n + a) (glue n f g₀) g₁) g₂) v i else 0)
        (glue (0 + x + y) (glue (0 + x) (glue 0 0 h₀) h₁) h₂) i else 0) =
      if i < n then f i else if i < bo then
        glue a g₀ (glue b g₁ (glue c g₂ fun u => if u < J then v u else 0)) (i - n)
      else glue x h₀ (glue y h₁ (glue z h₂ 0)) (i - bo) := by
  simp only [glue]
  split_ifs <;> first | omega | rfl | (congr 1; omega)

open Classical in
theorem pk_witness_spec (h : Zq.WF z P.q) (ht : Ntt.Does t z P.q L.C.logN L.ψ) (hp : LayoutRep p L)
    (hC : L.C.Fits P) {w : P.PkWit} (hw : NoWrap L w) (xs : Slice VecU) (y : Slice U64) {yf : Fin L.J → ℤ}
    (hx : WitRepPk L xs.val (WitQ.ofWit w)) (hy : IsVec P.q L.J y.val fun i => ((ext0 yf i : ℤ) : ZMod P.q)) :
    nizk_pk.pk_witness z t p xs y ⦃ r => match r with
      | some v => L.C.Test w ∧ IsVec P.q (L.nr * L.k) v.val (L.vec w yf)
      | none => ¬ L.C.Test w ⦄ := by
  unfold nizk_pk.pk_witness
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hp.small
  have big := usize_max_ge
  have hne : ne P ≤ 2000 := by
    have : (P.e + 1) * P.m ≤ 2 * 16 := Nat.mul_le_mul (by omega) s3
    have a := Nat.mul_le_mul s2 this; have b := Nat.mul_le_mul s3 this
    unfold ne; omega
  have hgo : ne P * P.N ≤ 2000 * 1024 := Nat.mul_le_mul hne s1
  have hev : P.N % 2 = 0 := by have := hp.ok.even; omega
  have hgl : ∀ G, gl P G ≤ 512 := fun G => by unfold gl; split_ifs <;> omega
  have hbl : ∀ G : Grp, G.fb ≤ 64 → G.nb ≤ 64 → bl P G ≤ 64 + 512 * 64 := fun G a b =>
    Nat.add_le_add a (Nat.mul_le_mul (hgl G) b)
  have b0 := hbl _ hp.g₀.fb.2 hp.g₀.nb.2
  have b1 := hbl _ hp.g₁.fb.2 hp.g₁.nb.2
  have b2 := hbl _ hp.g₂.fb.2 hp.g₂.nb.2
  have l0 := hgl L.C.g₀; have l1 := hgl L.C.g₁; have l2 := hgl L.C.g₂
  set M : ℕ → ℕ → ZMod P.q := fun e c =>
    if h : e < ne P then L.hat c (elt (WitQ.ofWit w) ((eIx P).symm ⟨e, h⟩)) else 0 with hM
  have hM' : ∀ a c, M (eIx P a) c = L.hat c (elt (WitQ.ofWit w) a) := fun a c => by simp [hM]
  have hX : IsMat P.q (ne P) P.N xs.val M := ⟨hx.1, fun i hi => by
    have := hx.2 ((eIx P).symm ⟨i, hi⟩)
    rw [Equiv.apply_symm_apply] at this
    exact IsVec.congr this fun c _ => by simp [hM, hi]⟩
  clear_value M
  step as ⟨H, hH⟩
  rw [hp.dims.1] at hH
  step with folded_spec xs hX hev (by omega) as ⟨w0, hw0⟩
  set E₀ := grp₀ w.Pr w.Pu
  set E₁ := grp₁ w.Pv
  set E₂ := fun b => P.incl (w.kt b)
  set f₀ : ℕ → ZMod P.q := fun i => M (i / P.N) (perm P.N (i % P.N))
  let T := fun (G : Grp) {ι : Type} [Fintype ι] (E : ι → P.Rz) => ModTest P.q (P.N / 2) L.C.κ L.C.T G E
  let W₁ := glue (ne P * P.N) f₀ (gramF E₀)
  let W₂ := glue (ne P * P.N + gl P L.C.g₀) W₁ (gramF E₁)
  let W₃ := glue (ne P * P.N + gl P L.C.g₀ + gl P L.C.g₁) W₂ (gramF E₂)
  let B₁ := glue 0 0 (modBits L L.C.g₀ E₀)
  let B₂ := glue (0 + bl P L.C.g₀) B₁ (modBits L L.C.g₁ E₁)
  let B₃ := glue (0 + bl P L.C.g₀ + bl P L.C.g₁) B₂ (modBits L L.C.g₂ E₂)
  have key : nizk_pk.pk_witness_loop z t p.deg p.groups p.cos p.bd xs H w0 (alloc.vec.Vec.new U64) 0#u64 0#usize
      ⦃ w1 bits bad => IsVec P.q (ne P * P.N + gl P L.C.g₀ + gl P L.C.g₁ + gl P L.C.g₂) w1.val
          W₃ ∧
        IsVec P.q (0 + bl P L.C.g₀ + bl P L.C.g₁ + bl P L.C.g₂) bits.val
          B₃ ∧
        (bad.val = 0 ↔ (T L.C.g₀ E₀ ∧ T L.C.g₁ E₁) ∧ T L.C.g₂ E₂) ⦄ := by
    unfold nizk_pk.pk_witness_loop
    apply loop.spec_decr_nat (fun (s : VecU × VecU × U64 × Usize) => 3 - s.2.2.2.val)
      (fun s => (s.2.2.2.val = 0 ∧ IsVec P.q (ne P * P.N) s.1.val f₀ ∧ IsVec P.q 0 s.2.1.val 0 ∧ s.2.2.1.val = 0) ∨
        (s.2.2.2.val = 1 ∧ IsVec P.q (ne P * P.N + gl P L.C.g₀) s.1.val W₁ ∧
          IsVec P.q (0 + bl P L.C.g₀) s.2.1.val B₁ ∧ (s.2.2.1.val = 0 ↔ T L.C.g₀ E₀)) ∨
        (s.2.2.2.val = 2 ∧ IsVec P.q (ne P * P.N + gl P L.C.g₀ + gl P L.C.g₁) s.1.val
            W₂ ∧
          IsVec P.q (0 + bl P L.C.g₀ + bl P L.C.g₁) s.2.1.val
            B₂ ∧
          (s.2.2.1.val = 0 ↔ T L.C.g₀ E₀ ∧ T L.C.g₁ E₁)) ∨
        (s.2.2.2.val = 3 ∧ IsVec P.q (ne P * P.N + gl P L.C.g₀ + gl P L.C.g₁ + gl P L.C.g₂) s.1.val
            W₃ ∧
          IsVec P.q (0 + bl P L.C.g₀ + bl P L.C.g₁ + bl P L.C.g₂) s.2.1.val
            B₃ ∧
          (s.2.2.1.val = 0 ↔ (T L.C.g₀ E₀ ∧ T L.C.g₁ E₁) ∧ T L.C.g₂ E₂)))
    · rintro ⟨a, b, d, i⟩ (⟨hi, ha, hb, hd⟩ | ⟨hi, ha, hb, hd⟩ | ⟨hi, ha, hb, hd⟩ | ⟨hi, ha, hb, hd⟩) <;>
        dsimp only at hi ha hb hd ⊢
      · refine WP.spec_mono (group_step h ht hp xs hX H i hH (by omega) (G := L.C.g₀) (first := 0)
          (by rw [hi]; exact hp.g₀) (by unfold ne first₁; omega)
          E₀ (ix₀ P) (fun a c _ => by rw [← eIx_inl, hM']; cases a <;> rfl) a b d ha hb (by omega) (by omega)) ?_
        rintro _ ⟨a', b', d', i', rfl, k1, k2, k3, k4⟩
        exact ⟨.inr (.inl ⟨k1.trans (by omega), k2, k3, by simpa [hd] using k4⟩), by dsimp only; omega⟩
      · refine WP.spec_mono (group_step h ht hp xs hX H i hH (by omega) (G := L.C.g₁) (first := first₁ P)
          (by rw [hi]; exact hp.g₁) (by unfold ne first₁; omega)
          E₁ (matIx P _) (fun a c _ => by rw [← eIx_inr_inl, hM']; rfl) a b d ha hb (by omega) (by omega)) ?_
        rintro _ ⟨a', b', d', i', rfl, k1, k2, k3, k4⟩
        exact ⟨.inr (.inr (.inl ⟨k1.trans (by omega), k2, k3, by rw [k4, hd]⟩)), by dsimp only; omega⟩
      · refine WP.spec_mono (group_step h ht hp xs hX H i hH (by omega) (G := L.C.g₂) (first := first₂ P)
          (by rw [hi]; exact hp.g₂)
          (by unfold ne first₂ first₁; omega)
          E₂ (Equiv.refl _) (fun a c _ => by rw [← eIx_inr_inr, hM']; rfl) a b d ha hb (by omega) (by omega)) ?_
        rintro _ ⟨a', b', d', i', rfl, k1, k2, k3, k4⟩
        exact ⟨.inr (.inr (.inr ⟨k1.trans (by omega), k2, k3, by rw [k4, hd]⟩)), by dsimp only; omega⟩
      · unfold nizk_pk.pk_witness_loop.body
        have := hp.len.1
        dsimp only
        rw [if_neg (by clear hd hev; scalar_tac)]
        simp only [WP.spec_ok]
        exact ⟨ha, hb, hd⟩
    · exact .inl ⟨rfl, hw0, by simpa using IsVec.nil _, rfl⟩
  step with key as ⟨w1, bits, bad, k1, k2, k3⟩
  have e1 : ne P * P.N + gl P L.C.g₀ + gl P L.C.g₁ + gl P L.C.g₂ = L.yo := rfl
  have e2 := L.le_bo₀
  have e3 := L.bits_le
  have e4 : L.bo₂ = L.bo₀ + bl P L.C.g₀ + bl P L.C.g₁ := rfl
  have e5 : L.bo₀ ≤ L.yo + L.J + L.k - 1 := Nat.div_mul_le_self _ _
  have e6 : L.nr * L.k ≤ L.bo₂ + bl P L.C.g₂ + L.k - 1 := Nat.div_mul_le_self _ _
  step with extend_u64 w1 y (by rw [k1.len, hy.len]; omega) as ⟨w2, hw2⟩
  step as ⟨w3, hw3⟩
  have v3 := ((k1.glue hy).resize h.pos (m := L.bo₀) (by omega))
  rw [← hw2, ← hp.bo, ← hw3, hp.bo] at v3
  step with extend_u64 w3 _ (by rw [v3.len, deref_val, k2.len]; omega) as ⟨w4, hw4⟩
  have r1 := hp.rows; have r2 := hp.k
  step as ⟨n, hn⟩
  · rw [r1, r2]; omega
  rw [r1, r2] at hn
  step as ⟨w5, hw5⟩
  have v5 := ((v3.glue k2).resize h.pos (m := L.nr * L.k) (by omega))
  rw [← deref_val bits, ← hw4, ← hn, ← hw5, hn] at v5
  obtain ⟨tl, -, -, hcos, -, hok⟩ := hC
  simp only [KeyCert.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨-, hN, hd, -, -, o0, o1, o2, -⟩ := hok
  have hT := cosTable_of_cosOk hd hcos
  have m0 := modTest_iff hN hT o0 E₀ hw.n₀ (by have := hp.g₀.f2; omega) (hw.room _ (by simp))
  have m1 := modTest_iff hN hT o1 E₁ hw.n₁ (by have := hp.g₁.f2; omega) (hw.room _ (by simp))
  have m2 := modTest_iff hN hT o2 E₂ (KeyCert.nsqV_incl w.kt ▸ hw.n₂) (by have := hp.g₂.f2; omega)
    (hw.room _ (by simp))
  have test : bad = 0#u64 ↔ L.C.Test w := by
    rw [UScalar.eq_equiv]; refine k3.trans ?_
    exact m0.1.and (m1.1.and m2.1)
  step as ⟨b, hb⟩
  by_cases c : L.C.Test w
  · rw [if_pos (by rw [hb]; simpa using test.2 c)]
    simp only [WP.spec_ok]
    refine ⟨c, v5.congr fun i hi => ?_⟩
    have hN0 : 0 < P.N := Nat.pos_of_ne_zero (NeZero.ne _)
    refine (vec_shape (by omega) i).trans ?_
    unfold KeyLayout.vec
    dsimp only
    by_cases c1 : i / P.N < ne P
    · rw [dif_pos c1, if_pos ((Nat.div_lt_iff_lt_mul hN0).1 c1), ← hM', Equiv.apply_symm_apply]
    · rw [dif_neg c1, if_neg (mt (Nat.div_lt_iff_lt_mul hN0).2 c1)]
      split_ifs with c2
      · refine congrFun (congrArg _ (congrArg _ (congrArg _ (funext fun u => ?_)))) _
        unfold ext0; split_ifs <;> rfl
      · exact glue_congr (fun _ => modBits_eq (m0.2 c.1)) (fun _ => glue_congr (fun _ => modBits_eq (m1.2 c.2.1))
          (fun _ => glue_congr (fun _ => modBits_eq (m2.2 c.2.2)) (fun _ => rfl) _) _) _
  · rw [if_neg (by rw [hb]; simpa using fun e => c (test.1 e))]
    simp only [WP.spec_ok]; exact c

end Sylvanite.Impl
