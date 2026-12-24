import Sylvanite.Spec.Lemmas.Math.Nizk.KeyFlat
import Sylvanite.Spec.Math.Projection.Defs
import Sylvanite.Spec.Lemmas.Eqns.Math.Projection.Defs
/-!
The constraints of the key proof as equations. The honest table meets them for a witness that encrypts the key and
passes the tests.
-/
open Finset
namespace Sylvanite.Nizk.KeyLayout
open Math.PkCert Sylvanite.Neg
variable {P : Params} {L : KeyLayout P}

section Group
variable {ι : Type} [Fintype ι] {G : Math.PkCert.Grp} {idx : ι → Elem P} {go bo : ℕ}
  {w w₂ : ℕ → ZMod P.q}

theorem grpCons_iff {E : ι → P.Rq}
    (hE : ∀ a, ∀ c < P.N / 2, w₂ (posE P (eIx P (idx a)) c)
      = L.hat c (E a) * L.hat (P.N - 1 - c) (E a)) :
    (∀ x ∈ L.grpCons G idx go bo, x.Holds w w₂) ↔
      if G.spectral then
        (∀ c < P.N / 2, pairSum L.hψ L.C.logN E c = w go + ∑ j ∈ Ico 1 (P.N / 2),
          (L.pt c ^ j + (L.pt c)⁻¹ ^ j) * w (go + j)) ∧
        (G.F2 : ZMod P.q) - w go = bitsAt bo G.fb w ∧
        ∀ i < P.N / 2, (G.bd i : ZMod P.q) - tabSum P.N (P.N / 2) L.C.κ L.C.T (fun j => w (go + j)) i
          = bitsAt (bo + G.fb + i * G.nb) G.nb w
      else (G.F2 : ZMod P.q) - ((P.N / 2 : ℕ) : ZMod P.q)⁻¹ *
        ∑ c ∈ range (P.N / 2), pairSum L.hψ L.C.logN E c = bitsAt bo G.fb w := by
  have hS : ∀ c < P.N / 2, ∑ a, w₂ (posE P (eIx P (idx a)) c) = pairSum L.hψ L.C.logN E c :=
    fun c hc => sum_congr rfl fun a _ => hE a c hc
  unfold grpCons
  split_ifs
  · simp only [List.forall_mem_append, List.forall_mem_map, List.mem_range,
      List.forall_mem_singleton, Con.Holds, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.zero_apply,
      smul_eq_mul, and_assoc, tabSum, add_zero]
    refine and_congr (forall₂_congr fun c hc => ?_) (and_congr ?_ (forall₂_congr fun i _ => ?_))
    · rw [hS c hc, neg_add_eq_zero, eq_comm]
    · rw [sub_eq_iff_eq_add', eq_comm]
    · rw [sub_eq_iff_eq_add', eq_comm]
  · simp only [List.forall_mem_singleton, Con.Holds, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    rw [sum_congr rfl fun c hc => hS c (mem_range.1 hc), sub_eq_iff_eq_add, eq_comm]

theorem bit_lt (hs : G.spectral = true) {i u : ℕ} (hi : i < P.N / 2) (hu : u < G.nb) :
    G.fb + (i * G.nb + u) < bl P G := by
  have : (i + 1) * G.nb ≤ P.N / 2 * G.nb := Nat.mul_le_mul_right _ hi
  rw [bl, gl, if_pos hs]; rw [add_mul] at this; omega

theorem grp_complete (ok : L.Ok) {E : ι → P.Rz}
    (hE : ∀ a, ∀ c < P.N / 2, w₂ (posE P (eIx P (idx a)) c)
      = L.hat c (P.red (E a)) * L.hat (P.N - 1 - c) (P.red (E a)))
    (hg : ∀ j < gl P G, w (go + j) = (cf (gram E) j : ℤ))
    (hb : ∀ p < bl P G, w (bo + p) = L.grpBits G E p)
    (H : G.Test (P.N / 2) L.C.κ L.C.T E) : ∀ x ∈ L.grpCons G idx go bo, x.Holds w w₂ := by
  have hN0 := NeZero.ne P.N
  have hN := ok.even
  rw [grpCons_iff hE]
  have h0 : bitsAt bo G.fb w = (G.F2 - cf (gram E) 0 : ℤ) := by
    rw [bitsAt_apply, ← sum_bitOf H.1]
    exact sum_congr rfl fun u hu => by
      rw [hb u (by have := mem_range.1 hu; rw [bl]; omega), grpBits, glue_left _ _ (mem_range.1 hu)]
  split_ifs with hs
  · rw [gl, if_pos hs] at hg
    have hg0 : w go = (cf (gram E) 0 : ℤ) := hg 0 (by omega)
    refine ⟨fun c hc => ?_, by rw [h0, hg0, Int.cast_sub], fun i hi => ?_⟩
    · rw [pairSum_cast L.hψ ok.pow hN E (by omega), hg0]
      congr 1
      exact sum_congr rfl fun j hj => by rw [hg j (mem_Ico.1 hj).2]
    · rw [Grp.tabSum_cast (g' := cf (gram E)) (by omega) hg, ← Int.cast_sub,
        ← sum_bitOf (H.2 hs i hi), bitsAt_apply]
      refine sum_congr rfl fun u hu => ?_
      have hu := mem_range.1 hu
      rw [add_assoc, add_assoc, hb _ (bit_lt hs hi hu), grpBits, glue_right, add_comm (i * _),
        Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hu, zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  · rw [h0, cf_gram_zero_pairSum L.hψ ok.pow hN, ← map_gram,
      cf_eq _ (Nat.pos_of_ne_zero hN0), Math.PkCert.coeff_map, ← cf_eq, eq_intCast, Int.cast_sub]

end Group

theorem mem_cols (j : P.Col) : j ∈ cols P := by simp [cols]

theorem coeff_eltOf (W : L.Tab) (a : Elem P) (j : Fin P.N) :
    coeff (L.eltOf W a) j = L.coef (eIx P a) j (unroll _ _ W) := by rw [eltOf, coeff_ofCoeff]

theorem prod_eltOf (ok : L.Ok) (W : L.Tab) (a : Elem P) (c : ℕ) (hc : c < P.N / 2) :
    unroll _ _ (L.prodTab W) (posE P (eIx P a) c)
      = L.hat c (L.eltOf W a) * L.hat (P.N - 1 - c) (L.eltOf W a) := by
  have := ok.even
  rw [prod_elem ok W _ hc, hat_eltOf ok _ _ (by omega), hat_eltOf ok _ _ (by omega)]

section Linear
variable (ok : L.Ok) (K : P.FullKey) (W : L.Tab) (w₂ : ℕ → ZMod P.q)

theorem consSub_iff : (∀ x ∈ L.consSub, x.Holds (unroll _ _ W) w₂) ↔
    ∀ b (j : Fin P.N), ¬ P.s ∣ j → coeff ((L.witQ W).kt b) j = 0 := by
  simp only [consSub, List.forall_mem_flatMap, List.forall_mem_map, List.mem_filter,
    List.mem_range, List.mem_finRange, Con.Holds, LinearMap.zero_apply, add_zero, witQ,
    coeff_eltOf, true_implies, decide_eq_true_eq, and_imp]
  exact forall_congr' fun b => ⟨fun H j hj => H j j.2 hj, fun H j hj h => H ⟨j, hj⟩ h⟩

include ok in
theorem consU_iff : (∀ x ∈ L.consU K, x.Holds (unroll _ _ W) w₂) ↔
    ∀ i j, ∀ c < P.N, ∑ a, L.hat c (K.A a i) * L.hat c ((L.witQ W).Pr a j)
      + L.hat c ((L.witQ W).Pu i j) = L.hat c (K.U i j) := by
  simp only [consU, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range,
    List.mem_finRange, mem_cols, Con.Holds, LinearMap.zero_apply, add_zero, witQ, true_implies,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]
  refine forall₂_congr fun i j => forall₂_congr fun c hc => ?_
  simp only [hat_eltOf ok W _ hc]

include ok in
theorem consV_iff : (∀ x ∈ L.consV K, x.Holds (unroll _ _ W) w₂) ↔
    ∀ i j, ∀ c < P.N, ∑ a, L.hat c (K.B a i) * L.hat c ((L.witQ W).Pr a j)
      + L.hat c ((L.witQ W).Pv i j)
      + (if j.2 = i then L.hat c P.tinv * L.hat c ((L.witQ W).kt j.1) else 0)
      = L.hat c (K.V i j) := by
  simp only [consV, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range,
    List.mem_finRange, mem_cols, Con.Holds, LinearMap.zero_apply, add_zero, witQ, true_implies,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]
  refine forall₂_congr fun i j => forall₂_congr fun c hc => ?_
  simp only [hat_eltOf ok W _ hc]
  split_ifs <;> simp

theorem consBit_iff : (∀ x ∈ L.consBit, x.Holds (unroll _ _ W) (unroll _ _ (L.prodTab W))) ↔
    ∀ p, L.bo₀ ≤ p → p < L.nr * L.k → unroll _ _ W p * unroll _ _ W p = unroll _ _ W p := by
  have := L.bo₀_le
  simp only [consBit, List.forall_mem_map, List.mem_range'_1, Con.Holds, LinearMap.neg_apply,
    LinearMap.proj_apply, and_imp, Nat.add_sub_cancel' this]
  refine forall₃_congr fun p h1 h2 => ?_
  rw [prod_bit W h1 h2, neg_add_eq_zero, eq_comm]

end Linear

variable {St : Type} {key : St → P.FullKey} {st : St}

section Honest
variable (w : P.PkWit) (y : Fin L.J → ℤ)

theorem vec_elem (ok : L.Ok) (a : Elem P) {c : ℕ} (hc : c < P.N) :
    L.vec w y (posE P (eIx P a) c) = L.hat c (elt (WitQ.ofWit w) a) := by
  have hp := perm_lt ok.even hc
  have h1 : posE P (eIx P a) c / P.N = eIx P a := by
    rw [posE, add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp, zero_add]
  have h2 : posE P (eIx P a) c % P.N = perm P.N c := by
    rw [posE, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  simp only [vec, h1, h2, perm_perm ok.even hc, Fin.is_lt, dif_pos, Fin.eta,
    Equiv.symm_apply_apply]

theorem not_elem {p : ℕ} (h : L.go₀ ≤ p) : ¬ p / P.N < ne P :=
  not_lt.2 ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (NeZero.ne _))).2 h)

theorem unroll_mid {p : ℕ} (h : L.go₀ + p < L.bo₀) : unroll _ _ (L.table w y) (L.go₀ + p) =
    glue (F := ZMod P.q) (gl P L.C.g₀) (fun j => (cf (gram (grp₀ w.Pr w.Pu)) j : ℤ)) (glue (gl P L.C.g₁)
      (fun j => (cf (gram (grp₁ w.Pv)) j : ℤ)) (glue (gl P L.C.g₂)
      (fun j => (cf (gram fun b => P.incl (w.kt b)) j : ℤ))
      fun i => if h : i < L.J then (y ⟨i, h⟩ : ℤ) else 0)) p := by
  have := L.bo₀_le
  rw [table, unroll_tableOf _ (by omega), vec]
  simp only [dif_neg (not_elem (Nat.le_add_right _ _)), if_pos h, Nat.add_sub_cancel_left]

theorem unroll_bits {p : ℕ} (h : L.bo₀ + p < L.nr * L.k) : unroll _ _ (L.table w y) (L.bo₀ + p) =
    glue (bl P L.C.g₀) (L.grpBits L.C.g₀ (grp₀ w.Pr w.Pu)) (glue (bl P L.C.g₁)
      (L.grpBits L.C.g₁ (grp₁ w.Pv))
      (glue (bl P L.C.g₂) (L.grpBits L.C.g₂ fun b => P.incl (w.kt b)) 0)) p := by
  have := L.go₀_le_bo₀
  rw [table, unroll_tableOf _ h, vec]
  simp only [dif_neg (not_elem (this.trans (Nat.le_add_right _ _))),
    if_neg (not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]

theorem eltOf_table (ok : L.Ok) (a : Elem P) :
    L.eltOf (L.table w y) a = elt (WitQ.ofWit w) a := by
  refine eq_of_hat L.hψ ok.pow fun c hc => ?_
  have := posE_lt ok (eIx P a) hc
  have := L.go₀_le_bo₀
  have := L.bo₀_le
  exact (hat_eltOf ok _ _ hc).trans ((unroll_tableOf _ (by omega)).trans (vec_elem w y ok a hc))

theorem witQ_table (ok : L.Ok) : L.witQ (L.table w y) = WitQ.ofWit w := by
  simp only [witQ, eltOf_table w y ok]; rfl

theorem grpBits_sq {ι : Type} [Fintype ι] (G : Math.PkCert.Grp) (E : ι → P.Rz) (p : ℕ) :
    L.grpBits G E p * L.grpBits G E p = L.grpBits G E p := by
  unfold grpBits glue; split <;> exact bitOf_sq ..

/-- The honest table satisfies the constraints. -/
theorem holds_table (ok : L.Ok) (hC : L.C.Fits P) (hE : w.Encrypts (key st)) (H : L.C.Test w) :
    (L.quad key).Holds st (L.table w y) := by
  have R := H.rel hC L.hψ hE
  have l := L.bits_le
  have l' := L.le_bo₀
  have e₁ : L.bo₁ = L.bo₀ + bl P L.C.g₀ := rfl
  have e₂ : L.bo₂ = L.bo₀ + (bl P L.C.g₀ + bl P L.C.g₁) := add_assoc ..
  have f₁ : L.go₁ = L.go₀ + gl P L.C.g₀ := rfl
  have f₂ : L.go₂ = L.go₀ + (gl P L.C.g₀ + gl P L.C.g₁) := add_assoc ..
  have f₃ : L.yo = L.go₂ + gl P L.C.g₂ := rfl
  have hp := fun a => (funext (eltOf_table w y ok) ▸ prod_eltOf ok (L.table w y) a :
    ∀ c < P.N / 2, _ = L.hat c (elt (WitQ.ofWit w) a) * L.hat _ (elt (WitQ.ofWit w) a))
  simp only [holds_iff, cons, List.forall_mem_append, consSub_iff, consU_iff ok, consV_iff ok,
    consBit_iff, witQ_table w y ok]
  refine ⟨⟨⟨⟨⟨⟨R.sub, R.encU⟩, R.encV⟩,
    grp_complete ok (fun a => ?_) (fun j hj => ?_) (fun p hj => ?_) H.1⟩,
    grp_complete ok (fun a => hp _) (fun j hj => ?_) (fun p hj => ?_) H.2.1⟩,
    grp_complete ok (fun a => hp _) (fun j hj => ?_) (fun p hj => ?_) H.2.2⟩, fun p h1 h2 => ?_⟩
  · cases a <;> exact hp _
  · rw [unroll_mid w y (by omega), glue_left _ _ hj]
  · rw [unroll_bits w y (by omega), glue_left _ _ hj]
  · rw [f₁, add_assoc, unroll_mid w y (by omega), glue_right, glue_left _ _ hj]; rfl
  · rw [e₁, add_assoc, unroll_bits w y (by omega), glue_right, glue_left _ _ hj]; rfl
  · rw [f₂, add_assoc, add_assoc, unroll_mid w y (by omega), glue_right, glue_right, glue_left _ _ hj]
  · rw [e₂, add_assoc, add_assoc, unroll_bits w y (by omega), glue_right, glue_right, glue_left _ _ hj]
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [unroll_bits w y h2]
    unfold glue
    split_ifs <;> first | exact grpBits_sq .. | simp

end Honest

end Sylvanite.Nizk.KeyLayout
