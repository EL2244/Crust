import MoulinProg.KRoundA
/-! Contracts: the opened seeds and the rows of the audit. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
open KR
theorem KR.seeds_len {ks : Vec} (h1 : ks.size = 75048) : ∀ l : List Nat, (∀ c ∈ l, c < 64) → (l.map (seedAt ks)).flatten.length = 64 * l.length
  | [], _ => rfl
  | c :: l, h => by
    have := h c (by simp)
    rw [List.map_cons, List.flatten_cons, List.length_append, seeds_len h1 l fun x hx => h x (by simp [hx])]
    simp [seedAt, cut]; omega
theorem opened_spec {a ks aud : Vec} {k t : Nat} (ba : Bnd a 256) (sa : a.size < 2 ^ 40) (h1 : ks.size = 75048) (bk : Bnd ks 256) (h2 : aud.size = 64)
    (b2 : Bnd aud 64) (hk : k ≤ 64) (ht : t + 64 * k ≤ a.size) : j_opened.Does O [k, t] [a, ks, aud] fun _ out =>
      Only a (out 0) [(t, t + 64 * k)] ∧ Has (out 0) t ((aud.toList.take k).map (seedAt ks)).flatten := by
  vc_start
  vc_for Only a₀ a [(t, t + 64 * k)] ∧ Has a t ((aud.toList.take u).map (seedAt ks)).flatten
  · exact ⟨Only.refl ba _, by simp [Has, cut]; omega⟩
  · have := b2 u
    vc
    have sz : (slice ks (34088 + 64 * rd aud u) 64).size = 64 := size_slice (by omega)
    have l := seeds_len h1 (aud.toList.take u) fun c hc => b2.mem (List.mem_of_mem_take hc)
    rw [List.length_take, Nat.min_eq_left (by rw [length_toList']; omega)] at l
    refine ⟨only_grow inv.1 bk.slice ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    rw [List.take_add_one, List.map_append, List.flatten_append, Has.append, l]
    refine ⟨inv.2.keep size_splice fun n _ h => rd_splice_out (.inl (by omega)), ?_⟩
    have e : aud.toList[u]? = some (rd aud u) := by
      rw [rd_of_lt (by omega)]; simp
    rw [e]
    have := Has.splice (a := a) (o := t + 64 * u) (b := slice ks (34088 + 64 * rd aud u) 64) (by omega)
    rw [toList_slice] at this
    simpa [seedAt, cut] using this
  · vc; exact inv
theorem audit_spec {a rows aud : Vec} {k np ox oy t : Nat} {f : Nat → FP} {uq : Nat → Fq} {l : List Nat} (ba : Bnd a 256) (sa : a.size < 2 ^ 40)
    (hr : rows.size = 14080 * k) (br : Bnd rows 256) (h2 : aud.size = 64) (hl : aud.toList.take k = l) (hk : k ≤ 32) (hc : ∀ c ∈ l, c < np)
    (hx : W8 a ox (2816 * np) f) (hy : W4 a oy (2816 * np) uq) (ht : t + 300 ≤ a.size) :
    let row := fun {F : Type} [Lean.Grind.Field F] (x : Nat → F) (j : Nat) => lsum (List.range (2816 * k)) fun n =>
      if (rd rows (352 * k * j + n / 8)).testBit (n % 8) then x (2816 * l.getD (n / 2816) 0 + n % 2816) else 0
    j_audit.Does O [k, ox, oy, t] [a, rows, aud] fun _ out => Only a (out 0) [(t, t + 300)] ∧
      Has (out 0) t (body ⟨tab 40 (row fun n => ((rowL.lam (n % 2816) : Int) : FP) * f n), tab 40 (row uq)⟩) := by
  intro row
  vc_start
  vc_for ∀ j, j < 120 → rd s j = Num.sumN u (S3 rows k l f uq j)
  · exact fun j _ => rd_zeros
  · have e : l.getD u 0 = rd aud u := by
      rw [← hl, ← getD_toList, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi_u]
    have hu : rd aud u < np := hc _ (by
      rw [← e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← hl]; simp; omega)]; exact List.getElem_mem _)
    have m1 : 2816 * rd aud u + 2816 ≤ 2816 * np := by omega
    have x1 := hx.1
    have y1 := hy.1
    have wx := (Wd.sub (w8_iff.1 hx) m1).slice (u := ox + 22528 * rd aud u) (l := 22528) (by omega) (by omega) (by omega)
    have wy := (Wd.sub (w4_iff.1 hy) m1).slice (u := oy + 11264 * rd aud u) (l := 11264) (by omega) (by omega) (by omega)
    rw [show ox + 8 * (2816 * rd aud u) - (ox + 22528 * rd aud u) = 0 by omega] at wx
    rw [show oy + 4 * (2816 * rd aud u) - (oy + 11264 * rd aud u) = 0 by omega] at wy
    vc_call (fun (z : Vec) (hz : z.size = 2816) => ld_spec O Md.P hz wx ba.slice (by decide))
    vc_call (fun (z : Vec) (hz : z.size = 2816) => ld4_spec O Md.q hz wy ba.slice (by decide))
    have bx : Bnd x (2 ^ 44) := h_j_ld.bnd.mono (by decide)
    have by' : Bnd y (2 ^ 44) := h_j_ld4.bnd.mono (by decide)
    vc_for ∀ i, i < 120 → rd s i = Num.sumN (if i % 40 < j then u + 1 else u) (S3 rows k l f uq i)
    · intro i hi; rw [if_neg (by omega)]; exact inv i hi
    · have bs : ∀ i, Num.sumN u (S3 rows k l f uq i) ≤ 32 * (2816 * 2 ^ 44) := fun i =>
        Nat.le_trans (sumN_bound fun _ _ => S3_le) (Nat.mul_le_mul_right _ (by omega))
      have i0 := inv j (by omega)
      have i1 := inv (40 + j) (by omega)
      have i2 := inv (80 + j) (by omega)
      rw [if_neg (by omega)] at i0 i1 i2
      have c0 := bs j
      have c1 := bs (40 + j)
      have c2 := bs (80 + j)
      have mk : k * j + u < 40 * k := by
        have : k * (j + 1) ≤ k * 40 := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at this; omega
      have r0 : rs (slice rows (352 * (k * j + u)) 160) 0 (slice x 0 1280).size (rd (slice x 0 1280)) = S3 rows k l f uq j u := by
        rw [S3, if_pos hi_j, e]; exact rs_slice (by omega) (by omega) fun n hn => by rw [Nat.zero_add]; exact h_j_ld.get (by omega)
      have r1 : rs (slice rows (352 * (k * j + u) + 160) 192) 0 (slice x 1280 1536).size (rd (slice x 1280 1536)) = S3 rows k l f uq (40 + j) u := by
        rw [S3, if_neg (by omega), if_pos (by omega), e, show 40 + j - 40 = j by omega]
        exact rs_slice (by omega) (by omega) fun n hn => h_j_ld.get (by omega)
      have r2 : rs (slice rows (352 * (k * j + u)) 352) 0 y.size (rd y) = S3 rows k l f uq (80 + j) u := by
        rw [S3, if_neg (by omega), if_neg (by omega), e, show 80 + j - 80 = j by omega]
        have := rs_slice (r := rows) (o := 352 * (k * j + u)) (l := 352) (x := y) (lo := 0) (m := 2816)
          (g := fun n => (uq (2816 * rd aud u + n)).val) (by omega) (by omega) fun n hn => by rw [Nat.zero_add]; exact h_j_ld4.get hn
        rwa [slice_all sz_y] at this
      have l0 := @S3_le rows k l f uq j u
      have l1 := @S3_le rows k l f uq (40 + j) u
      have l2 := @S3_le rows k l f uq (80 + j) u
      have z0 : (slice x 0 1280).size = 1280 := size_slice (by omega)
      have z1 : (slice x 1280 1536).size = 1536 := size_slice (by omega)
      vc
      subst ho
      rw [h_j_rowsum_0.1, h_j_rowsum_1.1, h_j_rowsum.1, r0, r1, r2, i0, i1, i2]
      intro i hi
      simp only [rd_wr, size_wr, sz_s]
      split
      · rename_i c; rw [c.1, if_pos (by omega)]; rfl
      split
      · rename_i c; rw [c.1, if_pos (by omega)]; rfl
      split
      · rename_i c; rw [c.1, if_pos (by omega)]; rfl
      · rw [inv i hi, show (if i % 40 < j then u + 1 else u) = if i % 40 < j + 1 then u + 1 else u by split <;> split <;> omega]
    · vc
      exact fun i hi => by rw [inv i hi, if_pos (by omega)]
  · vc_for ∀ i, i < 120 → rd s i = if i < j then (row (fun n => ((rowL.lam (n % 2816) : Int) : FP) * f n) i).val
      else if 80 ≤ i ∧ i < 80 + j then (row uq (i - 80)).val else Num.sumN k (S3 rows k l f uq i)
    · intro i hi; rw [if_neg (by omega), if_neg (by omega)]; exact inv i hi
    · have bs : ∀ i, Num.sumN k (S3 rows k l f uq i) ≤ 32 * (2816 * 2 ^ 44) := fun i =>
        Nat.le_trans (sumN_bound fun _ _ => S3_le) (Nat.mul_le_mul_right _ (by omega))
      have i0 := inv j (by omega)
      have i1 := inv (40 + j) (by omega)
      have i2 := inv (80 + j) (by omega)
      rw [if_neg (by omega), if_neg (by omega)] at i0 i1 i2
      have c0 := bs j
      have c1 := bs (40 + j)
      have c2 := bs (80 + j)
      have hP := Md.P
      have eP := @rowP rows k l f uq j hi_j
      have eQ := @rowQ rows k l f uq j hi_j
      vc
      rotate_left
      · exact instFermatPrimeP
      · exact instFermatPrimeP
      · exact instFermatPrimeP
      have a1 : (nat j_add_r : FP) = nat j_mul_r + nat j_mul_r_2 := h_j_add.2
      have a2 : (nat j_mul_r : FP) = nat j_redp_r * nat 486 := h_j_mul_0.2
      have a3 : (nat j_mul_r_2 : FP) = nat j_redp_r_2 * nat 108 := h_j_mul.2
      have a4 : (nat j_redp_r : FP) = nat (rd s j) := nat_mod (by rw [h_j_redp_0.1]; exact Nat.mod_mod _ _)
      have a5 : (nat j_redp_r_2 : FP) = nat (rd s (40 + j)) := nat_mod (by rw [h_j_redp.1]; exact Nat.mod_mod _ _)
      have a6 : (nat j_redq_r : Fq) = nat (rd s (80 + j)) := nat_mod (by rw [h_j_redq.1]; exact Nat.mod_mod _ _)
      rw [a2, a3, a4, a5, i0, i1, eP] at a1
      rw [i2, eQ] at a6
      have b1 : j_add_r = (row (fun n => ((rowL.lam (n % 2816) : Int) : FP) * f n) j).val := (val_nat (p := Fields.P) h_j_add.1).symm.trans (congrArg _ a1)
      have b2 : j_redq_r = (row uq j).val := (val_nat (p := Fields.q) h_j_redq.2).symm.trans (congrArg _ a6)
      clear a1 a2 a3 a4 a5 a6 eP eQ
      intro i hi
      simp only [rd_wr, size_wr, sz_s]
      split
      · rename_i c; rw [c.1, if_neg (by omega), if_pos (by omega), b2, show 80 + j - 80 = j by omega]
      split
      · rename_i c; rw [c.1, if_pos (by omega), b1]
      · rw [inv i hi]
        by_cases c1 : i < j
        · rw [if_pos c1, if_pos (by omega)]
        · rw [if_neg c1, if_neg (show ¬ i < j + 1 by omega)]
          by_cases c2 : 80 ≤ i ∧ i < 80 + j
          · rw [if_pos c2, if_pos (by omega)]
          · rw [if_neg c2, if_neg (by omega)]
    · have v1 : IsV (slice s 0 40) 40 (row fun n => ((rowL.lam (n % 2816) : Int) : FP) * f n) :=
        ⟨size_slice (by omega), fun i hi => by rw [rd_slice_lt hi, Nat.zero_add, inv i (by omega), if_pos hi]⟩
      have v2 : IsV (slice s 80 40) 40 (row uq) :=
        ⟨size_slice (by omega), fun i hi => by
          rw [rd_slice_lt hi, inv _ (by omega), if_neg (by omega), if_pos (by omega), show 80 + i - 80 = i by omega]⟩
      vc_call (fun (z : Vec) (hz : z.size = 180) => pack_spec O Md.P v1 hz (by decide))
      vc_call (fun (z : Vec) (hz : z.size = 120) => pack_spec O Md.q v2 hz (by decide))
      vc
      have b1 : Bnd a'_0 256 := Bnd.of_lt (by decide) fun n hn => encZ_bytes _ _ (by rw [← h_j_pack_0, rd_of_lt hn]; simp)
      have b2 : Bnd a' 256 := Bnd.of_lt (by decide) fun n hn => encZ_bytes _ _ (by rw [← h_j_pack, rd_of_lt hn]; simp)
      refine ⟨only_grow (only_grow (Only.refl ba _) b1 ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩) b2
        ⟨_, List.mem_singleton_self _, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
      rw [body, ← encZ_P, ← encZ_Q, ← h_j_pack_0, ← h_j_pack, Has.append, length_toList', sz_a'_0]
      exact ⟨(Has.splice (by omega)).keep size_splice fun n _ h => rd_splice_out (.inl (by rw [length_toList'] at h; omega)),
        Has.splice (by rw [size_splice]; omega)⟩
end Threshold.JPf
