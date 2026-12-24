import MoulinProg.CPA1
/-! Mixed values, weights for the slots and the pairs of the mixed relations. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
open Lean.Grind
attribute [local instance] Semiring.natCast
variable (O : Oracle)

theorem c_mix_step {x g : EP} {y : FP} {s m t k : Nat} (hk : k < 12) (hs : s < 16291530649) (e1 : (nat s : FP) = nat t - nat m)
    (e2 : (nat m : FP) * sc Fields.P = nat y.val * nat (XP.coord (scE * g) k).val) (ht : t = (XP.coord x k).val) :
    s = (XP.coord (x - XP.emb y * g) k).val := by
  have d : k < XP.dim := by rw [dimP]; exact hk
  rw [nat_val, nat_val, scE, XP.coord_smul _ _ _ d] at e2
  have n := sc_ne Md.P
  rw [XP.coord_sub _ _ _ d, XP.coord_smul _ _ _ d, ← val_nat (p := Fields.P) hs, e1, ht, nat_val, show (nat m : FP) = y * XP.coord g k by grind]
theorem mixed_spec {tl sx gam : Vec} {γ : EP} {o c n e : Nat} {f : Nat → FP} (ht : tl.size = 6240) (hγ : IsE XP gam γ) (hc : c ≤ 256)
    (hf : W8 sx o (c * n) f) (bs : Bnd sx 256) (hs : sx.size < 2 ^ 40) (he : e < 2 ^ 31) : j_mixed.Does O [o, c, n, e] [tl, sx, gam] fun _ out =>
      (out 0).size = 6240 ∧ (∀ z, z < 24 ∨ 12 ≤ z % 24 → rd (out 0) z = rd tl z) ∧ ∀ r, r < c → IsE XP (slice (out 0) (24 * r + 24) 12)
        (-γ ^ (e + 1) * lsum (List.range n) fun u => γ ^ (c * u) * XP.emb (f (c * u + r))) := by
  have sg := T8.size hγ
  have hp := T8.md
  have fp := T8.fp
  have s1 := hf.1
  obtain ⟨T, hT⟩ : ∃ T : Nat → Nat → EP, ∀ u r, T u r = -γ ^ (e + 1) * lsum (List.range u) fun u => γ ^ (c * u) * XP.emb (f (c * u + r)) := ⟨_, fun _ _ => rfl⟩
  have T1 : ∀ u r, T (u + 1) r = T u r - XP.emb (f (c * u + r)) * γ ^ (e + 1 + c * u) := fun u r => by
    rw [hT, hT, lsum_range_succ, Semiring.pow_add γ (e + 1)]; grind
  vc_start
  vc_call T8.pow O hγ
  have W := h_j_epow
  vc_call T8.pow O hγ
  have B := h_j_epow
  vc_for (∀ z, z < 24 ∨ 12 ≤ z % 24 → rd tl z = rd tl₀ z) ∧ ∀ v k, v < r → k < 12 → rd tl (24 * v + 24 + k) = 0
  · exact ⟨fun _ _ => rfl, fun _ _ h => by omega⟩
  · vc
    have sz : (slice tl (24 * r + 24) 12).size = 12 := size_slice (by omega)
    refine ⟨fun z hz => ?_, fun v k hv hk => ?_⟩
    · rw [rd_splice_out (by rw [size_zeros]; omega)]; exact inv.1 z hz
    · rw [rd_splice]; split
      · exact rd_zeros
      · next h => rw [size_zeros] at h; exact inv.2 v k (by omega) hk
  have K := inv.1
  vc_for (∀ z, z < 24 ∨ 12 ≤ z % 24 → rd tl z = rd tl₀ z) ∧ (∀ v k, v < c → k < 12 → rd tl (24 * v + 24 + k) = (XP.coord (T u v) k).val) ∧
    IsE XP w (scE * γ ^ (e + 1 + c * u))
  · refine ⟨fun _ _ => rfl, fun v k hv hk => ?_, W⟩
    rw [inv.2 v k hv hk, hT, List.range_zero, lsum_nil, Semiring.mul_zero, XP.coord_zero k (by rw [dimP]; exact hk)]; rfl
  · have I := inv
    have bw := T8.bnd I.2.2
    have e1 : c * u + c ≤ c * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    vc_for (∀ z, z < 24 ∨ 12 ≤ z % 24 → rd tl z = rd tl₀ z) ∧ ∀ v k, v < c → k < 12 →
      rd tl (24 * v + 24 + k) = (XP.coord (T (if v < r then u + 1 else u) v) k).val
    · exact ⟨fun _ _ => rfl, fun v k hv hk => by rw [if_neg (by omega)]; exact I.2.1 v k hv hk⟩
    · have J := inv
      vc_step 1
      have ea : a = (f (c * u + r)).val := by
        rw [h_load64.1, le_slice_zero (Nat.le_refl _)]; exact hf.2 _ (by omega)
      have ba : a < 16291530649 := ea ▸ T8.vlt _
      vc_for (∀ z, z < 24 ∨ 12 ≤ z % 24 → rd tl z = rd tl₀ z) ∧ ∀ v j, v < c → j < 12 →
        rd tl (24 * v + 24 + j) = (XP.coord (T (if v < r ∨ v = r ∧ j < k then u + 1 else u) v) j).val
      · refine ⟨fun _ _ => rfl, fun v j hv hj => ?_⟩
        rw [J.2 v j hv hj]; congr 3; exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
      · have cur := inv.2 r k hi_r hi_k
        rw [if_neg (by omega)] at cur
        have bc : rd tl (24 * r + 24 + k) < 16291530649 := cur ▸ T8.vlt _
        vc
        refine ⟨fun z hz => ?_, fun v j hv hj => ?_⟩
        · rw [rd_wr_ne (by omega)]; exact inv.1 z hz
        · by_cases d : v = r ∧ j = k
          · obtain ⟨rfl, rfl⟩ := d
            rw [rd_wr_same (by omega), if_pos (by omega), T1]
            exact c_mix_step hj h_j_sub.1 h_j_sub.2 (by rw [← ea, ← (isE_iff.1 I.2.2).2 j hj]; exact h_j_montw.2) cur
          · rw [rd_wr_ne (by omega), inv.2 v j hv hj]; congr 3; exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
      · vc
        refine ⟨fun z hz => (inv.1 z hz).trans (J.1 z hz), fun v j hv hj => ?_⟩
        rw [inv.2 v j hv hj]; congr 3; exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
    · vc_call T8.by' O I.2.2 B
      vc
      refine ⟨fun z hz => (inv.1 z hz).trans (I.1 z hz), fun v k hv hk => ?_, T8.cast h_j_eby ?_⟩
      · rw [inv.2 v k hv hk, if_pos hv]
      · rw [Nat.mul_succ, ← Nat.add_assoc, Semiring.pow_add γ (e + 1 + c * u)]; grind
  · vc
    refine ⟨by omega, fun z hz => (inv.1 z hz).trans (K z hz), fun r hr => isE_iff.2 ⟨size_slice (by omega), fun k hk => ?_⟩⟩
    rw [rd_slice_lt hk, inv.2.1 r k hr hk, hT]

theorem slide_spec {tl gam : Vec} {γ : EP} {c : Nat} {X : Nat → EP} (ht : tl.size = 6240) (hγ : IsE XP gam γ) (hc : c ≤ 256)
    (h : ∀ r, r < c → IsE XP (slice tl (24 * r + 24) 12) (X r)) : j_slide.Does O [c] [tl, gam] fun _ out => (out 0).size = 6240 ∧
      (∀ z, z < 24 ∨ 12 ≤ z % 24 → rd (out 0) z = rd tl z) ∧ ∀ r, r < c → IsE XP (slice (out 0) (24 * r + 24) 12) (X r * γ ^ (c - 1 - r)) := by
  have s1 := T8.size hγ
  vc_start
  vc_call T8.pow O hγ
  have W := h_j_epow
  vc_call T8.pow O hγ
  have B := h_j_epow
  vc_for (∀ z, z < 24 ∨ 12 ≤ z % 24 → rd tl z = rd tl₀ z) ∧ IsE XP w (scE * γ ^ i) ∧
    ∀ r, r < c → IsE XP (slice tl (24 * r + 24) 12) (if c ≤ r + i then X r * γ ^ (c - 1 - r) else X r)
  · exact ⟨fun _ _ => rfl, W, fun r hr => by rw [if_neg (by omega)]; exact h r hr⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have a := i3 (c - 1 - i) (by omega)
    rw [if_neg (by omega), show 24 * (c - 1 - i) + 24 = 24 * (c - i) by omega] at a
    vc_call T8.by' O a i2
    have A := h_j_eby
    have sA := T8.size A
    vc_call T8.by' O i2 B
    vc
    refine ⟨fun z hz => (rd_splice_out (by omega)).trans (i1 z hz), T8.cast h_j_eby (by rw [Semiring.pow_add, Semiring.mul_assoc]), fun r hr => ?_⟩
    by_cases e : r = c - 1 - i
    · rw [show 24 * r + 24 = 24 * (c - i) by omega, slice_splice_same sA (by omega), if_pos (by omega), show c - 1 - r = i by omega, e]; exact A
    · rw [slice_splice_out (by omega)]
      refine T8.cast (i3 r hr) ?_
      by_cases d : c ≤ r + i
      · rw [if_pos d, if_pos (by omega)]
      · rw [if_neg d, if_neg (by omega)]
  · vc
    exact ⟨by omega, inv.1, fun r hr => T8.cast (inv.2.2 r hr) (if_pos (by omega))⟩
theorem c_coord_lsum {ι : Type} (l : List ι) (f : ι → EP) {k : Nat} (hk : k < 12) : XP.coord (lsum l f) k = lsum l fun j => XP.coord (f j) k := by
  have d : k < XP.dim := by rw [dimP]; exact hk
  induction l with
  | nil => exact XP.coord_zero k d
  | cons a l ih => rw [lsum_cons, lsum_cons, XP.coord_add _ _ _ d, ih]
theorem emb_had (n i j : Nat) : (Packed.had n i j : EP) = XP.emb (Packed.had n i j) := by
  rw [Packed.had, Packed.had, XP.hom.pow, XP.hom.neg, XP.hom.one]
theorem inv_pow' (x : EP) (n : Nat) : x⁻¹ ^ n = (x ^ n)⁻¹ := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, Field.inv_one]
  | succ n ih => rw [Semiring.pow_succ, Semiring.pow_succ, ih, Field.inv_mul]
theorem slP_val {g : Nat} (h : g < 64) : (if g = 0 then 0 else 128 + g) = (slP g).val := by
  rw [slP, val_nat (by show Index.sl g < 16291530649; unfold Index.sl; split <;> omega)]; rfl
theorem slP_distinct {k : Nat} (h : k ≤ 64) : Distinct slP (List.range k) := Distinct.of_inj List.nodup_range fun a ha b hb e => by
  have a1 := List.mem_range.1 ha; have b1 := List.mem_range.1 hb
  have := (slP_val (g := a) (by omega)).trans ((congrArg Zp.val e).trans (slP_val (g := b) (by omega)).symm)
  split at this <;> split at this <;> omega
theorem range_get {k g : Nat} (h : g < k) : (List.range k)[g]! = g := by simp [h]
theorem slotpt_spec (x : Vec) {k : Nat} (hx : x.size = k) (hk : k ≤ 64) : j_slotpt.Does O [] [x] fun _ out => IsPts (out 0) slP (List.range k) := by
  vc_start
  vc_for ∀ j, j < g → rd x j = (slP j).val
  · intro j h; omega
  · vc
    intro j hj; rw [rd_wr]; split
    · next h => rw [h.1]; exact slP_val (by omega)
    · exact inv j (by omega)
  · vc
    exact ⟨by rw [List.length_range]; omega, fun j hj => by rw [List.length_range] at hj; show _ = (slP (List.range k)[j]!).val; rw [inv j (by omega), range_get hj]⟩
section
variable {ι : Type} [Inhabited ι] [DecidableEq ι] {pt : ι → FP} {G : List ι} {x d : Vec} {y : FP}
theorem nums8 (hx : IsPts x pt G) (hG : Distinct pt G) (hd : IsV d G.length fun k => sc Fields.P * den pt G G[k]!) (hn : G.length < 2 ^ 30) (w : Vec) (v : Nat)
    (hv : v = y.val) (hw : w.size = G.length) : j_nums.Does O [v, 16291530649] [w, d, x] fun _ out =>
      IsV (out 0) G.length fun k => sc Fields.P * lag pt G G[k]! y := hv ▸ nums_spec O Md.P hx hG hw hd hn
theorem lag8 (hx : IsPts x pt G) (hG : Distinct pt G) (hn : G.length ≤ 256) (w : Vec) (v : Nat) (hv : v = y.val) (hw : w.size = G.length) :
    j_lag.Does O [v, 16291530649] [w, x] fun _ out => IsV (out 0) G.length fun k => sc Fields.P * lag pt G G[k]! y :=
  hv ▸ lag_spec O Md.P hx hG hw hn
end
theorem coord_mix {n N e k : Nat} (hN : 2 ^ n = N) (he : e < N) (hk : k < 12) (c : FP) (F : Nat → EP) :
    XP.coord (Packed.mix n (XP.emb c) F e) k = c * lsum (List.range N) fun j => Packed.had n e j * XP.coord (F j) k := by
  subst hN
  have d : k < XP.dim := by rw [dimP]; exact hk
  rw [Packed.mix, if_pos he, XP.coord_smul _ _ _ d, c_coord_lsum _ _ hk, lsum_congr fun j _ => by rw [emb_had, XP.coord_smul _ _ _ d]]
theorem two_pow8 : ((2 : FP) ^ 8) = nat 256 := by decide +kernel
theorem mixed_rows {a h : Vec} {n : Nat} {F : Nat → EP} (A : RowsE a n F) (hn : 256 ≤ n)
    (H : IsV h (12 * 256) fun z => ((2 : FP) ^ 8)⁻¹ * lsum (List.range 256) fun j => Packed.had 8 (z / 12) j * XP.coord (F (0 + (12 * j + z % 12) / 12)) ((12 * j + z % 12) % 12))
    (a' : Vec) (s : a'.size = a.size) (e1 : ∀ z, z < 3072 → rd a' z = rd h z) (e2 : ∀ z, 3072 ≤ z → rd a' z = rd a z) :
    RowsE a' n (Packed.mix 8 (XP.emb ((2 : FP) ^ 8)⁻¹) F) := ⟨by have := A.1; omega, fun z hz => by
  by_cases c : z < 3072
  · have k : z % 12 < 12 := Nat.mod_lt _ (by decide)
    rw [e1 z c, H.2 z (by omega), coord_mix (N := 256) rfl (by omega) k]
    generalize List.range 256 = l
    refine congrArg Zp.val (congrArg (_ * ·) (lsum_congr fun j _ => ?_))
    rw [show 0 + (12 * j + z % 12) / 12 = j by omega, show (12 * j + z % 12) % 12 = z % 12 by omega]
  · rw [e2 z (by omega), A.2 z hz, Packed.mix, if_neg (by omega)]⟩
theorem ups_run {tl hd gam sg : Vec} {γ ς : EP} {κ c : Nat} {y : FP} (ht : tl.size = 6240) (sh : hd.size = 608) (bh : Bnd hd 256) (h6 : rd hd 6 = κ)
    (h2 : rd hd 2 % 2 ^ 7 + 1 = y.val) (hκ : κ ≤ 63) (hc : c ≤ 256) (hck : 256 ≤ c * κ ∧ c * κ ≤ 318) (hγ : IsE XP gam γ) (hς : IsE XP sg ς) (h0 : ς ≠ 0) :
    j_ups.Does O [c] [tl, hd, gam, sg] fun _ out => (out 0).size = 6240 ∧ (∀ z, z < 24 ∨ z % 24 < 12 → rd (out 0) z = rd tl z) ∧
      ∀ r, r < c → IsE XP (slice (out 0) (24 * r + 36) 12) (lsum (List.range κ) fun g => Packed.mix 8 (XP.emb ((2 : FP) ^ 8)⁻¹)
        (fun e => γ ^ (e % c) * ς ^ (e / c + 1)) (c * g + r) * (XP.emb (lag slP (List.range κ) g y) * ς⁻¹ ^ (g + 1))) := by
  have s1 := T8.size hγ
  have s2 := T8.size hς
  have hp := T8.md
  have fp := T8.fp
  obtain ⟨F, hF⟩ : ∃ F : Nat → EP, F = fun e => γ ^ (e % c) * ς ^ (e / c + 1) := ⟨_, rfl⟩
  have mul : ∀ g, g < κ → c * g + c ≤ c * κ := fun g h => by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  rw [← hF]
  vc_start
  vc_step 1
  vc_call T8.pow O hγ
  have B := h_j_epow
  vc_for RowsE a (c * g) F
  · exact ⟨by rw [size_zeros]; omega, fun z hz => by omega⟩
  · have m := mul g (by omega)
    vc_call T8.pow O hς
    vc_call T8.down O h_j_epow
    vc_for RowsE a (c * g + r) F ∧ IsE XP u (γ ^ r * ς ^ (g + 1))
    · exact ⟨inv, T8.cast h_j_vscale (by grind)⟩
    · have su := T8.size inv.2
      vc_step 1
      vc_call T8.by' O inv.2 B
      vc
      refine ⟨⟨by rw [size_splice]; omega, fun z hz => ?_⟩, T8.cast h_j_eby (by rw [Semiring.pow_succ γ r]; grind)⟩
      rw [rd_splice]; split
      · rw [(isE_iff.1 inv.2).2 _ (by omega), show z / 12 = c * g + r by omega, hF, show z - 12 * (c * g + r) = z % 12 by omega]
        dsimp only
        rw [Index.divmod_div _ hi_r, Index.divmod_mod _ hi_r]
      · exact inv.1.2 z (by omega)
    · vc; exact inv.1
  have A : RowsE a (c * κ) F := inv
  have A0 : IsV (slice a 0 3072) (12 * 256) fun z => XP.coord (F (0 + z / 12)) (z % 12) := A.slice (k := 0) (m := 256) (by omega)
  vc_call had_spec O (c := 12) A0 (by decide)
  vc_step 2
  have e256 : j_up_r = (sc Fields.P * ((2 : FP) ^ 8)⁻¹).val := by
    rw [← val_nat (p := Fields.P) h_j_up.1, two_pow8]
    exact congrArg Zp.val (h_j_up.2.trans (congrArg _ h_j_inv.2))
  obtain ⟨M, hM⟩ : ∃ M, M = Packed.mix 8 (XP.emb ((2 : FP) ^ 8)⁻¹) F := ⟨_, rfl⟩
  rw [← hM]
  vc_cut RowsE a (c * κ) M
  · vc_call vscale_spec O Md.P h_j_had e256
    vc
    have z1 := h_j_vscale.1
    have z2 := h_j_had.1
    rw [hM]
    refine mixed_rows A hck.1 h_j_vscale _ (by simp only [size_splice]) (fun z hz => ?_) fun z hz => ?_
    · rw [rd_splice_in (Nat.zero_le _) (by omega) (by simp only [size_splice]; omega)]; rfl
    · rw [rd_splice_out (.inr (by omega))]
      try rw [rd_splice_out (.inr (by omega))]
  have A2 := hcut
  vc_call fun x h1 => slotpt_spec O x (k := κ) h1 (by omega)
  have X := h_j_slotpt
  have lr : (List.range κ).length = κ := List.length_range
  vc_call lag8 O (y := y) X (slP_distinct (by omega)) (by omega)
  have L := h_j_lag
  vc_call fun r h1 => einv_spec O (r := r) h1 hς h0
  vc_call T8.down O h_j_einv
  have I := h_j_vscale
  vc_for (∀ z, z < 24 ∨ z % 24 < 12 → rd tl z = rd tl₀ z) ∧ ∀ v, v < r → IsE XP (slice tl (24 * v + 36) 12) 0
  · exact ⟨fun _ _ => rfl, fun _ h => by omega⟩
  · vc
    have sz : (slice tl (24 * r + 36) 12).size = 12 := size_slice (by omega)
    try simp only [sz]
    refine ⟨fun z hz => ?_, fun v hv => ?_⟩
    · rw [rd_splice_out (by rw [size_zeros]; omega)]; exact inv.1 z hz
    · rw [T8.put_row size_zeros (by omega)]; split
      · exact T8.zero
      · exact inv.2 v (by omega)
  have K := inv.1
  obtain ⟨Y, hY⟩ : ∃ Y : Nat → Nat → EP, ∀ n r, Y n r = lsum (List.range n) fun g =>
    M (c * g + r) * (XP.emb (lag slP (List.range κ) g y) * ς⁻¹ ^ (g + 1)) := ⟨_, fun _ _ => rfl⟩
  vc_for (∀ z, z < 24 ∨ z % 24 < 12 → rd tl z = rd tl₀ z) ∧ ∀ v, v < c → IsE XP (slice tl (24 * v + 36) 12) (Y g v)
  · exact ⟨fun _ _ => rfl, fun v hv => T8.cast (inv.2 v hv) (by rw [hY]; rfl)⟩
  · have J := inv
    have m := mul g (by omega)
    have wv := L.2 g (by omega)
    dsimp only at wv
    rw [range_get (show g < κ by omega)] at wv
    vc_call T8.pow O I
    vc_call fun n hn => T8.scale O (c := n) (w := lag slP (List.range κ) g y) h_j_epow hn
    have U : IsE XP u (scE * (XP.emb (lag slP (List.range κ) g y) * ς⁻¹ ^ (g + 1))) := T8.cast h_j_vscale (by grind)
    vc_for (∀ z, z < 24 ∨ z % 24 < 12 → rd tl z = rd tl₀ z) ∧ ∀ v, v < c → IsE XP (slice tl (24 * v + 36) 12) (Y (if v < r then g + 1 else g) v)
    · exact ⟨fun _ _ => rfl, fun v hv => by rw [if_neg (by omega)]; exact J.2 v hv⟩
    · have cur := inv.2 r hi_r
      rw [if_neg (by omega)] at cur
      vc_call T8.mont O (A2.row (k := c * g + r) (by omega)) U
      vc_call T8.add O cur h_j_emont
      vc
      have z1 := T8.size h_j_vadd
      refine ⟨fun z hz => ?_, fun v hv => ?_⟩
      · rw [rd_splice_out (by omega)]; exact inv.1 z hz
      · rw [T8.put_row z1 (by omega)]; split
        · next e => subst e; rw [if_pos (by omega)]; exact T8.cast h_j_vadd (by rw [hY, hY, lsum_range_succ])
        · have := inv.2 v hv
          rwa [show (if v < r then g + 1 else g) = if v < r + 1 then g + 1 else g by split <;> split <;> omega] at this
    · vc
      exact ⟨fun z hz => (inv.1 z hz).trans (J.1 z hz), fun v hv => by have := inv.2 v hv; rwa [if_pos hv] at this⟩
  · vc
    exact ⟨by omega, fun z hz => (inv.1 z hz).trans (K z hz), fun r hr => T8.cast (inv.2 r hr) (hY _ _)⟩

theorem ups_eq (L : Packed.Log EP) (h : L.sl = fun g => XP.emb (slP g)) (γ ς : EP) (r : Nat) (y : FP) :
    (lsum (List.range L.κ) fun g => Packed.mix L.lg L.c0 (fun e => γ ^ (e % L.c) * ς ^ (e / L.c + 1)) (L.c * g + r) *
      (XP.emb (lag slP (List.range L.κ) g y) * ς⁻¹ ^ (g + 1))) = L.ups γ ς r (XP.emb y) := by
  rw [Packed.Log.ups, interp, h]
  refine lsum_congr fun g _ => ?_
  rw [XP.hom.lag, inv_pow', Packed.Log.upsEnt]
  exact (fun A B C : EP => show A * (C * B) = C * (A * B) by grind) _ _ _

theorem points8 {R : Par} {i : Place} {hd : Vec} (H : Params R i hd) (hl : R.places.length ≤ 128) (x : Vec) (hx : x.size = R.places.length) :
    j_points.Does O [0] [x, hd] fun _ out => IsPts (out 0) ptP R.places :=
  (points_spec O Md.P (x := x) (o := 0) H (by omega) (by omega)).mono fun _ _ h => by rwa [List.drop_zero, hx, List.take_length] at h
theorem lsig_run {R : Par} {i : Place} {hd e sg : Vec} {ς : EP} (H : Params R i hd) (hl : R.places.length ≤ 128) (hG : Distinct ptP R.places)
    (hκ : R.kap ≤ 63) (he : e.size = 12) (hs : IsE XP sg ς) : j_lsig.Does O [] [e, hd, sg] fun _ out =>
      IsE XP (out 0) (scE * lsum (List.range R.kap) fun g => ς ^ (g + 1) * XP.emb (lag ptP R.places i (slP g))) := by
  have sh := H.size
  have bh := H.bnd
  have ss := T8.size hs
  obtain ⟨-, -, -, -, -, p6, p7, p8, p10⟩ := H.par
  have pl : R.places.length = R.S.length + R.N.length := List.length_append
  have ix := List.idxOf_lt_length_of_mem H.me
  have gi : R.places[R.places.idxOf i]! = i := by rw [getElem!_pos R.places _ ix]; exact List.getElem_idxOf ix
  have b10 : rd hd 10 < 128 := by omega
  vc_start
  vc_step 1
  vc_call points8 O H hl
  have X := h_j_points
  vc_call fun d t h1 h2 => dens_spec O Md.P X hG (d := d) (t := t) h1 h2 (by omega)
  have D := h_j_dens.1
  vc_step 1
  vc_for IsE XP e (scE * lsum (List.range g) fun g => ς ^ (g + 1) * XP.emb (lag ptP R.places i (slP g)))
  · rw [he]; exact T8.cast T8.zero (by rw [List.range_zero, lsum_nil]; grind)
  · have sv := slP_val (g := g) (by omega)
    vc_call nums8 O (y := slP g) X hG D (by omega)
    have wv := h_j_nums.2 _ ix
    dsimp only at wv
    rw [gi, ← p10] at wv
    vc_call T8.pow O hs
    vc_call fun n hn => T8.axpy O (c := n) (w := lag ptP R.places i (slP g)) inv h_j_epow hn
    vc
    exact T8.cast h_j_axpy (by rw [lsum_range_succ]; grind)
  · vc
    rwa [p6] at inv
end Threshold.JPf
