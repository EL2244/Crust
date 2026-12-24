import MoulinProg.CPartA
import MoulinProg.CDen
/-! Sums, terms and claims of the checks. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
theorem WE.nil {a : Vec} {o : Nat} {f : Nat → EP} (h : o ≤ a.size) : WE a o 0 f := ⟨h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem WE.snoc {a s : Vec} {o i : Nat} {F : Nat → EP} (h : WE a o i F) (hs : s.size = 96) (w : Wd 8 s 0 12 (XP.coord (F i)))
    (ha : o + 96 * i + 96 ≤ a.size) : WE (Lang.splice a (o + 96 * i) s) o (i + 1) F :=
  (h.keep size_splice fun _ _ h2 => rd_splice_out (.inl h2)).join ((WE.put w hs ha).congr fun j hj => by rw [show j = 0 by omega]; rfl)
theorem WE.cbut {p : Nat → Prop} {a b : Vec} {o n : Nat} {f : Nat → EP} (h : WE a o n f) (k : But p a b) (e : ∀ z, o ≤ z → z < o + 96 * n → ¬ p z) :
    WE b o n f := h.keep k.size fun z h1 h2 => k.same z (e z h1 h2)
theorem WE.le {a : Vec} {o n : Nat} {f : Nat → EP} (h : WE a o n f) : o + 96 * n ≤ a.size := by have := h.1; omega
theorem WE.row0 {a : Vec} {o : Nat} {e : EP} (h : WE a o 1 fun _ => e) : Wd 8 (Lang.slice a o 96) 0 12 (XP.coord e) := h.row (k := 0) (by decide)
theorem chunk44 {s : Vec} {L : List FP} {i n : Nat} (hp : s.toList <+: encP L) (hs : s.size = 54 * n) (hi : i < n) (hL : 12 * n ≤ L.length) :
    (slice s (54 * i) 54).toList <+: encZ (L.drop (12 * i)) := by
  obtain ⟨t, e⟩ := hp
  have a : encP L = encZ (L.take (12 * i)) ++ encZ (L.drop (12 * i)) := by
    rw [← encZ_append (by rw [List.length_take]; omega), List.take_append_drop, encZ_P]
  have la : (encZ (L.take (12 * i))).length = 54 * i := by
    rw [length_encZ, lenZ_P, List.length_take, Nat.min_eq_left (by omega), lenP]; omega
  have := congrArg (List.drop (54 * i)) (e.trans a)
  rw [List.drop_left' la, List.drop_append_of_le_length (by rw [length_toList']; omega)] at this
  rw [toList_slice, ← this]
  exact (List.take_prefix _ _).trans (List.prefix_append _ _)
theorem c_coord_elt (g : Nat → FP) (o k : Nat) (hk : k < 12) : XP.coord (eltAt XP g o) k = g (o + k) := XP.coord_ofCoords _ k hk
theorem z1_true (m : Nat) (g a γ : EP) (v : Nat → EP) : (trueFold m).z1 g a v γ = lsum (List.range 1943) fun j =>
    lag (fun j => XP.emb (ptF j)) (List.range 1943) j γ * if j = 0 then a - lsum (List.range 971) (fun i => g ^ (i + 1) * v (i + 1)) else v j := by
  have e1 : 2 * 972 - 1 = 1943 := rfl
  have e2 : 972 - 1 = 971 := rfl
  rw [← e1, ← e2]; rfl
section
variable {sx : Vec} (bs : Bnd sx 256) (hs : sx.size < 2 ^ 40)
include bs hs
theorem masked_spec {s : Vec} {to fr n k : Nat} {f : Nat → EP} {l : List FP} (hf : WE sx fr n f) (ht : fr + 96 * n ≤ to ∧ to + 96 * n ≤ sx.size)
    (hn : s.size = 54 * n) (hl : s.toList <+: encP (l.drop (12 * k)) ∧ 12 * (k + n) ≤ l.length) :
    j_masked.Does O [to, fr, n] [sx, s] fun _ out => But (Ico to (to + 96 * n)) sx (out 0) ∧
      WE (out 0) to n fun j => f j + eltAt XP (l.getD · 0) (12 * (k + j)) := by
  vc_start
  vc_for But (Ico to (to + 96 * n)) sx₀ sx ∧ WE sx to i fun j => f j + eltAt XP (l.getD · 0) (12 * (k + j))
  · exact ⟨But.refl bs, WE.nil (by omega)⟩
  · have M := hf.cbut inv.1 fun z _ _ => by unfold Ico; omega
    have sz := inv.1.size
    vc_call ld_spec O Md.P (n := 12) sz_a (M.row hi_i) inv.1.bnd.slice (by decide)
    vc_call unpack_spec O Md.P (n := 12) (s := slice s (54 * i) 54) (l := (l.drop (12 * k)).drop (12 * i)) sz_b (size_slice (n := 54) (by omega))
      (by rw [List.length_drop, List.length_drop]; omega) (chunk44 hl.1 hn hi_i (by rw [List.length_drop]; omega)) (by decide)
    vc_call vadd_spec O Md.P h_j_ld h_j_unpack
    have A : IsV a 12 (XP.coord (f i + eltAt XP (l.getD · 0) (12 * (k + i)))) := h_j_vadd.congr fun z hz => by
      rw [XP.coord_add _ _ _ hz, c_coord_elt _ _ _ hz, List.drop_drop, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
        show 12 * k + 12 * i + z = 12 * (k + i) + z by omega]
    vc_call st_spec O Md.P A (size_slice (by omega)) (by decide)
    vc
    exact ⟨inv.1.cput h_j_st.2.1 (by omega) fun _ _ _ => ⟨by omega, by omega⟩, inv.2.snoc h_j_st.1 h_j_st.2.2 (by omega)⟩
  · vc; exact inv
theorem second_spec {inp : Vec} {s oh fr m : Nat} {f : Nat → EP} {l : List FP} (hf : WE sx fr (2 * m) f) (hm : 1 ≤ m ∧ m ≤ 5119)
    (ht : fr + 192 * m ≤ oh ∧ oh + 96 * (2 * m + 1) ≤ sx.size) (hl : Has inp s (encP l) ∧ l.length = 24 * m) (hi : inp.size < 2 ^ 40) :
    j_second.Does O [s, oh, fr, m] [sx, inp] fun _ out => But (Ico oh (oh + 96 * (2 * m + 1))) sx (out 0) ∧
      WE (out 0) oh 1 (fun _ => f 0 + eltAt XP (l.getD · 0) 0) ∧
      WE (out 0) (oh + 192) (2 * m - 1) fun j => f (j + 1) + eltAt XP (l.getD · 0) (12 * (j + 1)) := by
  have hz : Has inp s (encZ l) := by rw [encZ_P]; exact hl.1
  have c1 := hz.chunk (k := 0) (m := 12) rfl (by omega)
  have c2 := hz.chunk (k := 12) (m := 12 * (2 * m - 1)) rfl (by omega)
  have e0 : lenZ Fields.P 0 = 0 := rfl
  have e1 : lenZ Fields.P 12 = 54 := rfl
  have e2 : lenZ Fields.P (12 * (2 * m - 1)) = 54 * (2 * m - 1) := by rw [lenZ_P, lenP]; omega
  rw [e0, e1, encZ_P, Nat.add_zero] at c1
  rw [e1, e2, encZ_P] at c2
  vc_start
  vc_call masked_spec O bs hs (k := 0) (n := 1) (l := l) (hf.sub (k := 0) (by omega)) (by omega) (size_slice (by omega)) ⟨c1.2, by omega⟩
  obtain ⟨b1, w1⟩ := h_j_masked
  have f2 := (hf.sub (k := 1) (m := 2 * m - 1) (by omega)).cbut b1 fun z _ _ => by unfold Ico; omega
  have sz := b1.size
  vc_call masked_spec O b1.bnd (by omega) (k := 1) (l := l) f2 (by omega) (size_slice (by omega)) ⟨c2.2, by omega⟩
  obtain ⟨b2, w2⟩ := h_j_masked
  vc
  refine ⟨(b1.mono fun _ h => by unfold Ico at *; omega).trans (b2.mono fun _ h => by unfold Ico at *; omega),
    (w1.cbut b2 fun z _ _ => by unfold Ico; omega).congr fun j hj => by rw [show j = 0 by omega], w2.congr fun j _ => by rw [Nat.add_comm 1 j]⟩
theorem terma_spec {h e : Vec} {to n : Nat} {f : Nat → EP} {c : EP} (hh : IsEs h n f) (he : IsE XP e (scE * c)) (ht : to + 96 * n ≤ sx.size) :
    j_terma.Does O [to] [sx, h, e] fun _ out => But (Ico to (to + 96 * n)) sx (out 0) ∧ WE (out 0) to n fun j => c * f j := by
  have sh : h.size = 12 * n := hh.1
  have se : e.size = 12 := he.1
  vc_start
  vc_for But (Ico to (to + 96 * n)) sx₀ sx ∧ WE sx to i fun j => c * f j
  · exact ⟨But.refl bs, WE.nil (by omega)⟩
  · have hi : i < n := by omega
    have sz := inv.1.size
    vc_call emont_spec O Md.P extOk_P sz_a (hh.row hi) he
    rw [Lean.Grind.CommSemiring.mul_comm] at h_j_emont
    vc_call st_spec O Md.P (n := 12) h_j_emont (size_slice (by omega)) (by decide)
    vc
    exact ⟨inv.1.cput h_j_st.2.1 (by omega) fun _ _ _ => ⟨by omega, by omega⟩, inv.2.snoc h_j_st.1 h_j_st.2.2 (by omega)⟩
  · vc
    rwa [show 12 * n / 12 = n by omega] at inv
theorem termb_spec {h : Vec} {to fr n c add : Nat} {f g u : Nat → EP} {w : FP} (hh : IsEs h n f) (hg : WE sx fr n g) (hc : c = (sc Fields.P * w).val)
    (ht : fr + 96 * n ≤ to ∧ to + 96 * n ≤ sx.size) (ha : add = 0 ∧ (∀ j, u j = 0) ∨ add = 1 ∧ WE sx to n u) :
    j_termb.Does O [to, fr, c, add] [sx, h] fun _ out => But (Ico to (to + 96 * n)) sx (out 0) ∧
      WE (out 0) to n fun j => u j + XP.emb w * (f j - g j) := by
  have sh : h.size = 12 * n := hh.1
  vc_start
  vc_for But (Ico to (to + 96 * i)) sx₀ sx ∧ WE sx to i fun j => u j + XP.emb w * (f j - g j)
  · exact ⟨But.refl bs, WE.nil (by omega)⟩
  · have hi : i < n := by omega
    have sz := inv.1.size
    have M := hg.cbut inv.1 fun z _ _ => by unfold Ico; omega
    vc_step 1
    vc_call ld_spec O Md.P (n := 12) sz_b (M.row hi) inv.1.bnd.slice (by decide)
    vc_call vsub_spec O Md.P (n := 12) (hh.row hi) h_j_ld
    vc_call vscale_spec O Md.P (IsE.sub Md.P extOk_P h_j_vsub) hc
    have A := IsE.smul Md.P extOk_P h_j_vscale
    vc_cut IsE XP a (u i + XP.emb w * (f i - g i))
    · vc_split
      · have U := ((ha.resolve_left (by omega)).2.sub (k := i) (m := 1) (by omega)).cbut inv.1 fun z _ _ => by unfold Ico; omega
        vc_call ld_spec O Md.P (n := 12) sz_b (WE.row0 (e := u i) (U.congr fun j hj => by rw [show j = 0 by omega]; rfl)) inv.1.bnd.slice (by decide)
        vc_call vadd_spec O Md.P A h_j_ld
        vc
        rw [Lean.Grind.Semiring.add_comm]
        exact IsE.add Md.P extOk_P h_j_vadd
      · vc
        rw [(ha.resolve_right (by omega)).2 i, Lean.Grind.Semiring.add_comm, Lean.Grind.Semiring.add_zero]
        exact A
    · vc_call st_spec O Md.P (n := 12) (by assumption) (size_slice (by omega)) (by decide)
      vc
      exact ⟨(inv.1.mono fun _ h => by unfold Ico at *; omega).cput h_j_st.2.1 (by omega) fun _ _ _ => ⟨by omega, by omega⟩,
        inv.2.snoc h_j_st.1 h_j_st.2.2 (by omega)⟩
  · vc
    rwa [show 12 * n / 12 = n by omega] at inv
theorem rest_spec {z : Vec} {to o n : Nat} {a₁ : EP} {f : Nat → EP} (hz : IsE XP z a₁) (hf : WE sx o n f) (ht : to + 96 ≤ sx.size) :
    j_rest.Does O [to, o, n] [sx, z] fun _ out => But (Ico to (to + 96)) sx (out 0) ∧ WE (out 0) to 1 fun _ => a₁ - lsum (List.range n) f := by
  have sz : z.size = 12 := hz.1
  have so := hf.le
  vc_start
  vc_step 1
  vc_for IsE XP a (a₁ - lsum (List.range i) f)
  · rw [List.range_zero, lsum_nil, show a₁ - 0 = a₁ by grind]; exact hz
  · vc_call ld_spec O Md.P (n := 12) sz_b (hf.row hi_i) bs.slice (by decide)
    vc_call vsub_spec O Md.P (n := 12) inv h_j_ld
    vc
    rw [lsum_range_succ, show a₁ - (lsum (List.range i) f + f i) = a₁ - lsum (List.range i) f - f i by grind]
    exact IsE.sub Md.P extOk_P h_j_vsub
  · vc_call st_spec O Md.P (n := 12) inv (size_slice (by omega)) (by decide)
    vc
    exact ⟨(But.refl bs).cput h_j_st.2.1 (by omega) fun _ _ _ => ⟨by omega, by omega⟩, WE.put h_j_st.2.2 h_j_st.1 ht⟩
theorem ctie_spec {z gam : Vec} {to n : Nat} {a₁ γ : EP} {f : Nat → EP} (hz : IsE XP z a₁) (hγ : IsE XP gam γ) (hf : WE sx (to + 96) n f) :
    j_ctie.Does O [to, n] [sx, z, gam] fun _ out => But (Ico to (to + 96)) sx (out 0) ∧
      WE (out 0) to 1 fun _ => a₁ - lsum (List.range n) fun i => γ ^ (i + 1) * f i := by
  have sz : z.size = 12 := hz.1
  have sg : gam.size = 12 := hγ.1
  have so := hf.le
  vc_start
  vc_step 1
  vc_call epow_spec O Md.P extOk_P (e := 1) (r := zeros 12) size_zeros hγ (by decide)
  have W := h_j_epow
  vc_call epow_spec O Md.P extOk_P (e := 1) (r := zeros 12) size_zeros hγ (by decide)
  have G := h_j_epow
  vc_for IsE XP a (a₁ - lsum (List.range i) fun i => γ ^ (i + 1) * f i) ∧ IsE XP w (scE * γ ^ (i + 1))
  · rw [List.range_zero, lsum_nil, show a₁ - 0 = a₁ by grind]; exact ⟨hz, W⟩
  · vc_call ld_spec O Md.P (n := 12) sz_b (hf.row hi_i) bs.slice (by decide)
    vc_call eby_spec O Md.P extOk_P (x := f i) h_j_ld inv.2
    vc_call vsub_spec O Md.P (n := 12) inv.1 h_j_eby
    have A := IsE.sub Md.P extOk_P h_j_vsub
    vc_call eby_spec O Md.P extOk_P inv.2 G
    vc
    exact ⟨A.cast (by rw [lsum_range_succ]; grind), h_j_eby.cast (by rw [Lean.Grind.Semiring.pow_add γ (i + 1) 1, Lean.Grind.Semiring.mul_assoc])⟩
  · vc_call st_spec O Md.P (n := 12) inv.1 (size_slice (by omega)) (by decide)
    vc
    exact ⟨(But.refl bs).cput h_j_st.2.1 (by omega) fun _ _ _ => ⟨by omega, by omega⟩, WE.put h_j_st.2.2 h_j_st.1 (by omega)⟩
theorem claim1_spec {z x gam y : Vec} {m oh oz : Nat} {g a γ : EP} {v : Nat → EP} (hz : IsE XP z a) (hg : IsE XP gam g) (hy : IsE XP y γ)
    (hx : x.size = 10240 ∧ ∀ j, j < 1944 → rd x j = (ptF j).val) (hv : WE sx (oh + 96) 1942 fun j => v (j + 1))
    (ho : oh + 186624 ≤ oz ∧ oz + 96 ≤ sx.size) : j_claim1.Does O [oh, oz] [sx, z, x, gam, y] fun _ out =>
      But (fun n => Ico oh (oh + 96) n ∨ Ico oz (oz + 96) n) sx (out 0) ∧ (out 1).size = 12 ∧ WE (out 0) oz 1 fun _ => (trueFold m).z1 g a v γ := by
  have sz : z.size = 12 := hz.1
  have sg : gam.size = 12 := hg.1
  have sy : y.size = 12 := hy.1
  have sx' := hx.1
  have r1 : WE sx (oh + 96) 971 fun j => v (j + 1) :=
    (hv.sub (k := 0) (m := 971) (by omega)).congr fun j _ => by rw [Nat.zero_add]
  rw [z1_true]
  vc_start
  vc_call ctie_spec O bs hs hz hg r1
  obtain ⟨b1, w1⟩ := h_j_ctie
  have s1 := b1.size
  generalize a - lsum (List.range 971) (fun i => g ^ (i + 1) * v (i + 1)) = a' at *
  have V : WE sx oh (1 + 1942) fun j => if j = 0 then a' else v j :=
    (w1.congr fun j hj => by rw [if_pos (by omega)]).join ((hv.cbut b1 fun z _ _ => by unfold Ico; omega).congr fun j _ => by
      rw [if_neg (by omega), Nat.add_comm])
  rw [show 1 + 1942 = 1943 from rfl] at V
  vc_call lagr_spec O (n := 1943) (full := 1) size_zeros (.inr ⟨rfl, rfl⟩) hx hy
  vc_call edot_spec O sz h_j_lagr V b1.bnd (by omega)
  vc_call st_spec O Md.P (n := 12) h_j_edot (size_slice (by omega)) (by decide)
  vc
  exact ⟨(b1.mono fun _ h => Or.inl h).cput h_j_st.2.1 (by omega) fun _ _ _ => Or.inr ⟨by omega, by omega⟩, h_j_edot.size8,
    WE.put h_j_st.2.2 h_j_st.1 (by omega)⟩
theorem claim2_spec {z x y : Vec} {m oh oz : Nat} {a γ : EP} {v : Nat → EP} (hz : z.size = 12) (hy : IsE XP y γ) (hm : 1 ≤ m ∧ m ≤ 5119)
    (hx : x.size = 10240 ∧ ∀ j, j < 10240 → rd x j = j) (ha : WE sx oz 1 fun _ => a) (h0 : WE sx oh 1 fun _ => v 0)
    (hv : WE sx (oh + 192) (2 * m - 1) fun j => v (j + 2)) : j_claim2.Does O [m, oh, oz] [z, sx, x, y] fun _ out =>
      But (Ico (oh + 96) (oh + 192)) sx (out 1) ∧ IsE XP (out 0) ((trueFold m).z2 a v γ) := by
  have sy : y.size = 12 := hy.1
  have sx' := hx.1
  have l1 := ha.le
  have l2 := hv.le
  have r1 : WE sx (oh + 192) (m - 1) fun j => v (j + 2) :=
    (hv.sub (k := 0) (m := m - 1) (by omega)).congr fun j _ => by rw [Nat.zero_add]
  vc_start
  vc_call ld_spec O Md.P (n := 12) hz ha.row0 bs.slice (by decide)
  vc_call rest_spec O bs hs (a₁ := a) h_j_ld r1 (by omega)
  obtain ⟨b1, w1⟩ := h_j_rest
  have s1 := b1.size
  have V : WE sx oh (1 + 1 + (2 * m - 1)) fun j => if j = 1 then a - lsum (List.range (m - 1)) (fun i => v (i + 2)) else v j :=
    (((h0.cbut b1 fun z _ _ => by unfold Ico; omega).congr fun j hj => by rw [if_neg (by omega), show j = 0 by omega]).join
      (w1.congr fun j hj => by rw [if_pos (by omega)])).join ((hv.cbut b1 fun z _ _ => by unfold Ico; omega).congr fun j _ => by
        rw [if_neg (by omega), Nat.add_comm])
  rw [show 1 + 1 + (2 * m - 1) = 2 * m + 1 by omega] at V
  vc_call lagi_spec O (n := 2 * m + 1) (by first | exact size_zeros | exact size_slice (by rw [size_zeros]; omega)) (by omega) hx hy
  vc_call edot_spec O (by assumption) h_j_lagi V b1.bnd (by omega)
  vc
  exact ⟨b1, h_j_edot⟩
theorem blind_spec {p : Nat} [FermatPrime p] {E : Type} [Lean.Grind.Field E] {X : Ext (Zp p) E} (hp : Md p) (hX : ExtOk X) {r g : Vec} {o n s : Nat}
    {γ : E} {f : Nat → Zp p} (hr : r.size = X.dim) (hg : IsE X g γ) (h8 : s = 8 ∨ s = 4) (hf : Wd s sx o (n + X.dim) f) (hn : n < 2 ^ 32) :
    j_blind.Does O [o, n, s, p] [r, sx, g] fun _ out => IsE X (out 0) (eltAt X f n + lsum (List.range n) fun t => γ ^ (t + 1) * X.emb (f t)) := by
  have hd : X.dim ≤ 32 := by have := hX.le; split at this <;> omega
  have so := hf.1
  rw [Nat.mul_add] at so
  have w1 : Wd s (slice sx (o + s * n) (s * X.dim)) 0 X.dim fun k => f (n + k) := by
    have := (hf.sub (k := n) (m := X.dim) (Nat.le_refl _)).slice (u := o + s * n) (l := s * X.dim) (Nat.le_refl _) (Nat.le_refl _) (by omega)
    rwa [Nat.sub_self] at this
  have w2 : Wd s (slice sx o (s * n)) 0 n f := by
    have := (hf.sub (k := 0) (m := n) (by omega)).slice (u := o) (l := s * n) (by omega) (by omega) (by omega)
    rw [Nat.mul_zero, Nat.add_zero, Nat.sub_self] at this
    exact this.congr fun _ _ => by rw [Nat.zero_add]
  vc_start
  vc_cut IsE X r (eltAt X f n)
  · vc_split
    · subst hc
      have w3 := (congrArg (fun m => Wd 8 (slice sx (o + 8 * n) (8 * m)) 0 X.dim _) hr).mpr w1
      first | vc_call ld_spec O hp hr w1 bs.slice (by omega) | vc_call ld_spec O hp hr w3 bs.slice (by omega)
      vc
      exact IsE.of_isV h_j_ld
    · obtain rfl : s = 4 := by omega
      have w3 := (congrArg (fun m => Wd 4 (slice sx (o + 4 * n) (4 * m)) 0 X.dim _) hr).mpr w1
      first | vc_call ld4_spec O hp hr w1 bs.slice (by omega) | vc_call ld4_spec O hp hr w3 bs.slice (by omega)
      vc
      exact IsE.of_isV h_j_ld4
  · have sn : s * n ≤ 8 * n := Nat.mul_le_mul_right _ (by omega)
    vc_call combw_spec O hp hX (e := 0) (by assumption) hg h8 (size_slice (by omega)) w2 bs.slice (by decide) hn
    vc
    simpa only [Nat.zero_add] using h_j_combw
theorem cmove_spec {to fr : Nat} {e : EP} (h : WE sx fr 1 fun _ => e) (ht : to + 96 ≤ sx.size) :
    j_cmove.Does O [to, fr] [sx] fun _ out => But (Ico to (to + 96)) sx (out 0) ∧ WE (out 0) to 1 fun _ => e := by
  have l := h.le
  vc_start
  vc_call ld_spec O Md.P (n := 12) size_zeros h.row0 bs.slice (by decide)
  vc_call st_spec O Md.P (n := 12) h_j_ld (size_slice (by omega)) (by decide)
  vc
  exact ⟨(But.refl bs).cput h_j_st.2.1 (by omega) fun _ _ _ => ⟨by omega, by omega⟩, WE.put h_j_st.2.2 h_j_st.1 ht⟩
end
end Threshold.JPf
