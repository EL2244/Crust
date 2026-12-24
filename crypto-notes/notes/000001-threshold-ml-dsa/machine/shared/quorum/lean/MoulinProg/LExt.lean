import MoulinProg.LExtB
/-! Contracts for sums with powers and for weights in the extensions. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

section
variable {E : Type} [Lean.Grind.Field E] {X : Ext (Zp p) E}
theorem IsE.put {A b : Vec} {e : E} (h : IsE X b e) (hA : X.dim ≤ A.size) : IsE X (Lang.slice (Lang.splice A 0 b) 0 X.dim) e := by
  rw [slice_splice_same h.size (by omega)]; exact h
theorem le_x_coord_lsum {ι : Type} (l : List ι) (g : ι → E) {k : Nat} (hk : k < X.dim) : X.coord (lsum l g) k = lsum l fun i => X.coord (g i) k := by
  induction l with
  | nil => exact X.coord_zero k hk
  | cons a l ih => rw [lsum_cons, lsum_cons, X.coord_add _ _ k hk, ih]
theorem le_x_combw_aux (hp : Md p) (hX : ExtOk X) {r : Vec} {ξ : E} {g w : Vec} {γ : E} {e s N : Nat} {f : Nat → Zp p} (hr : IsE X r ξ) (hg : IsE X g γ)
    (hs : s = 8 ∨ s = 4) (hw : w.size = s * N) (h : Wd s w 0 N f) (bw : Bnd w 256) (he : e < 2 ^ 32) (hN : N < 2 ^ 32) :
    j_combw.Does O [e, s, p] [r, g, w] fun _ out => IsE X (out 0) (ξ + lsum (List.range N) fun t => γ ^ (e + t + 1) * X.emb (f t)) := by
  have := hp.lt; have := hX.pos; have := hX.le32; have sr := hr.size
  have en : s * N / s = N := Nat.mul_div_cancel_left _ (by omega)
  have : s * N ≤ 8 * N := Nat.mul_le_mul_right _ (by omega)
  vc_start; vc_step 1; subst hd
  vc_step 1
  obtain rfl : N = n := by omega
  vc_call epow_spec O hp hX (by first | exact size_zeros | assumption | (apply size_slice; omega)) hg (by omega)
  have C := h_j_epow
  vc_call epow_spec O hp hX (by first | exact size_zeros | assumption | (apply size_slice; omega)) hg (by omega)
  have B := h_j_epow
  rw [Semiring.pow_one] at B
  vc_for IsE X (Lang.slice cur 0 X.dim) (X.emb (sc p) * γ ^ (t + 1)) ∧ ∀ k, k < X.dim → ∀ u, u < t →
    rd w0 (64 * k + u) = (X.coord (X.emb (sc p) * γ ^ (u + 1)) k).val % 2 ^ 22 * 1 ∧ rd w1 (64 * k + u) = (X.coord (X.emb (sc p) * γ ^ (u + 1)) k).val / 2 ^ 22 * 1
  · exact ⟨C.put (by simp; omega), fun _ _ _ h => by omega⟩
  · obtain ⟨I, J⟩ := inv
    vc_for ∀ j, j < X.dim → ∀ u, u < t ∨ (u = t ∧ j < k) →
      rd w0 (64 * j + u) = (X.coord (X.emb (sc p) * γ ^ (u + 1)) j).val % 2 ^ 22 * 1 ∧ rd w1 (64 * j + u) = (X.coord (X.emb (sc p) * γ ^ (u + 1)) j).val / 2 ^ 22 * 1
    · exact fun j hj u hu => J j hj u (by omega)
    · have e1 : rd cur k = (X.coord (X.emb (sc p) * γ ^ (t + 1)) k).val := by
        rw [← IsV.get I hi_k, rd_slice, if_pos hi_k, Nat.zero_add]
      have := val_lt (X.coord (X.emb (sc p) * γ ^ (t + 1)) k)
      vc!
      · intro j hj u hu
        rw [rd_wr, rd_wr]
        by_cases c : 64 * j + u = 64 * k + t
        · obtain ⟨rfl, rfl⟩ : j = k ∧ u = t := by omega
          rw [if_pos (by omega), if_pos (by omega), e1, Nat.mul_one, Nat.mul_one]; exact ⟨rfl, rfl⟩
        · rw [if_neg (by omega), if_neg (by omega)]; exact inv j hj u (by omega)
      all_goals omega
    · vc_call eby_spec O hp hX I B
      vc
      exact ⟨(h_j_eby.cast (by rw [Semiring.pow_succ γ (t + 1)]; grind)).put (by omega), fun j hj u hu => inv j hj u (by omega)⟩
  · have T := inv.2
    clear C B
    vc_call epow_spec O hp hX (by first | exact size_zeros | assumption | (apply size_slice; omega)) hg he
    have C := h_j_epow
    vc_call epow_spec O hp hX (by first | exact size_zeros | assumption | (apply size_slice; omega)) hg (by omega)
    have B := h_j_epow
    vc_for IsE X r (ξ + lsum (List.range (64 * b - (64 * b - N))) fun t => γ ^ (e + t + 1) * X.emb (f t)) ∧
      IsE X (Lang.slice cur 0 X.dim) (X.emb (sc p) * γ ^ (e + 64 * b))
    · exact ⟨hr.cast (by simp only [Nat.mul_zero, Nat.zero_sub, List.range_zero, lsum_nil]; grind), C.put (by omega)⟩
    · obtain ⟨I, J⟩ := inv
      vc_step 1
      have m1 : m ≤ 64 ∧ 64 * b + m ≤ N ∧ 64 * (b + 1) - (64 * (b + 1) - N) = 64 * b + m ∧ 64 * b - (64 * b - N) = 64 * b := by split at hm <;> omega
      have hs' := h.sub (k := 64 * b) (m := m) m1.2.1
      vc_cut IsV (Lang.slice v 0 m) m fun t => f (64 * b + t)
      · vc_split
        · subst hc
          vc_call ld_spec O hp (n := m) (f := fun t => f (64 * b + t)) (by first | exact size_zeros | assumption | (apply size_slice; omega))
            (by have := hs'.slice (u := 512 * b) (l := 8 * m) (by omega) (by omega) (by omega)
                rwa [show 0 + 8 * (64 * b) - 512 * b = 0 by omega] at this) bw.slice (by omega)
          vc
          rw [slice_splice_same h_j_ld.size (by omega)]; exact h_j_ld
        · obtain rfl : s = 4 := by omega
          vc_call ld4_spec O hp (n := m) (f := fun t => f (64 * b + t)) (by first | exact size_zeros | assumption | (apply size_slice; omega))
            (by have := hs'.slice (u := 256 * b) (l := 4 * m) (by omega) (by omega) (by omega)
                rwa [show 0 + 4 * (64 * b) - 256 * b = 0 by omega] at this) bw.slice (by omega)
          vc
          rw [slice_splice_same h_j_ld4.size (by omega)]; exact h_j_ld4
      · vc_call split_spec O hp hcut (by first | exact size_zeros | assumption | (apply size_slice; omega)) (by first | exact size_zeros | assumption | (apply size_slice; omega)) (by omega : 1 ≤ 17)
        have S := h_j_split
        vc_for Fill x x₀ (fun k => (X.coord (lsum (List.range m) fun t => γ ^ (t + 1) * X.emb (f (64 * b + t))) k).val) k
        · exact Fill.start
        · vc_call dotl_spec O hp (c := fun _ => 1) (u := fun u => X.coord (X.emb (sc p) * γ ^ (u + 1)) k) (m := m)
            ⟨⟨size_slice (by omega), fun u hu => by beta_goal; rw [rd_slice, if_pos hu, (T k hi_k u (by omega)).1]⟩,
             ⟨size_slice (by omega), fun u hu => by beta_goal; rw [rd_slice, if_pos hu, (T k hi_k u (by omega)).2]⟩⟩ S (C := 1) (fun _ _ => Nat.le_refl _)
            (by omega) (by split <;> omega)
          vc
          refine inv.wr (by omega) (eq_val h_j_dotl.1 (cancel_sc hp ?_))
          rw [h_j_dotl.2, le_x_coord_lsum _ _ hi_k, ← lsum_mul_right]
          refine lsum_congr fun t _ => ?_
          rw [le_x_zcomm (γ ^ (t + 1)), X.coord_smul _ _ _ hi_k, X.coord_smul _ _ _ hi_k, nat_one]; grind
        · have Xx : IsE X (Lang.slice x 0 X.dim) (lsum (List.range m) fun t => γ ^ (t + 1) * X.emb (f (64 * b + t))) :=
            ⟨size_slice (by omega), fun k hk => by beta_goal; rw [rd_slice, if_pos hk, Nat.zero_add, inv.on hk]⟩
          vc_call eby_spec O hp hX Xx J
          have Y := h_j_eby
          vc_call vadd_spec O hp I Y
          vc_call eby_spec O hp hX J B
          vc
          refine ⟨(IsE.add hp hX h_j_vadd).cast ?_, (h_j_eby.cast ?_).put (by omega)⟩
          · rw [m1.2.2.1, m1.2.2.2, lsum_range_add, ← lsum_mul_right, Semiring.add_assoc]
            congr 2
            refine lsum_congr fun t _ => ?_
            rw [show e + (64 * b + t) + 1 = (t + 1) + (e + 64 * b) by omega, Semiring.pow_add γ (t + 1)]; grind
          · rw [show e + 64 * (b + 1) = e + 64 * b + 64 by omega, Semiring.pow_add γ (e + 64 * b)]; grind
    · vc
      have := inv.1
      rwa [show 64 * ((N + 63) / 2 ^ 6) - (64 * ((N + 63) / 2 ^ 6) - N) = N by omega] at this
theorem combw_spec (hp : Md p) (hX : ExtOk X) {r : Vec} {x : E} {g w : Vec} {γ : E} {e s n : Nat} {f : Nat → Zp p} (hr : IsE X r x) (hg : IsE X g γ)
    (hs : s = 8 ∨ s = 4) (hw : w.size = s * n) (h : Wd s w 0 n f) (bw : Bnd w 256) (he : e < 2 ^ 32) (hn : n < 2 ^ 32) :
    j_combw.Does O [e, s, p] [r, g, w] fun _ out => IsE X (out 0) (x + lsum (List.range n) fun t => γ ^ (e + t + 1) * X.emb (f t)) :=
  le_x_combw_aux O hp hX hr hg hs hw h bw he hn
end
/-- Row k of a, of twelve words, is the element f k. -/
def IsEs (a : Vec) (n : Nat) (f : Nat → EP) : Prop := IsV a (12 * n) fun z => XP.coord (f (z / 12)) (z % 12)
theorem le_x_dimP : XP.dim = 12 := spec_fields.1.1
theorem IsEs.row {a : Vec} {n k : Nat} {f : Nat → EP} (h : IsEs a n f) (hk : k < n) : IsE XP (Lang.slice a (12 * k) 12) (f k) := by
  unfold IsE; rw [le_x_dimP]
  exact (IsV.slice h (o := 12 * k) (m := 12) (by omega)).congr fun i hi => by
    rw [show (12 * k + i) / 12 = k by omega, show (12 * k + i) % 12 = i by omega]
theorem le_x_lprod_others {ι R : Type} [Inhabited ι] [DecidableEq ι] [Lean.Grind.CommRing R] {G : List ι} (hG : G.Nodup) {k : Nat} (hk : k < G.length) (g : ι → R) :
    lprod (G.filter (· ≠ G[k]!)) g = lprod (G.take k) g * lprod (G.drop (k + 1)) g := by
  have e : G = G.take k ++ G[k] :: G.drop (k + 1) := by rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have n := hG; rw [e] at n
  have n1 := List.nodup_append.1 n
  rw [getElem!_pos G k hk, ← lprod_append]
  congr 1
  conv => lhs; arg 2; rw [e]
  rw [List.filter_append, List.filter_cons_of_neg (by simp), List.filter_eq_self.2 fun a ha => by simpa using n1.2.2 a ha _ List.mem_cons_self,
    List.filter_eq_self.2 fun a ha => by
      have := (List.nodup_cons.1 n1.2.1).1
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      exact fun c => this (c ▸ ha)]
theorem le_x_shifted {y : Vec} {z : EP} {r : Nat} {c : FP} (hy : IsE XP y z) (h : r < 16291530649 ∧ (nat r : FP) = nat (rd y 0) - c) :
    IsE XP (wr y 0 r) (z - XP.emb c) := by
  have sy := hy.size; have d := le_x_dimP
  refine ⟨by rw [size_wr, sy], fun k hk => ?_⟩
  beta_goal
  rw [XP.coord_sub _ _ k hk, le_x_coord_emb extOk_P c hk, rd_wr]
  by_cases e : k = 0
  · subst e
    rw [if_pos (by omega), if_pos rfl]
    exact eq_val h.1 (by rw [h.2, IsV.nat_rd hy hk])
  · rw [if_neg fun c => e c.1, if_neg e, IsV.get hy hk]; congr 1; grind
theorem numse_spec {ι : Type} [Inhabited ι] [DecidableEq ι] {pt : ι → FP} {G : List ι} {w d x y : Vec} {z : EP}
    (hx : IsPts x pt G)
    (hG : Distinct pt G) (hw : w.size = 12 * G.length) (hd : IsV d G.length fun k => sc _ * den pt G G[k]!) (hy : IsE XP y z) (hn : G.length < 2 ^ 30) :
    j_numse.Does O [] [w, d, x, y] fun _ out => IsEs (out 0) G.length fun k => XP.emb (sc _) * lag (fun j => XP.emb (pt j)) G G[k]! z := by
  have hp : Md 16291530649 := Md.P
  have ip : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  have D := le_x_dimP
  have sx := hx.size; have sd := hd.size; have sy : y.size = 12 := hy.size.trans D
  have bx : Bnd x 16291530649 := hx.bnd
  have b0 : rd y 0 < 16291530649 := hy.bnd 0
  have one : ∀ r, r < 16291530649 ∧ (nat r : FP) = sc Fields.P * nat 1 → IsE XP (wr (Lang.zeros 12) 0 r) (XP.emb (sc Fields.P) * 1) := fun r h => by
    have := IsE.const extOk_P (eq_val h.1 h.2)
    rw [D] at this
    exact this.cast (by rw [nat_one, zmul_one]; grind)
  let A : Nat → EP := fun k => lprod (G.take k) fun j => z - XP.emb (pt j)
  let B : Nat → EP := fun k => lprod (G.drop k) fun j => z - XP.emb (pt j)
  have As : ∀ k, k < G.length → A (k + 1) = A k * (z - XP.emb (pt G[k]!)) := fun k hk => by
    simp only [A]; rw [List.take_succ_eq_append_getElem hk, lprod_append, getElem!_pos G k hk, lprod_cons, lprod_nil]; grind
  have Bs : ∀ k, k < G.length → B k = B (k + 1) * (z - XP.emb (pt G[k]!)) := fun k hk => by
    simp only [B]; rw [List.drop_eq_getElem_cons hk, getElem!_pos G k hk, lprod_cons]; grind
  have A0 : A 0 = 1 := rfl
  have B0 : B G.length = 1 := by simp only [B, List.drop_length]; rfl
  have fin : ∀ k, k < G.length → XP.emb (den pt G G[k]!) * (XP.emb (sc Fields.P) * A k) * B (k + 1) =
      XP.emb (sc Fields.P) * lag (fun j => XP.emb (pt j)) G G[k]! z := fun k hk => by
    rw [lag, lprod_mul, le_x_lprod_others hG.nodup hk fun j => z - XP.emb (pt j), den, XP.hom.lprod]
    simp only [XP.hom.inv, XP.hom.sub, A, B]; grind
  clear_value A B
  vc_start; vc
  vc_for IsE XP r (XP.emb (sc Fields.P) * A k) ∧ ∀ j, j < k →
    IsE XP (Lang.slice w (12 * j) 12) (XP.emb (den pt G G[j]!) * (XP.emb (sc Fields.P) * A j))
  · exact ⟨by rw [A0]; exact one _ h_j_up, fun _ h => by omega⟩
  · obtain ⟨I, J⟩ := inv
    have := bx k
    vc
    vc_call vscale_spec O Md.P I (hd.get hi_k)
    have S := IsE.smul Md.P extOk_P h_j_vscale
    vc
    have U := le_x_shifted hy (c := pt G[k]!) ⟨h_j_sub.1, by rw [← hx.nat_rd hi_k]; exact h_j_sub.2⟩
    vc_call vup_spec O Md.P U
    vc_call eby_spec O Md.P extOk_P I (IsE.smul Md.P extOk_P h_j_vup)
    vc
    refine ⟨h_j_eby.cast (by rw [As k hi_k]; grind), fun j hj => ?_⟩
    have := S.size
    by_cases c : j = k
    · subst c; rw [slice_splice_same (by omega) (by simp; omega)]; exact S
    · rw [slice_splice_out (by omega), slice_splice_out (by omega)]; exact J j (by omega)
  · have J := inv.2
    have sr := inv.1.size.trans D
    vc
    vc_for IsE XP r (XP.emb (sc Fields.P) * B (G.length - j)) ∧ ∀ i, i < G.length → IsE XP (Lang.slice w (12 * i) 12)
      (XP.emb (den pt G G[i]!) * (XP.emb (sc Fields.P) * A i) * if G.length - j ≤ i then B (i + 1) else 1)
    · exact ⟨by rw [Nat.sub_zero, B0, sr]; exact one _ h_j_up, fun i hi => (J i hi).cast (by rw [if_neg (by omega)]; grind)⟩
    · obtain ⟨I, J⟩ := inv
      obtain ⟨c, hc⟩ : ∃ c, c = G.length - 1 - j := ⟨_, rfl⟩
      have cl : c < G.length := by omega
      rw [show G.length - j = c + 1 by omega] at I J
      rw [show G.length - (j + 1) = c by omega]
      have := bx c
      vc!
      rw [← hc]
      vc_call eby_spec O Md.P extOk_P (J c cl) I
      have S := h_j_eby
      vc!
      have U := le_x_shifted hy (c := pt G[c]!) ⟨h_j_sub.1, by rw [← hx.nat_rd cl]; exact h_j_sub.2⟩
      vc_call vup_spec O Md.P U
      vc_call eby_spec O Md.P extOk_P I (IsE.smul Md.P extOk_P h_j_vup)
      vc
      refine ⟨h_j_eby.cast (by rw [Bs c cl]; grind), fun i hi => ?_⟩
      have := S.size
      by_cases e : i = c
      · subst e; rw [slice_splice_same (by omega) (by omega)]
        exact S.cast (by rw [if_neg (by omega), if_pos (by omega)]; grind)
      · rw [slice_splice_out (by omega)]
        exact (J i hi).cast (by congr 2; apply propext; omega)
    · vc
      refine ⟨by omega, fun u hu => ?_⟩
      have := IsV.get ((inv.2 (u / 12) (by omega)).cast (by rw [if_pos (by omega), fin _ (by omega)])) (i := u % 12) (by omega)
      rwa [rd_slice, if_pos (by omega), show 12 * (u / 12) + u % 12 = u by omega] at this
end Threshold.JPf
