import MoulinProg.KKeyAux
/-! Contracts: comparisons and picks of a key generation. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {R : Par} {i : Place} {hd px A d : Vec} {sh : Val → FP} {zz : Nat → FP} (hg : R.kind = .keygen) (hh : HdrK R i hd px A) (hd' : IsD R d)
/-- Row n of the table: products of one comparison, first relation, first product. -/
def keyRow (n : Nat) : Nat × Nat × Nat := if n < 5 then (segs 17 n - 1, rl1 n, pr1 n) else (segs 17 (n - 5) - 1, rl2 (n - 5), pr2 (n - 5))
theorem kkRow : ∀ n, n < 9 → rd j_keyT.data (3 * n) = (keyRow n).1 ∧ rd j_keyT.data (3 * n + 1) = (keyRow n).2.1 ∧
    rd j_keyT.data (3 * n + 2) = (keyRow n).2.2 ∧ (keyRow n).1 ≤ 16 ∧ (keyRow n).2.2 + (if n < 5 then 92 else 146) * (keyRow n).1 ≤ 22197 := by decide +kernel
theorem keyPick_aux {G Y : Vec} {V : Nat} {f : Nat → FP} {w : FP} (hy : IsP Y Y.size f) (bg : Bnd G Y.size) (hv : V = w.val)
    (hn : Y.size < 2 ^ 20) : j_keyPick.Does O [V] [G, Y] fun r out =>
      r = bit ((∀ e, e < Y.size → f e = 0 ∨ f e = 1) ∧ G.size ≤ ((List.range Y.size).filter fun e => f e = w).length) ∧ (out 0).size = G.size ∧
      Bnd (out 0) Y.size ∧ (r = 1 → ∀ t, t < G.size → rd (out 0) t = ((List.range Y.size).filter fun e => f e = w).getD t 0) := by
  have bY : Bnd Y 16291530649 := IsV.bnd hy
  vc_start
  vc
  vc_for ok = bit (∀ e, e < c → f e = 0 ∨ f e = 1) ∧ n = ((List.range c).filter fun e => f e = w).length ∧ n ≤ c ∧
    Bnd g Y.size ∧ ∀ t, t < G.size → t < n → rd g t = ((List.range c).filter fun e => f e = w).getD t 0
  · exact ⟨kkPos nofun, rfl, Nat.le_refl _, bg, nofun⟩
  · obtain ⟨i1, i2, i3, i4, i5⟩ := inv
    have ec : rd Y c = (f c).val := hy.2 c hi_c
    have v := (kkVal (f c)).2
    have v' : rd Y c = V ↔ f c = w := by rw [ec, hv]; exact ⟨val_inj, congrArg _⟩
    rw [← ec] at v
    vc_cut ok = bit (∀ e, e < c + 1 → f e = 0 ∨ f e = 1)
    · vc
      · exact kkNeg fun h => by have := v.2 (h c (by omega)); omega
      · exact i1.trans (kkSame ⟨fun h => forall_lt_succ'.2 ⟨h, v.1 (by omega)⟩, fun h e he => h e (by omega)⟩)
    have fp : f c = w → (List.range (c + 1)).filter (fun e => f e = w) = (List.range c).filter (fun e => f e = w) ++ [c] :=
      fun h => by rw [List.range_succ, List.filter_append]; simp [h]
    have fn : ¬ f c = w → (List.range (c + 1)).filter (fun e => f e = w) = (List.range c).filter (fun e => f e = w) :=
      fun h => by rw [List.range_succ, List.filter_append]; simp [h]
    vc_split
    · have e := fp (v'.1 hc)
      vc_cut Bnd g Y.size ∧ ∀ t, t < G.size → t < n + 1 → rd g t = ((List.range c).filter (fun e => f e = w) ++ [c]).getD t 0
      · vc
        · refine ⟨i4.wr (by omega), fun t h1 h2 => ?_⟩
          by_cases q : t = n
          · subst q; rw [rd_wr_same (by omega), i2]; simp
          · rw [rd_wr_ne (by omega), i5 t h1 (by omega), Basics.getD_append _ _ _ _ (by omega)]
        · exact ⟨i4, fun t h1 h2 => by rw [i5 t h1 (by omega), Basics.getD_append _ _ _ _ (by omega)]⟩
      vc!
      rw [e]
      exact ⟨by assumption, by rw [List.length_append, ← i2]; rfl, by omega, hcut.1, hcut.2⟩
    · vc
      rw [fn fun h => hc (v'.2 h)]
      exact ⟨hcut, i2, by omega, i4, i5⟩
  · obtain ⟨i1, i2, i3, i4, i5⟩ := inv
    vc
    subst i1
    refine ⟨kkAnd (by rw [← i2]), sz_g, i4, fun h t ht => i5 t ht ?_⟩
    have := kkAndR h
    omega
section
variable {A d : Vec} (N : KN A d)
include N
theorem keySeg_aux {lt eq : Vec} {k c bd : Nat} {S : Nat → SV} {β π : Nat → FP} (h : IsSeg lt eq 3504 k (fun _ => 17) S) (hk : k < 146) (hc : c < 92)
    (hb : bd < 2 ^ 64) (h1 : W8 A 1114096 3128 β) (h2 : W8 A 1014144 1564 π) :
    j_keySeg.Does O [k, c, bd] [lt, eq, A, d] fun _ out => IsSeg (out 0) (out 1) 3504 (k + 1) (fun _ => 17)
      fun j => if j = k then segV (fun t => β (34 * c + t)) (fun t => π (17 * c + t)) bd 17 else S j := by
  obtain ⟨sd, ⟨d0, d1, d4, d5, d6, d11⟩, ⟨sa, sa'⟩, ba⟩ := N
  obtain ⟨f1, f2, hf1, hf2, hs⟩ := h
  have sl : lt.size = 3504 := hf1.1
  have se : eq.size = 3504 := hf2.1
  vc_start
  vc_call ld8 O (h1.at (k := 34 * c) (l := 34) (g := fun t => β (34 * c + t)) rfl (by omega) fun j _ => rfl) ba (by omega) rfl size_zeros (by decide)
  have L1 := h_j_ld
  vc_call ld8 O (h2.at (k := 17 * c) (l := 17) (g := fun t => π (17 * c + t)) rfl (by omega) fun j _ => rfl) ba (by omega) rfl size_zeros (by decide)
  have L2 := h_j_ld
  vc_call seginit_spec O (n := 17) (IsV.slice hf1 (o := 24 * k) (m := 24) (by omega)) (IsV.slice hf2 (o := 24 * k) (m := 24) (by omega)) L1 L2 (by omega) hb
  vc
  obtain ⟨g1, g2, a1, a2, a3⟩ := h_j_seginit
  refine ⟨_, _, kpSplice hf1 a1 (by omega), kpSplice hf2 a2 (by omega), fun j hj u hu => ?_⟩
  have hu' : u < 17 := hu
  by_cases e : j = k
  · subst e
    have := a3 0 (by omega) u hu'
    simp only [if_pos (show 24 * j ≤ 24 * j + u ∧ 24 * j + u < 24 * j + 24 by omega), Nat.add_sub_cancel_left, if_true]
    simpa using this
  · simp only [if_neg (show ¬ (24 * k ≤ 24 * j + u ∧ 24 * j + u < 24 * k + 24) by omega), if_neg e]
    exact hs j (by omega) u hu'
theorem keyLess_aux {lt eq : Vec} {m n fresh more cc c' X L : Nat} {S S' : Nat → SV} {w : Nat → FP} (hm : m = 92 ∧ n ≤ 5 ∨ m = 146 ∧ 5 ≤ n) (hn : n ≤ 9)
    (h1 : fresh = 1 → IsSeg lt eq 3504 m (fun _ => cc) S) (h1' : lt.size = 3504 ∧ eq.size = 3504)
    (h0 : fresh = 0 → 1 ≤ n ∧ cc = (keyRow (n - 1)).1 + 1 ∧ SegMem A 1139120 3504 m (fun _ => cc) S ∧
      W8 A (801920 + 8 * (keyRow (n - 1)).2.1) (m * (cc - 1)) w) (hf : fresh ≤ 1)
    (eS : ∀ k, S' k = if fresh = 1 then S k else stepV cc (S k) fun j => w ((cc - 1) * k + j)) (ec : c' = if fresh = 1 then cc else (cc + 1) / 2)
    (eX : X = 8 * (keyRow n).2.2) (eL : L = 8 * (m * (keyRow n).1))
    (h2 : more = 1 → n ≤ 8 ∧ (m = 92 → n ≤ 4) ∧ (keyRow n).1 + 1 = c') :
    j_keyLess.Does O [m, n, fresh, more] [A, lt, eq, d] fun _ out =>
      Only A (out 0) ((1139120, 1195184) :: if more = 1 then [(446768 + X, 446768 + X + L), (624344 + X, 624344 + X + L)] else []) ∧
      IsSeg (out 1) (out 2) 3504 m (fun _ => c') S' ∧ SegMem (out 0) 1139120 3504 m (fun _ => c') S' ∧
      (more = 1 → ∃ f g, W8 (out 0) (446768 + X) (m * (c' - 1)) f ∧ W8 (out 0) (624344 + X) (m * (c' - 1)) g ∧
        ∀ k j, k < m → j < c' - 1 → (f ((c' - 1) * k + j), g ((c' - 1) * k + j)) = stepP (S' k) j) := by
  obtain ⟨sd, ⟨d0, d1, d4, d5, d6, d11⟩, ⟨sa, sa'⟩, ba⟩ := N
  obtain ⟨sl, se⟩ := h1'
  have m6 : m ≤ 146 := by omega
  vc_start
  vc_cut IsSeg lt eq 3504 m (fun _ => c') S'
  · vc_split
    · obtain ⟨k1, k2, ⟨f1, f2, w1, w2, hs⟩, ww⟩ := h0 hc
      have fr : ¬ fresh = 1 := by omega
      obtain ⟨t0, t1, -, t3, -⟩ := kkRow (n - 1) (by omega)
      rw [show 3 * (n - 1) = 3 * n - 3 by omega] at t0; rw [show 3 * (n - 1) + 1 = 3 * n - 2 by omega] at t1
      have wl := ww.1
      vc_step 1
      have e1 : c = cc - 1 := by omega
      have e2 : m * c ≤ 2336 := Nat.le_trans (Nat.mul_le_mul m6 (show c ≤ 16 by omega)) (by decide)
      have e3 : 8 * m * c = 8 * (m * c) := Nat.mul_assoc ..
      rw [← e1] at ww wl
      vc_call ld8 O w1 ba (by omega) rfl sl (by decide)
      have L1 := h_j_ld
      vc_call ld8 O w2 ba (by omega) rfl se (by decide)
      have L2 := h_j_ld
      vc_call ld8 O ww ba (by omega) (by omega) (by first | omega | exact size_zeros | (simp only [size_zeros]; omega) | (rw [size_slice] <;> first | omega | (simp only [size_splice, size_zeros]; omega))) (by omega)
      have L3 : IsP x' (c * m) w := (show m * c = c * m from Nat.mul_comm ..) ▸ h_j_ld
      vc_call lessV_spec O (c := 3504) (S := S) (u := w) ⟨f1, f2, L1, L2, fun i hi k hk => hs i hi k (by show k < cc; have : k < c + 1 := hk; omega)⟩
        (by omega) (by decide) (by omega)
        (by first | exact L3 | (rw [slice_splice_same sz_x' (by simp only [size_zeros]; omega)]; exact L3))
      vc
      refine h_j_lessV.cast fun i hi => ⟨hi, by simp only [ec, if_neg fr]; omega, ?_⟩
      rw [eS, if_neg fr, ← e1, show c + 1 = cc by omega]
    · vc
      have fr : fresh = 1 := by omega
      exact (h1 fr).cast fun i hi => ⟨hi, by simp only [ec, if_pos fr]; omega, by rw [eS, if_pos fr]⟩
  have HS := hcut
  clear h0 h1 eS ec
  vc_cut KFr A a (fun u => (1139120 ≤ u ∧ u < 1195184) ∨ (more = 1 ∧ ((446768 + X ≤ u ∧ u < 446768 + X + L) ∨ (624344 + X ≤ u ∧ u < 624344 + X + L)))) ∧
    (more = 1 → X + L ≤ 177576 ∧ 8 * (m * (c' - 1)) = L ∧ ∃ f g, W8 a (446768 + X) (m * (c' - 1)) f ∧ W8 a (624344 + X) (m * (c' - 1)) g ∧
        ∀ k j, k < m → j < c' - 1 → (f ((c' - 1) * k + j), g ((c' - 1) * k + j)) = stepP (S' k) j)
  · vc_split
    · obtain ⟨k1, k2, k3⟩ := h2 hc
      have mo := hc
      obtain ⟨t0, -, t2, t3, t4⟩ := kkRow n (by omega)
      have e0 : (keyRow n).2.2 + m * (keyRow n).1 ≤ 22197 := by
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rwa [if_pos (by omega)] at t4
        · rwa [if_neg (by omega)] at t4
      vc_step 1
      have e1 : c_2 = (keyRow n).1 := by omega
      rw [← e1] at e0 eL k3
      have e2 : m * c_2 ≤ 2336 := Nat.le_trans (Nat.mul_le_mul m6 (show c_2 ≤ 16 by omega)) (by decide)
      have e3 : 8 * m * c_2 = 8 * (m * c_2) := Nat.mul_assoc ..
      have e4 : c_2 * m = m * c_2 := Nat.mul_comm ..
      vc_call lessP_spec O (c := 3504) (S := S') (HS.cast fun i hi => ⟨hi, by show c_2 + 1 ≤ c'; omega, rfl⟩)
        (by omega) (by decide) (by omega) (by first | omega | exact size_zeros | (simp only [size_zeros]; omega) | (rw [size_slice] <;> first | omega | (simp only [size_splice, size_zeros]; omega))) (by first | omega | exact size_zeros | (simp only [size_zeros]; omega) | (rw [size_slice] <;> first | omega | (simp only [size_splice, size_zeros]; omega)))
      obtain ⟨p, q, X1, Y1, hp⟩ := h_j_lessP
      have X2 : IsV x' (m * c_2) p := e4 ▸ X1
      have Y2 : IsV y' (m * c_2) q := e4 ▸ Y1
      vc_call kkSt O (f := p) (n := m * c_2) (by first | exact X2 | (rw [slice_splice_same sz_x' (by omega)]; exact X2)) ba (446768 + X) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨o1, w1⟩ := h_j_st
      have s1 := o1.1
      vc_call kkSt O (f := q) (n := m * c_2) (by first | exact Y2 | (rw [slice_splice_same sz_y' (by simp only [size_zeros]; omega)]; exact Y2)) o1.2.1 (624344 + X) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨o2, w2⟩ := h_j_st
      vc
      rw [show c' - 1 = c_2 by omega]
      exact ⟨((KFr.refl ba).step o1 fun _ _ _ => by omega).step o2 fun _ _ _ => by omega,
        fun _ => ⟨by omega, by omega, p, q, kpKeep o2 w1 (by omega), w2, fun k j a1 a2 => hp k j a1 a2⟩⟩
    · vc
      exact ⟨.refl ba, fun h => absurd h hc⟩
  obtain ⟨i0, i1⟩ := hcut
  obtain ⟨f1, f2, hf1, hf2, hs⟩ := HS
  have s0 := i0.1
  vc_call kkSt O hf1 i0.2.1 1139120 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o1, w1⟩ := h_j_st
  have s1 := o1.1
  vc_call kkSt O hf2 o1.2.1 (1139120 + 8 * 3504) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o2, w2⟩ := h_j_st
  vc
  refine ⟨((i0.step o1 fun _ _ _ => by omega).step o2 fun _ _ _ => by omega).only fun u hu => ?_, ⟨f1, f2, hf1, hf2, hs⟩,
    ⟨f1, f2, kpKeep o2 w1 (by omega), w2, hs⟩, fun h => ?_⟩
  · by_cases mo : more = 1
    · simp only [if_pos mo, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hu
      omega
    · have := hu _ (List.mem_cons_self ..)
      simp only at this
      omega
  · obtain ⟨a1, a2, p, q, u1, u2, u3⟩ := i1 h
    exact ⟨p, q, kpKeep o2 (kpKeep o1 u1 (by omega)) (by omega), kpKeep o2 (kpKeep o1 u2 (by omega)) (by omega), u3⟩
end
theorem keyPick_spec {g y : Vec} {m n v : Nat} {f : Nat → FP} {w : FP} (hy : IsP y n f) (sg : g.size = m) (bg : Bnd g n) (hv : v = w.val)
    (hn : n < 2 ^ 20) : j_keyPick.Does O [v] [g, y] fun r out =>
      r = bit ((∀ e, e < n → f e = 0 ∨ f e = 1) ∧ m ≤ ((List.range n).filter fun e => f e = w).length) ∧ (out 0).size = m ∧ Bnd (out 0) n ∧
      (r = 1 → ∀ t, t < m → rd (out 0) t = ((List.range n).filter fun e => f e = w).getD t 0) := by
  obtain rfl : n = y.size := hy.1.symm
  subst sg
  exact keyPick_aux O hy bg hv hn
include hg hh hd'
theorem keySeg_spec {lt eq : Vec} {k c bd : Nat} {S : Nat → SV} (h : IsSeg lt eq 3504 k (fun _ => 17) S) (hk : k < 146) (hc : c < 92) (hb : bd < 2 ^ 64)
    (h1 : W8 A (oN R) 3128 fun t => bitV sh zz (15600 + t)) (h2 : W8 A (oZ R + 212224) 1564 fun t => wireK sh zz t (26528 + t)) :
    j_keySeg.Does O [k, c, bd] [lt, eq, A, d] fun _ out => IsSeg (out 0) (out 1) 3504 (k + 1) (fun _ => 17)
      fun j => if j = k then segV (candK sh zz c) (piK sh zz c) bd 17 else S j := by
  obtain ⟨-, -, -, -, -, n6, n11, -⟩ := keyNums hg hh
  rw [n11] at h1; rw [n6] at h2
  have e1 : candK sh zz c = fun t => bitV sh zz (15600 + (34 * c + t)) := funext fun t => by rw [candK, Nat.add_assoc]
  have e2 : piK sh zz c = fun t => wireK sh zz (17 * c + t) (26528 + (17 * c + t)) := funext fun t => by rw [piK, Nat.add_assoc]
  rw [e1, e2]
  have k := keySeg_aux O (keyKN hg hh hd') h hk hc hb h1 h2
  exact k
theorem keyLess_spec {lt eq : Vec} {m n fresh more c : Nat} {S : Nat → SV} {w : Nat → FP} (hm : m = 92 ∧ n ≤ 5 ∨ m = 146 ∧ 5 ≤ n) (hn : n ≤ 9)
    (h1 : fresh = 1 → IsSeg lt eq 3504 m (fun _ => c) S) (h1' : lt.size = 3504 ∧ eq.size = 3504)
    (h0 : fresh = 0 → 1 ≤ n ∧ c = (keyRow (n - 1)).1 + 1 ∧ SegMem A (oN R + 25024) 3504 m (fun _ => c) S ∧
      W8 A (oZ R + 8 * (keyRow (n - 1)).2.1) (m * (c - 1)) w) (hf : fresh ≤ 1)
    (h2 : more = 1 → n ≤ 8 ∧ (m = 92 → n ≤ 4) ∧ (keyRow n).1 + 1 = if fresh = 1 then c else (c + 1) / 2) :
    let S' := fun k => if fresh = 1 then S k else stepV c (S k) fun j => w ((c - 1) * k + j); let c' := if fresh = 1 then c else (c + 1) / 2
    let x := 8 * (keyRow n).2.2; let l := 8 * (m * (keyRow n).1)
    j_keyLess.Does O [m, n, fresh, more] [A, lt, eq, d] fun _ out =>
      Only A (out 0) ((oN R + 25024, oN R + 81088) :: if more = 1 then [(oX R + x, oX R + x + l), (oY R + x, oY R + x + l)] else []) ∧
      IsSeg (out 1) (out 2) 3504 m (fun _ => c') S' ∧ SegMem (out 0) (oN R + 25024) 3504 m (fun _ => c') S' ∧
      (more = 1 → ∃ f g, W8 (out 0) (oX R + x) (m * (c' - 1)) f ∧ W8 (out 0) (oY R + x) (m * (c' - 1)) g ∧
        ∀ k j, k < m → j < c' - 1 → (f ((c' - 1) * k + j), g ((c' - 1) * k + j)) = stepP (S' k) j) := by
  intro S' c' X L
  obtain ⟨-, -, -, n4, n5, n6, n11, -⟩ := keyNums hg hh
  rw [n6, n11] at h0
  rw [n4, n5, n11]
  exact keyLess_aux O (keyKN hg hh hd') hm hn h1 h1' h0 hf (fun _ => rfl) rfl rfl rfl h2
end Threshold.JPf
