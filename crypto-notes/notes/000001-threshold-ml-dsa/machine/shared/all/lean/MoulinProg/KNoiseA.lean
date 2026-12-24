import MoulinProg.KLAux
import MoulinProg.KNoiseCode
/-! Contracts: numbers and comparisons. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem _root_.Threshold.JCode.j_pow2T.size : j_pow2T.data.size = 34 := by decide +kernel
theorem _root_.Threshold.JCode.j_pow2T.bnd : Bnd j_pow2T.data 16291530649 := Bnd.of_all (by decide) (by decide +kernel)
theorem pow2_val : ∀ k, k < 34 → rd j_pow2T.data k = ((sc Fields.P : FP) * 2 ^ k).val := by decide +kernel
variable {b g lt eq x y w t : Vec} {β π f h u μ : Nat → FP} {n : Nat}
theorem num_spec (hb : IsP b n β) (hn : n ≤ 34) : j_num.Does O [] [b] fun r _ => r = (numV β n).val := by
  obtain rfl := hb.1
  vc_start
  vc_for ∀ j, j < k → rd w j = rd j_pow2T.data j
  · intro j hj; omega
  · vc
    intro j hj; rw [rd_wr]; split
    · simp [*]
    · apply inv; omega
  · have W : IsV (slice w 0 b.size) b.size fun k => sc Fields.P * (2 : FP) ^ k := ⟨size_slice (by omega), fun j hj => by
      rw [rd_slice_lt hj, Nat.zero_add, inv j (by omega), pow2_val j (by omega)]⟩
    vc_call dot1_spec O (o := 0) (s := 1) Md.P W hb (by omega) (by omega) (by omega)
    vc
    rw [h_j_dot1, numV]
    simp only [Nat.zero_add, Nat.one_mul]
theorem dig_lt (β π : Nat → FP) (i : Nat) : digV (fun x => ind (x < 0)) β π i = 0 ∧ digV (fun x => ind (x < 1)) β π i = 1 - β (2 * i + 1) - (β (2 * i) - π i) ∧
    digV (fun x => ind (x < 2)) β π i = 1 - β (2 * i + 1) - (β (2 * i) - π i) + (β (2 * i) - π i) ∧ digV (fun x => ind (x < 3)) β π i = 1 - π i := by
  simp only [digV, ind]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> grind
theorem dig_eq (β π : Nat → FP) (i : Nat) : digV (fun x => ind (x = 0)) β π i = 1 - β (2 * i + 1) - (β (2 * i) - π i) ∧
    digV (fun x => ind (x = 1)) β π i = β (2 * i) - π i ∧ digV (fun x => ind (x = 2)) β π i = β (2 * i + 1) - π i ∧
    digV (fun x => ind (x = 3)) β π i = π i := by
  simp only [digV, ind]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> grind
theorem isSeg_of {lt eq : Vec} {c m : Nat} {n : Nat → Nat} {S : Nat → SV} (h1 : lt.size = c) (h2 : eq.size = c) (b1 : Bnd lt 16291530649)
    (b2 : Bnd eq 16291530649) (h : ∀ i, i < m → ∀ k, k < n i → rd lt (24 * i + k) = ((S i).1 k).val ∧ rd eq (24 * i + k) = ((S i).2 k).val) :
    IsSeg lt eq c m n S :=
  ⟨_, _, IsV.of_bnd h1 b1, IsV.of_bnd h2 b2, fun i hi k hk => by simp only [(h i hi k hk).1, (h i hi k hk).2, nat_val, and_self]⟩
theorem seginit_spec {bd : Nat} (h1 : IsP lt 24 f) (h2 : IsP eq 24 h) (hb : IsP b (2 * n) β) (hg : IsP g n π) (hn : n ≤ 23) (hd : bd < 2 ^ 64) :
    j_seginit.Does O [bd] [lt, eq, b, g] fun _ out => IsSeg (out 0) (out 1) 24 1 (fun _ => n) fun _ => segV β π bd n := by
  obtain rfl := hg.1
  have s1 := h1.1
  have s2 := h2.1
  have sb := hb.1
  have bb := IsV.bnd hb
  have bg := IsV.bnd hg
  have hp := mdP
  have fp := fpP
  vc_start
  vc_step 1
  subst n
  vc_for Bnd lt 16291530649 ∧ Bnd eq 16291530649 ∧
    ∀ j, j < k → rd lt j = ((segV β π bd g.size).1 j).val ∧ rd eq j = ((segV β π bd g.size).2 j).val
  · exact ⟨IsV.bnd h1, IsV.bnd h2, fun j hj => by omega⟩
  · vc_step 2
    have c4 : c = bd / 4 ^ i % 4 := hc.trans (by rw [Nat.pow_mul] <;> rfl)
    have S1 : (segV β π bd g.size).1 k = digV (fun x => ind (x < c)) β π i := by rw [c4, hi] <;> rfl
    have S2 : (segV β π bd g.size).2 k = digV (fun x => ind (x = c)) β π i := by rw [c4, hi] <;> rfl
    have key : ∀ l e : Nat, l < 16291530649 → e < 16291530649 → (nat l : FP) = digV (fun x => ind (x < c)) β π i →
        (nat e : FP) = digV (fun x => ind (x = c)) β π i → Bnd (wr lt k l) 16291530649 ∧
        Bnd (wr eq k e) 16291530649 ∧ ∀ j, j < k + 1 → rd (wr lt k l) j = ((segV β π bd g.size).1 j).val ∧
          rd (wr eq k e) j = ((segV β π bd g.size).2 j).val := fun l e bl be hl he =>
      ⟨inv.1.wr bl, inv.2.1.wr be, fun j hj => by
        by_cases z : j = k
        · subst z; rw [rd_wr_same (by omega), rd_wr_same (by omega), S1, S2]; exact ⟨val_of bl hl, val_of be he⟩
        · rw [rd_wr_ne z, rd_wr_ne z]; exact inv.2.2 j (by omega)⟩
    have v0 := IsV.nat hb (i := 2 * i) (by omega)
    have v1 := IsV.nat hb (i := 2 * i + 1) (by omega)
    have v2 := IsV.nat hg (i := i) (by omega)
    have L := dig_lt β π i
    have E := dig_eq β π i
    have one : (nat 1 : FP) = 1 := rfl
    vc_step 1
    have b1 := h_j_sub.1
    have E1 : (nat e1 : FP) = β (2 * i) - π i := h_j_sub.2.trans (by rw [v0, v2])
    vc_step 1
    have E2 : (nat j_sub_r : FP) = 1 - β (2 * i + 1) := h_j_sub.2.trans (by rw [v1, one])
    vc_step 1
    have b0 := h_j_sub.1
    have E0 : (nat e0 : FP) = 1 - β (2 * i + 1) - (β (2 * i) - π i) := h_j_sub.2.trans (by rw [E1, E2])
    vc
    · exact key _ _ (by omega) b0 (by rw [hc, L.1] <;> rfl) (by rw [hc, E.1, E0])
    · exact key _ _ b0 b1 (by rw [hc, L.2.1, E0]) (by rw [hc, E.2.1, E1])
    · exact key _ _ h_j_add.1 h_j_sub.1 (h_j_add.2.trans (by rw [hc, L.2.2.1, E0, E1])) (h_j_sub.2.trans (by rw [hc, E.2.2.1, v1, v2]))
    · have c3 : c = 3 := by omega
      exact key _ _ h_j_sub.1 (bg _) (h_j_sub.2.trans (by rw [c3, L.2.2.2, v2, one])) (by rw [c3, E.2.2.2, v2])
  · vc
    exact isSeg_of sz_lt sz_eq inv.1 inv.2.1 fun i hi k hk => by
      rw [show 24 * i + k = k by omega]; exact inv.2.2 k hk
theorem stepP_spec {a : Nat} (h1 : IsP lt 24 f) (h2 : IsP eq 24 h) (hx : x.size = a) (hy : y.size = a) (ha : a ≤ 22) :
    j_stepP.Does O [] [x, y, lt, eq] fun _ out => ∀ u, u < a → rd (out 0) u = (stepP (f, h) u).1.val ∧ rd (out 1) u = (stepP (f, h) u).2.val := by
  have s1 := h1.1
  have s2 := h2.1
  have b1 := IsV.bnd h1
  have b2 := IsV.bnd h2
  vc_start
  vc_for ∀ j, j < u → rd x j = (stepP (f, h) j).1.val ∧ rd y j = (stepP (f, h) j).2.val
  · intro j hj; omega
  · vc_step 1
    vc_split <;> vc <;> intro j hj <;> by_cases c : j = u
    · subst c
      rw [rd_wr_same (by omega), rd_wr_same (by omega), IsV.get h2 (by omega), IsV.get h1 (by omega)]
      simp only [stepP, show j % 2 = 0 by omega, if_true, show 2 * (j / 2) + 1 = j + 1 by omega, and_self]
    · rw [rd_wr_ne c, rd_wr_ne c]; exact inv j (by omega)
    · subst c
      rw [rd_wr_same (by omega), rd_wr_same (by omega), IsV.get h2 (by omega), IsV.get h2 (by omega)]
      simp only [stepP, show ¬ j % 2 = 0 by omega, if_false, show 2 * (j / 2) + 1 = j by omega, and_self]
    · rw [rd_wr_ne c, rd_wr_ne c]; exact inv j (by omega)
  · vc; intro j hj; exact inv j (by omega)
theorem stepV_spec {a : Nat} (h1 : IsP lt 24 f) (h2 : IsP eq 24 h) (hw : IsP w a u) (ha : a ≤ 22) :
    j_stepV.Does O [] [lt, eq, w] fun _ out => Bnd (out 0) 16291530649 ∧ Bnd (out 1) 16291530649 ∧
      ∀ k, k < (a + 2) / 2 → rd (out 0) k = ((stepV (a + 1) (f, h) u).1 k).val ∧ rd (out 1) k = ((stepV (a + 1) (f, h) u).2 k).val := by
  obtain rfl := hw.1
  have s1 := h1.1
  have s2 := h2.1
  have bw := IsV.bnd hw
  have hp := mdP
  have fp := fpP
  vc_start
  vc_step 1
  subst n
  vc_for Bnd lt 16291530649 ∧ Bnd eq 16291530649 ∧ (∀ k, j ≤ k → k < 24 → rd lt k = (f k).val ∧ rd eq k = (h k).val) ∧
    ∀ k, k < j → rd lt k = ((stepV (w.size + 1) (f, h) u).1 k).val ∧ rd eq k = ((stepV (w.size + 1) (f, h) u).2 k).val
  · exact ⟨IsV.bnd h1, IsV.bnd h2, fun k _ hk => ⟨IsV.get h1 hk, IsV.get h2 hk⟩, fun k hk => by omega⟩
  · obtain ⟨b1, b2, i1, i2⟩ := inv
    have key : ∀ l e : FP, l = f (2 * j) + u (2 * j) → e = (if 2 * j + 2 = w.size + 1 then 0 else u (2 * j + 1)) →
        Bnd (wr lt j l.val) 16291530649 ∧ Bnd (wr eq j e.val) 16291530649 ∧
        (∀ k, j + 1 ≤ k → k < 24 → rd (wr lt j l.val) k = (f k).val ∧ rd (wr eq j e.val) k = (h k).val) ∧ ∀ k, k < j + 1 →
        rd (wr lt j l.val) k = ((stepV (w.size + 1) (f, h) u).1 k).val ∧ rd (wr eq j e.val) k = ((stepV (w.size + 1) (f, h) u).2 k).val :=
      fun l e hl he => ⟨b1.wr (val_lt _), b2.wr (val_lt _), fun k a c => by
        rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact i1 k (by omega) c, fun k hk => by
        by_cases c : k = j
        · subst c; rw [rd_wr_same (by omega), rd_wr_same (by omega), hl, he]
          simp only [stepV, if_pos hi_j, and_self]
        · rw [rd_wr_ne c, rd_wr_ne c]; exact i2 k (by omega)⟩
    vc_step 2
    have e := val_of h_j_add.1 (h_j_add.2.trans (by rw [(i1 _ (by omega) (by omega)).1, nat_val, IsV.nat hw (by omega)]))
    vc_split <;> vc
    · rw [e]; exact key _ 0 rfl (by rw [if_pos hc])
    · rw [e, IsV.get hw (by omega)]; exact key _ _ rfl (by rw [if_neg hc])
  · obtain ⟨b1, b2, i1, i2⟩ := inv
    vc_split <;> vc
    · refine ⟨b1.wr (b1 _), b2.wr (b2 _), fun k hk => ?_⟩
      by_cases c : k = (w.size + 1) / 2
      · rw [c, rd_wr_same (by omega), rd_wr_same (by omega), (i1 _ (by omega) (by omega)).1, (i1 _ (by omega) (by omega)).2]
        simp only [stepV, Nat.lt_irrefl, if_false, and_self]
      · rw [rd_wr_ne c, rd_wr_ne c]; exact i2 k (by omega)
    · exact ⟨b1, b2, fun k hk => i2 k (by omega)⟩
end Threshold.JPf
