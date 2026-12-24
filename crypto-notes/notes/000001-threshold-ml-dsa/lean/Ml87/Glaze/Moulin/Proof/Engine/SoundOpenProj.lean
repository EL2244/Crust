import Ml87.Glaze.Moulin.Proof.Engine.FactsMapsQuad
import Ml87.Glaze.Moulin.Proof.Engine.SoundRing
-- A copy of `Moulin.Proof.Engine.SoundOpenProj`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
variable {G : Setup} {D : Scene G}
attribute [local irreducible] strand low fold lift Z onCo uncell invQ

theorem natAbs_valMinAbs_le_natAbs (n : ℕ) [NeZero n] (x : ℤ) : ((x : ZMod n).valMinAbs).natAbs ≤ x.natAbs := by
  have h1 := (x : ZMod n).natAbs_valMinAbs_le
  by_cases h : x * 2 ∈ Set.Ioc (-(n : ℤ)) n
  · rw [(ZMod.valMinAbs_spec _ x).2 ⟨rfl, h⟩]
  · simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at h; omega
theorem sum_range_mul128 (F : ℕ → ℤ) (k : ℕ) :
    ∑ n ∈ range (128 * k), F n = ∑ e ∈ range k, ∑ j ∈ range 128, F (128 * e + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 128 * (k + 1) = 128 * k + 128 by ring, sum_range_add, ih]
    exact (sum_range_succ (fun e => ∑ j ∈ range 128, F (128 * e + j)) k).symm
theorem sum_range_16384 (F : ℕ → ℤ) :
    ∑ n ∈ range 16384, F n = ∑ e ∈ range 128, ∑ j ∈ range 128, F (128 * e + j) := by
  have := sum_range_mul128 F 128; norm_num at this; exact this
theorem sum_fin256 (f : ℕ → ℤ) : ∑ r : Fin 256, f r = ∑ e ∈ range 128, f e + ∑ e ∈ range 128, f (128 + e) := by
  have := sum_range_add f 128 128; norm_num at this; rw [Fin.sum_univ_eq_sum_range f 256]; exact this
theorem nth_castAdd (f : Fin 42 → O) {k : ℕ} (hk : k < 6) : nth (fun g : Fin 6 => f (g.castAdd 36)) k = nth f k := by
  unfold nth; rw [dif_pos hk, dif_pos (by omega)]; rfl
theorem co_lift_ym (c : Fin 36) (i : Fin 3) (hi : c.val / 4 = i.val) (ym : Fin 6 → O) :
    ∑ g : Fin 6 with g.val / 2 = c.val / 4, ∑ n ∈ range 16384, D.η c (128 * (g % 2) + n / 128) * co (ym g) n =
      ∑ r : Fin 256, D.η c r * ∑ j ∈ range 128, co (nth ym (2 * i + r / 128)) (128 * (r % 128) + j) := by
  have hF : (univ.filter fun g : Fin 6 => g.val / 2 = c.val / 4) = {⟨2 * i, by omega⟩, ⟨2 * i + 1, by omega⟩} := by
    ext g; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]; omega
  rw [hF, sum_pair (by simp [Fin.ext_iff])]
  rw [sum_fin256 (fun r => D.η c r * ∑ j ∈ range 128, co (nth ym (2 * i + r / 128)) (128 * (r % 128) + j)),
    sum_range_16384, sum_range_16384]
  congr 1
  · refine sum_congr rfl fun e he => ?_
    rw [mul_sum]; refine sum_congr rfl fun k hk => ?_
    have he' := mem_range.1 he; have hk' := mem_range.1 hk
    have h1 : 128 * ((⟨2 * i, by omega⟩ : Fin 6).val % 2) + (128 * e + k) / 128 = e := by simp; omega
    have h2 : nth ym (2 * i + e / 128) = ym ⟨2 * i, by omega⟩ := by
      unfold nth; rw [dif_pos (by omega)]; congr 1; ext; simp; omega
    rw [h1, h2, Nat.mod_eq_of_lt he']
  · refine sum_congr rfl fun e he => ?_
    rw [mul_sum]; refine sum_congr rfl fun k hk => ?_
    have he' := mem_range.1 he; have hk' := mem_range.1 hk
    have h1 : 128 * ((⟨2 * i + 1, by omega⟩ : Fin 6).val % 2) + (128 * e + k) / 128 = 128 + e := by simp; omega
    have h2 : nth ym (2 * i + (128 + e) / 128) = ym ⟨2 * i + 1, by omega⟩ := by
      unfold nth; rw [dif_pos (by omega)]; congr 1; ext; simp; omega
    rw [h1, h2, show (128 + e) % 128 = e by omega]
theorem co_Ξ_bridge (c : Fin 36) (hc : c.val < 12) (i : Fin 3) (hi : c.val / 4 = i.val) (ym : Fin 6 → O)
    (v : Slot G → O) (sk : O) (lk : Fin 1 → O) :
    co (D.Ξ c ym v sk lk) 0 = ∑ r : Fin 256, D.η c r *
      ((∑ j ∈ range 128, co (nth ym (2 * i + r / 128)) (128 * (r % 128) + j)) + D.proj v i r) := by
  unfold Scene.Ξ; rw [if_pos hc, co_add, co_sum, co_sum]
  simp only [co_lift_zero, mul_add, sum_add_distrib]
  congr 1
  · exact co_lift_ym c i hi ym
  · rw [hi]
    unfold Scene.proj
    symm
    calc ∑ r : Fin 256, D.η c r * ∑ s with D.Has i s, ∑ n ∈ range 16384, D.entry r s n * co (v s) n
        = ∑ r : Fin 256, ∑ s with D.Has i s, ∑ n ∈ range 16384, D.η c r * (D.entry r s n * co (v s) n) := by
          simp only [mul_sum]
      _ = ∑ s with D.Has i s, ∑ n ∈ range 16384, ∑ r : Fin 256, D.η c r * (D.entry r s n * co (v s) n) := by
          rw [sum_comm]; exact sum_congr rfl fun s _ => sum_comm
      _ = _ := by simp only [sum_mul, mul_assoc]
theorem modOf_val : modOf 0 = Q ∧ modOf 1 = QK ∧ modOf 2 = Q0 :=
  (show ∀ a b c : ℕ, ![a, b, c] 0 = a ∧ ![a, b, c] 1 = b ∧ ![a, b, c] 2 = c from fun _ _ _ => ⟨rfl, rfl, rfl⟩) Q QK Q0
theorem mod_cl (c : Fin 36) (i : Fin 3) (hi : c.val / 4 = i.val) : (Relation.cl (G := G) c).mod = modOf i := by
  show (if c.val < 4 then Q else if c.val < 8 then QK else if c.val < 12 then Q0 else Q) = modOf i
  have hi3 := i.isLt
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h0 | h0 | h0
  · rw [h0] at hi; obtain rfl : i = 0 := Fin.ext h0
    rw [if_pos (by omega), modOf_val.1]
  · rw [h0] at hi; obtain rfl : i = 1 := Fin.ext h0
    rw [if_neg (by omega), if_pos (by omega), modOf_val.2.1]
  · rw [h0] at hi; obtain rfl : i = 2 := Fin.ext h0
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), modOf_val.2.2]

theorem projects : Projects := by
  intro G D j V w γ z lk pr hD hc h16 h19 h1 h2
  have hT := hD.card
  have hbr : ∀ i : Fin 3, ∀ r, image D V w i r ≡ pr i r [ZMOD modOf i] := by
    intro i r
    by_contra hr
    refine h2 ⟨i, ⟨r, hr⟩, fun c hci => ?_⟩
    have hc15 : c.val < 12 := by have := i.isLt; omega
    have hm := mod_cl (G := G) c i hci
    have e1 := (cong_iff _ _ _).1 (hc.bridge c hc15) 0
    rw [co_add, co_Ξ_bridge c hc15 i hci, hm] at e1
    have e2 := h19 c hc15
    rw [hm] at e2
    have hpr : nth pr (c.val / 4) = pr i := by unfold nth; rw [dif_pos (by omega)]; congr 1; ext; simp [hci]
    simp only [hpr] at e2
    have him (r : Fin 256) : ∑ j ∈ range 128, co (nth (fun g : Fin 6 => mask D V w (g.castAdd 36)) (2 * i + r / 128))
        (128 * (r % 128) + j) + D.proj (full D V w) i r = image D V w i r := by
      unfold image; rw [nth_castAdd _ (by omega)]
    simp only [him] at e1
    rw [Int.modEq_iff_dvd] at e1 e2 ⊢
    have h3 : (0 : ℤ) - (∑ r : Fin 256, D.η c r * (image D V w i r - pr i r) + co (mask D V w (c.natAdd 6)) 0) =
        (∑ r : Fin 256, D.η c r * pr i r - co (D.V (.line (.cl c))) 0) -
        (∑ r : Fin 256, D.η c r * image D V w i r + co (mask D V w (c.natAdd 6)) 0 - co (D.V (.line (.cl c))) 0) := by
      simp only [mul_sub, sum_sub_distrib]; ring
    rw [h3]; exact dvd_sub e2 e1
  intro i
  have : NeZero (modOf i) := ⟨(Fin.forall_fin_succ.2 ⟨modOf_val.1.trans_ne (by norm_num), Fin.forall_fin_two.2
    ⟨modOf_val.2.1.trans_ne (by norm_num), modOf_val.2.2.trans_ne (by norm_num)⟩⟩ : ∀ i, modOf i ≠ 0) i⟩
  have hsum : ∑ r, (image D V w i r : ZMod (modOf i)).valMinAbs ^ 2 ≤ 128 ^ 2 * theta i := by
    calc ∑ r, (image D V w i r : ZMod (modOf i)).valMinAbs ^ 2 ≤ ∑ r, pr i r ^ 2 := by
          refine sum_le_sum fun r _ => ?_
          rw [(ZMod.intCast_eq_intCast_iff _ _ _).2 (hbr i r)]
          exact Int.natAbs_le_iff_sq_le.1 (natAbs_valMinAbs_le_natAbs _ _)
      _ ≤ (D.T : ℤ) ^ 2 * theta i := h16 i
      _ ≤ 128 ^ 2 * theta i := by
          have : (D.T : ℤ) ≤ 128 := by exact_mod_cast hT
          have ht : 0 ≤ theta i := by fin_cases i <;> simp [theta]
          gcongr
  have := fun h => h1 ⟨i, h, hsum⟩
  exact (not_le.1 this).le
end Moulin.Engine.Sound
