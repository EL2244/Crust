import Block.Engine.Proof.FormNorm
import Block.Engine.Proof.SoundDrawn
import Block.Engine.Proof.Witness.DeclBase
open _root_.Common Moulin.Base MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (co_sub natAbs_le_size)
export MoulinUnaided.Engine (Witness.Decl.count_le Witness.Decl.frac_eq Witness.Decl.ite_miss Witness.Decl.mean_union
  Witness.Decl.miss_le_one Witness.Decl.miss_mono Witness.Decl.miss_not Witness.Decl.miss_of Witness.Decl.nano)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Decl
open Classical Finset
open scoped ENNReal
open MoulinBlock.Engine.Sound (Narrow ownList)
variable {G : Setup}
attribute [local irreducible] co Moulin.Engine.fold lenSq len2 Moulin.Engine.size

theorem narrow_len {D : Scene G} {x : FirstDraws G} (h : Narrow D x) : len2 (D.phase x) ≤ 2 ^ 120 := by
  have h2 : (len2 (D.phase x) : ℝ) ≤ 2 ^ 120 := h.1.1.trans_eq (by norm_num)
  exact_mod_cast h2
theorem margin_le (b : Bool) : claimMargin b ≤ 9 * 2 ^ 136 := by cases b <;> norm_num [claimMargin]
theorem own_le {D : Scene G} {x : FirstDraws G} (hL : D.L.Fits D.t) (hn : Narrow D x) (l d : ℕ) :
    (co (D.weigh l d (fun p => D.dot p (D.phase x) (D.phase x)) 0) 0).natAbs ≤ claimMargin D.L.block :=
  Hiding.own_le D hL x hn.1 l d
def Scenes (s : Crs G) (t : Task G) (L : Layout G) (sc : Tape G → Coins G → Scene G) : Prop :=
  ∀ τ c, (sc τ c).s = s ∧ (sc τ c).t = t ∧ (sc τ c).L = L ∧ (sc τ c).c1 = c.1 ∧
    ∀ cu gm, (sc { τ with x.cu := cu, x.gm := gm } c).lane = (sc τ c).lane
def In15 (D : Scene G) (x : FirstDraws G) (y : Fin 3 → Fin 8 → ℤ) : Prop := Narrow D x → ∀ (l : Fin 3) (d : Fin 8),
  Moulin.Engine.Inner (9 * 2 ^ 152) (claimMargin D.L.block) (y l d + co (D.weigh l d (fun p => D.dot p (D.phase x) (D.phase x)) 0) 0)
theorem in15_congr {D D' : Scene G} (hs : D.s = D'.s) (hL : D.L = D'.L) (hl : D.lane = D'.lane) (x : FirstDraws G) (cu gm) :
    In15 D { x with cu := cu, gm := gm } = In15 D' x := by
  obtain ⟨_, _, _, _, _, _, _⟩ := D
  obtain ⟨_, _, _, _, _, _, _⟩ := D'
  obtain rfl := hs; obtain rfl := hL; obtain rfl := hl
  rfl
theorem t15_out {s : Crs G} {t : Task G} {L : Layout G} (j : Party G) {sc : Tape G → Coins G → Scene G} (hL : L.Fits t)
    (hs : Scenes s t L sc) (c : Coins G) :
    mean (lawD false (taped j L.block)) (fun τ => miss (Narrow (sc τ c) τ.x → τ.E3 (sc τ c))) ≤ nano 366211 := by
  refine (mean_taped_cubes false j (fun τ y => miss (In15 (sc τ c) τ.x y)) fun τ cu gm => ?_).trans_le
    (Moulin.Base.mean_le _ fun τ _ => ?_)
  · rw [← in15_congr ((hs _ c).1.trans (hs τ c).1.symm) ((hs _ c).2.2.1.trans (hs τ c).2.2.1.symm)
      ((hs τ c).2.2.2.2 cu gm) τ.x cu gm]
  by_cases hn : Narrow (sc τ c) τ.x
  swap
  · exact Moulin.Base.mean_le _ fun y _ => (miss_of fun h => (hn h).elim).trans_le zero_le
  have hF : (sc τ c).L.Fits (sc τ c).t := by rw [(hs τ c).2.1, (hs τ c).2.2.1]; exact hL
  refine (mean_union (univ : Finset (Fin 3 × Fin 8)) _ (fun i (y : Fin 3 → Fin 8 → ℤ) =>
    Moulin.Engine.Inner (9 * 2 ^ 152) (claimMargin (sc τ c).L.block) (y i.1 i.2 +
    co ((sc τ c).weigh i.1 i.2 (fun p => (sc τ c).dot p ((sc τ c).phase τ.x) ((sc τ c).phase τ.x)) 0) 0))
    fun y _ h _ l d => h (l, d) (mem_univ _)).trans
    ((sum_le_sum (g := fun _ => ((9 * 2 ^ 136 : ℕ) : ℝ≥0∞) / (9 * 2 ^ 152 : ℕ)) fun i _ => ?_).trans ?_)
  · refine le_trans (le_of_eq ?_) ((mean_cube_out false (G := G) (Λ := 9 * 2 ^ 152) (by norm_num)
      ((margin_le _).trans (by norm_num)) (own_le hF hn i.1 i.2)).trans
      (ENNReal.div_le_div_right (Nat.cast_le.2 (margin_le _)) _))
    rw [← mean_eval false (fun _ : Fin 8 => MoulinBlock.Engine.interval _) i.2, ← mean_eval false (fun _ : Fin 3 => family fun _ => MoulinBlock.Engine.interval _) i.1]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, frac_eq _ (by norm_num)]
    exact count_le _ (by norm_num)

theorem ownList_nth (x : FirstDraws G) (r : Fin 1) : ownList x 0 = x.w .sk ∧ ownList x 1 = x.w .uk ∧
    nth (ownList x) (2 + r) = x.e0 r ∧ nth (ownList x) (3 + r) = x.e1 r := by
  fin_cases r <;> exact ⟨rfl, rfl, rfl, rfl⟩
def shifts (γ : O) (x : FirstDraws G) : Fin 2 → Fin 1 → O :=
  ![fun r => γ * (x.w .sk * (x.w .sk)), fun r => γ * (x.e1 r * x.w .sk + x.e0 r * x.w .uk)]
theorem cubes_out {o : Fin 2 → Fin 1 → O} (ho : ∀ i r, Moulin.Engine.size (o i r) ≤ 17 * 2 ^ 15) :
    mean (lawD false (sixOf (G := G) (MoulinBlock.Engine.interval (3 * 2 ^ 47))))
      (fun y => miss (∀ i r, ∀ n < 16384, Moulin.Engine.Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (y i r - o i r) n))) ≤ nano 43234 := by
  refine (mean_union ((univ : Finset (Fin 2 × Fin 1)) ×ˢ range 16384) _ (fun i (y : Fin 2 → Fin 1 → O) =>
    Moulin.Engine.Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (y i.1.1 i.1.2) (1 * i.2) + -co (o i.1.1 i.1.2) i.2)) fun y _ h i r n hn => ?_).trans
    ((sum_le_sum (g := fun _ => ((17 * 2 ^ 15 : ℕ) : ℝ≥0∞) / (3 * 2 ^ 47 : ℕ)) fun i hi => ?_).trans ?_)
  · have := h ((i, r), n) (mem_product.2 ⟨mem_univ _, mem_range.2 hn⟩)
    rwa [one_mul, ← sub_eq_add_neg, ← co_sub] at this
  · refine le_trans (le_of_eq ?_) (mean_cube_out false (G := G) (s := -co (o i.1.1 i.1.2) i.2) (by norm_num) (by norm_num)
      (by rw [Int.natAbs_neg]; exact (natAbs_le_size _ _).trans (ho _ _)))
    rw [← mean_co false _ (d := 1) (n := i.2) (by rw [Nat.div_one]; exact mem_range.1 (mem_product.1 hi).2) one_pos,
      ← mean_eval false (fun _ : Fin 1 => elt 1 (MoulinBlock.Engine.interval _)) i.1.2, ← mean_eval false (fun _ : Fin 2 => family fun _ => elt 1 _) i.1.1]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  · rw [sum_const, card_product, card_range, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      frac_eq _ (by norm_num)]
    exact count_le _ (by norm_num)
theorem t17_out (j : Party G) {blk : Bool} (c : Coin3) : mean (lawD false (taped j blk)) (fun τ => miss (τ.E4 (challenge c))) ≤
    nano 43234 + .ofReal (9 / 8) * spill (G := G) c := by
  refine le_trans (Moulin.Base.mean_mono _ fun τ _ => miss_mono fun h r n hn => ⟨h 0 r n hn, h 1 r n hn⟩)
    ((mean_taped_cu false j fun x y => miss (∀ i r, ∀ n < 16384,
      Moulin.Engine.Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (y i r - shifts (challenge c) x i r) n))).trans_le ?_)
  refine (Moulin.Base.mean_mono _ (g' := fun x => nano 43234 + miss (∀ i r, Moulin.Engine.size (shifts (challenge c) x i r) ≤ 17 * 2 ^ 15))
    fun x _ => ?_).trans ?_
  · by_cases h : ∀ i r, Moulin.Engine.size (shifts (challenge c) x i r) ≤ 17 * 2 ^ 15
    · exact (cubes_out h).trans le_self_add
    · rw [miss_not h]; exact (Moulin.Base.mean_le_one _ fun y => miss_le_one _).trans le_add_self
  rw [Moulin.Base.mean_add, Moulin.Base.mean_const]
  refine add_le_add le_rfl ((mean_le_fac ((cost_drawn_le j blk).trans
    (le_add_right (le_add_right (le_add_right le_self_add)))) _).trans (mul_le_mul_right ?_ _))
  refine le_trans (Moulin.Base.mean_mono _ fun x _ => miss_mono fun h => ?_) ((Sound.mean_drawn true j fun v _ => miss (∀ r : Fin 1,
    Moulin.Engine.size (challenge c * (v 0 * (v 0))) ≤ 17 * 2 ^ 15 ∧
      Moulin.Engine.size (challenge c * (nth v (3 + r) * v 0 + nth v (2 + r) * v 1)) ≤ 17 * 2 ^ 15)).trans_le (le_of_eq ?_))
  · rw [Fin.forall_fin_two, ← forall_and]
    intro r
    obtain ⟨h0, h1, h2, h3⟩ := ownList_nth x r
    have := h r
    rwa [h0, h1, h2, h3] at this
  · simp only [Moulin.Base.mean_const, spill, ite_miss]
end MoulinBlock.Engine.Witness.Decl
