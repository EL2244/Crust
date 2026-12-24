import Moulin.Proof.Engine.FactsGamma
import Moulin.Proof.Engine.FactsMaps
import MoulinUnaided.Proof.EngineWitness.DeclProxy
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Decl
open Classical Finset Real
open scoped ENNReal
variable {G : Setup}
attribute [local irreducible] co Moulin.Engine.size pos cen elt challenge

theorem exp_neg_le {n k : ℕ} (h : (2 : ℝ) ^ k ≤ 2.718 ^ n) : exp (-n) ≤ 1 / 2 ^ k := by
  rw [exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) (h.trans ?_)
  rw [← exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) n
theorem lenSq_one : lenSq 1 = 1 := by simp [lenSq, co_one]
theorem tail_elt {d : ℕ} (hd : 0 < d) (c : Coin3) : mean (lawD true (elt d (draw (G := G) .small))) (fun b =>
    mean (lawD true (elt d (draw (G := G) (.wide 3 0)))) fun a => miss (Moulin.Engine.size (a + challenge c * b) ≤ 4600)) ≤
      .ofReal (1 / 32 / 10 ^ 9) := by
  rw [← mean_pair (g := fun x => miss (Moulin.Engine.size (x.2 + challenge c * x.1) ≤ 4600))]
  refine (mean_union (range 16384) _ (fun n (x : O × O) => |(co (challenge c * x.1) n : ℝ) + co (1 * x.2) n| ≤ 4600)
    fun x _ h => size_le_iff.2 fun n => ?_).trans
    ((sum_le_sum (g := fun _ => 2 • ENNReal.ofReal (1 / 2 ^ 50)) fun n hn => ?_).trans ?_)
  · by_cases hn : n < 16384
    · have := h n (mem_range.2 hn)
      rw [one_mul, add_comm, ← Int.cast_add, ← co_add] at this
      zify
      exact_mod_cast this
    · rw [co_eq_zero _ (not_lt.1 hn)]; exact Nat.zero_le _
  · refine (two_tails (proxy1_add
      (proxy_elt (proxy_draw .small rfl (by norm_num [Dist.aim])) (sq_nonneg _) (challenge c) hd (mem_range.1 hn))
      (proxy_elt (proxy_wide (n := 1718) (by decide) (by norm_num)) (by positivity) 1 hd (mem_range.1 hn)))
      (t := 23 / 1500) (by norm_num) 4600).trans (nsmul_le_nsmul_right (ENNReal.ofReal_le_ofReal ?_) 2)
    refine (exp_le_exp.2 ?_).trans (exp_neg_le (n := 35) (by norm_num))
    rw [lenSq_gamma, lenSq_one]
    norm_num [Dist.aim]
  · rw [sum_const, card_range, ← mul_nsmul']
    exact count_le _ (by norm_num)
def partAt (j : Party G) : Fin 6 ⊕ Fin 42 ⊕ Fin 3 → Moulin.Engine.Part G := Sum.elim (.rk j) (Sum.elim .cn ![.sk, .uk, .ck])
def lineAt (j : Party G) : Fin 6 ⊕ Fin 42 ⊕ Fin 32 ⊕ Unit → Relation G :=
  Sum.elim (.ua j) (Sum.elim .cb (Sum.elim .ub fun _ => .ca))
theorem err_aux (D : Scene G) {γ : O} (hγ : In 128 γ) (m w w' : Moulin.Engine.Part G → O) (l : Relation G) (a b : O)
    (h : D.plain w' l = D.plain w l) :
    Moulin.Engine.size (cen Q0 (pos Q0 (D.plain m l + a) + γ * pos Q0 (D.plain w' l + b + 0) - D.plain (m + γ • w) l)) ≤
      Moulin.Engine.size (a + γ * b) := by
  refine size_cen_le ((((cong_pos _ _).add ((Cong.refl _ γ).mul (cong_pos _ _))).sub (Cong.refl _ _)).trans ?_)
  rw [h, plain_add, plain_mul D hγ, show D.plain m l + a + γ * (D.plain w l + b + 0) - (D.plain m l + γ * D.plain w l) =
    a + γ * b by ring]
  exact Cong.refl _ _
theorem err_of (D : Scene G) (j : Party G) (τ : Tape G) {γ : O} (hγ : In 128 γ) (l : Relation G) (h1 : l.mod = Q0)
    (h2 : τ.sent D j γ (.tau l) = pos Q0 (D.plain τ.mask l + τ.me l))
    (h3 : D.b (τ.sent D j γ) l = pos Q0 (D.plain τ.x.w l + τ.x.e l + 0))
    (h4 : D.map (τ.z γ) l = D.plain (τ.mask + γ • τ.w) l) (h5 : D.plain τ.x.w l = D.plain τ.w l) :
    Moulin.Engine.size (D.err γ (τ.sent D j γ) (τ.z γ) l) ≤ Moulin.Engine.size (τ.me l + γ * τ.x.e l) := by
  rw [Scene.err, h1, h2, h3, h4]
  exact err_aux D hγ τ.mask τ.w τ.x.w _ _ _ h5
theorem plain_w (D : Scene G) (j : Party G) (τ : Tape G) (i) : D.plain τ.x.w (lineAt j i) = D.plain τ.w (lineAt j i) := by
  rcases i with i | i | i | i <;> rfl
attribute [local irreducible] Scene.plain in
theorem err_le (D : Scene G) (j : Party G) (τ : Tape G) {γ : O} (hγ : In 128 γ) (i) :
    Moulin.Engine.size (D.err γ (τ.sent D j γ) (τ.z γ) (lineAt j i)) ≤ Moulin.Engine.size (τ.me (lineAt j i) + γ * τ.x.e (lineAt j i)) := by
  refine err_of D j τ hγ _ ?_ ?_ ?_ ?_ (plain_w D j τ i) <;> rcases i with i | i | i | i <;> rfl
theorem part_out (j : Party G) (c : Coin3) (i) : mean (lawD true (taped j))
    (fun τ => miss (Moulin.Engine.size (τ.mw (partAt j i) + challenge c * τ.x.w (partAt j i)) ≤ 4600)) ≤ .ofReal (1 / 32 / 10 ^ 9) := by
  have hx : (∀ r, partAt j i ≠ .lk r) ∧ ∀ k n, partAt j i = .rk k n → k = j := by
    rcases i with i | i | i
    · simp [partAt]
    · simp [partAt]
    · fin_cases i <;> simp [partAt]
  refine (mean_taped_masks true j fun a m => miss (Moulin.Engine.size (m.1 (partAt j i) + challenge c * a.1 (partAt j i)) ≤ 4600)).trans_le ?_
  refine ((Moulin.Base.mean_congr _ fun a _ => mean_part true j _ _ hx fun y => miss (Moulin.Engine.size (y + challenge c * a.1 (partAt j i)) ≤ 4600)).trans
    (mean_part true j _ _ hx fun b => mean _ fun y => miss (Moulin.Engine.size (y + challenge c * b) ≤ 4600))).trans_le (tail_elt ?_ c)
  cases partAt j i <;> simp [Part.stride]
theorem line_out (j : Party G) (c : Coin3) (i) : mean (lawD true (taped j))
    (fun τ => miss (Moulin.Engine.size (τ.me (lineAt j i) + challenge c * τ.x.e (lineAt j i)) ≤ 4600)) ≤ .ofReal (1 / 32 / 10 ^ 9) := by
  have hx : (∀ r, lineAt j i ≠ .ko r) ∧ (∀ c, lineAt j i ≠ .cl c) ∧ ∀ k n, lineAt j i = .ua k n → k = j := by
    rcases i with i | i | i | i <;> simp [lineAt]
  refine (mean_taped_masks true j fun a m => miss (Moulin.Engine.size (m.2 (lineAt j i) + challenge c * a.2 (lineAt j i)) ≤ 4600)).trans_le ?_
  refine ((Moulin.Base.mean_congr _ fun a _ => mean_line true j _ _ hx fun y => miss (Moulin.Engine.size (y + challenge c * a.2 (lineAt j i)) ≤ 4600)).trans
    (mean_line true j _ _ hx fun b => mean _ fun y => miss (Moulin.Engine.size (y + challenge c * b) ≤ 4600))).trans_le (tail_elt ?_ c)
  cases lineAt j i <;> simp [Relation.stride]
theorem own18_out (j : Party G) (sc : Tape G → Scene G) (c : Coin3) : mean (lawD false (taped j)) (fun τ =>
    miss ((sc τ).Binds {j} 1 (challenge c) (τ.sent (sc τ) j (challenge c)) (τ.z (challenge c)))) ≤ nano 5 := by
  refine (mean_taped_le j _).trans ((mul_le_mul_right ((mean_union univ _ (fun i τ => Sum.elim
    (fun i => Moulin.Engine.size (τ.mw (partAt j i) + challenge c * τ.x.w (partAt j i)) ≤ 4600)
    (fun i => Moulin.Engine.size (τ.me (lineAt j i) + challenge c * τ.x.e (lineAt j i)) ≤ 4600) i) fun τ _ h => ?_).trans
    (sum_le_sum (g := fun _ => ENNReal.ofReal (1 / 32 / 10 ^ 9)) fun i _ => ?_)) _).trans ?_)
  · have hp i := h (.inl i) (mem_univ _)
    have hl i := (err_le (sc τ) j τ (In_gamma c) i).trans (h (.inr i) (mem_univ _))
    refine ⟨fun k hk i => ?_, hp (.inr (.inr 0)), hp (.inr (.inr 1)), hp (.inr (.inr 2)), hl (.inr (.inr (.inr ()))),
      fun g => hl (.inr (.inr (.inl g))), fun g => ⟨hp (.inr (.inl g)), hl (.inr (.inl g))⟩⟩
    obtain rfl := mem_singleton.1 hk
    exact ⟨hp (.inl i), hl (.inl i)⟩
  · rcases i with i | i
    · exact part_out j c i
    · exact line_out j c i
  · rw [sum_const, card_univ]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
end MoulinUnaided.Engine.Witness.Decl
