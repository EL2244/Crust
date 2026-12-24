import Glaze.Samples.Proof.Slope
import Glaze.Lasting.Proof.Lane
import Glaze.Lasting.Proof.ColumnsCells

/-! # The column test

A point is a column with another digit, and its vector lists the slopes of all keys between the two digits. After a pass
all points that are left have vectors with one image. If these vectors differ, many pairs of them meet, and Markov's
inequality on the number of such pairs gives the bound. -/

noncomputable section

namespace Glaze.Samples

open Finset
open Glaze.Lasting (chance chance_le_of_update chance_mono chance_forall chance_eq ind ind_le ind_nonneg ind_pos)
open scoped Classical

theorem chance_nonneg {α : Type} [Fintype α] (E : α → Prop) : 0 ≤ chance E := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem chance_never {α : Type} [Fintype α] {E : α → Prop} (h : ∀ x, ¬ E x) : chance E = 0 := by
  simp [chance, h]

theorem chance_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (E : β → Prop) :
    chance (fun x => E (e x)) = chance E := by
  unfold chance
  rw [Fintype.card_congr e]
  congr 2
  exact card_equiv e (by simp)

/-- A vector that is not zero meets fixed values in `n` lanes with chance at most `p^-n`. -/
theorem meet_chance {p V n : ℕ} [Fact p.Prime] (d : Fin V → ZMod p) (hd : d ≠ 0) (t : Fin n → ZMod p) :
    chance (fun χ : Fin n → Fin V → ZMod p => ∀ l, ∑ v, χ l v * d v = t l) ≤ 1 / p ^ n := by
  obtain ⟨v₀, hv⟩ := Function.ne_iff.1 hd
  rw [chance_forall fun l (x : Fin V → ZMod p) => ∑ v, x v * d v = t l]
  have one : ∀ l, chance (fun x : Fin V → ZMod p => ∑ v, x v * d v = t l) ≤ 1 / p := fun l => by
    have := chance_le_of_update (α := Fin V → ZMod p) (fun x y => Function.update x v₀ y) (fun x => x v₀)
      (fun x y => by simp) (fun x y => by simp) (fun x => ∑ v, x v * d v = t l) 1 fun x => ?_
    · rwa [ZMod.card, Nat.cast_one] at this
    refine ⟨{(t l - ∑ v ∈ univ.erase v₀, x v * d v) / d v₀}, by simp, fun y hy => ?_⟩
    rw [← add_sum_erase _ _ (mem_univ v₀), Function.update_self,
      sum_congr rfl fun v hv => by rw [Function.update_of_ne (mem_erase.1 hv).1]] at hy
    rw [mem_singleton, eq_div_iff hv, eq_sub_iff_add_eq]
    exact hy
  refine (prod_le_prod₀ (fun l _ => chance_nonneg _) fun l _ => one l).trans (le_of_eq ?_)
  rw [prod_const, card_univ, Fintype.card_fin, div_pow, one_pow]

/-- Markov's inequality on a count of events. -/
theorem markov_count {α β : Type} [Fintype α] (S : Finset β) (E : β → α → Prop) (B : α → Prop) {k : ℕ} (hk : 0 < k) {ε : ℝ}
    (hE : ∀ b ∈ S, chance (E b) ≤ ε) (hB : ∀ x, B x → k ≤ (S.filter fun b => E b x).card) : chance B ≤ S.card * ε / k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : chance B ≤ (∑ b ∈ S, chance (E b)) / k := by
    simp only [chance_eq]
    rw [← sum_div, div_right_comm, sum_comm, sum_div _ _ (k : ℝ)]
    refine div_le_div_of_nonneg_right (sum_le_sum fun x _ =>
      ind_le (div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) k0.le) fun h => ?_) (Nat.cast_nonneg _)
    rw [one_le_div k0]
    simp only [ind, sum_boole]
    exact_mod_cast hB x h
  refine h1.trans (div_le_div_of_nonneg_right ((sum_le_card_nsmul _ _ ε hE).trans_eq (nsmul_eq_mul _ _)) k0.le)

/-- A map that is not constant on `A` differs on `2 (|A| - 1)` ordered pairs at least. -/
theorem pairs_ge {β γ : Type} (A : Finset β) (g : β → γ) {x₀ x₁ : β} (h₀ : x₀ ∈ A) (h₁ : x₁ ∈ A) (ne : g x₀ ≠ g x₁)
    (T : Finset (β × β)) (hT : ∀ x ∈ A, ∀ y ∈ A, g x ≠ g y → (x, y) ∈ T) : (A.card - 1) * 2 ≤ T.card := by
  let t : β → β := fun z => if g z = g x₀ then x₁ else x₀
  have tA : ∀ z, t z ∈ A := fun z => by simp only [t]; split_ifs; exacts [h₁, h₀]
  have tg : ∀ z, g z ≠ g (t z) := fun z => by
    simp only [t]; split_ifs with e
    · rw [e]; exact ne
    · exact e
  have cross : ∀ z z', z ≠ x₀ → z' ≠ x₀ → z = t z' → t z = z' → False := fun z z' hz hz' e e' => by
    have : z = x₁ := by
      simp only [t] at e; split_ifs at e
      · exact e
      · exact absurd e hz
    subst this
    simp only [t, if_neg ne.symm] at e'
    exact hz' e'.symm
  rw [← card_erase_of_mem h₀, show 2 = (univ : Finset Bool).card from rfl, ← card_product]
  refine card_le_card_of_injOn (fun z => if z.2 = true then (z.1, t z.1) else (t z.1, z.1)) ?_ ?_
  · rintro ⟨z, b⟩ hz
    have hz := mem_of_mem_erase (mem_product.1 hz).1
    cases b
    · exact hT _ (tA z) _ hz (tg z).symm
    · exact hT _ hz _ (tA z) (tg z)
  · rintro ⟨z, b⟩ hz ⟨z', b'⟩ hz' e
    have hz := ne_of_mem_erase (mem_product.1 hz).1
    have hz' := ne_of_mem_erase (mem_product.1 hz').1
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_true, if_false, Prod.mk.injEq] at e
    · rw [e.2]
    · exact (cross z z' hz hz' e.2 e.1).elim
    · exact (cross z z' hz hz' e.1 e.2).elim
    · rw [e.1]

/-- A product over `64^20` has factors of sum over 1,280. -/
theorem sum_gt (g : Column → ℕ) (h : 2 ^ 120 < ∏ c, g c) : 1280 < ∑ c, g c := by
  by_contra hn
  have h1 : (∏ c, (g c : ℝ)) ≤ ∏ c : Column, (64 : ℝ) * Real.exp ((g c : ℝ) / 64 - 1) :=
    prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun c _ => by
      have := Real.add_one_le_exp ((g c : ℝ) / 64 - 1)
      linarith
  have h2 : ∑ c, ((g c : ℝ) / 64 - 1) ≤ 0 := by
    have : ∑ c, (g c : ℝ) ≤ 1280 := by exact_mod_cast not_lt.1 hn
    rw [sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin]
    norm_num
    linarith
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum] at h1
  have h3 := Real.exp_le_one_iff.2 h2
  have h4 : (64 : ℝ) ^ 20 < ∏ c, (g c : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast h
  exact absurd (h4.trans_le (h1.trans (mul_le_of_le_one_right (by positivity) h3))) (lt_irrefl _)

theorem exists_gt (g : Column → ℕ) (h : 2 ^ 120 < ∏ c, g c) : ∃ c, 64 < g c := by
  by_contra hn
  have := prod_le_pow_card univ g 64 fun c _ => not_lt.1 fun e => hn ⟨c, e⟩
  rw [card_univ, Fintype.card_fin] at this
  exact absurd (h.trans_le this) (by norm_num)

theorem dig_sub_ne {p : ℕ} (hp : 2 ^ 22 < p) {δ δ' : Digit} (h : δ ≠ δ') : (dig δ : ZMod p) - dig δ' ≠ 0 := fun e => by
  have := dig_mem δ
  have := dig_mem δ'
  have hp' : (2 : ℤ) ^ 22 < p := by exact_mod_cast hp
  exact h (dig_injective (sub_eq_zero.1 (eq_zero_of_cast (p := p) (by push_cast; exact e) (by rw [abs_lt]; omega))))

theorem le_rpow {x y : ℝ} (n k : ℕ) (hn : n ≠ 0) (hy : y * n = k) (h : x ^ n ≤ 2 ^ k) : x ≤ 2 ^ y := by
  refine le_of_pow_le_pow_left₀ hn (by positivity) ?_
  rwa [← Real.rpow_natCast ((2 : ℝ) ^ y), ← Real.rpow_mul (by norm_num), hy, Real.rpow_natCast]

theorem columnClaim : ColumnClaim := by
  intro p V n _ hp a θ Δ
  let vec : (_ : Column) × Digit → Fin V ⊕ Fin n → ZMod p := fun x i =>
    ((a i).key (θ i x.1) x.2 - (a i).key (θ i x.1) (Δ x.1)) / (dig x.2 - dig (Δ x.1))
  let img : (Fin n → Fin V → ZMod p) → (Fin V ⊕ Fin n → ZMod p) → Fin n → ZMod p := fun χ w l =>
    ∑ v, χ l v * w (.inl v) + w (.inr l)
  let pts : Finset ((_ : Column) × Digit) := univ.sigma fun c => univ.erase (Δ c)
  have hpts : pts.card = 40940 := by
    rw [card_sigma, sum_congr rfl fun c _ => card_erase_of_mem (mem_univ _), sum_const, card_univ, card_univ, Fintype.card_fin,
      Fintype.card_fin]
    rfl
  let S := pts.offDiag.filter fun x => vec x.1 ≠ vec x.2
  have hS : (S.card : ℝ) ≤ 40940 * 40939 := by
    have := card_filter_le pts.offDiag fun x => vec x.1 ≠ vec x.2
    rw [offDiag_card, hpts] at this
    exact_mod_cast this
  have p0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  refine (markov_count S (fun x χ => img χ (vec x.1) = img χ (vec x.2)) _ (k := 2520) (by norm_num) (ε := 1 / p ^ n)
    (fun x hx => ?_) fun χ hχ => ?_).trans ?_
  · have ne := (mem_filter.1 hx).2
    by_cases hv : (fun v => vec x.1 (.inl v) - vec x.2 (.inl v)) = 0
    · rw [chance_never fun χ e => ne (funext fun i => ?_)]
      · positivity
      have hv' : ∀ v, vec x.1 (.inl v) = vec x.2 (.inl v) := fun v => sub_eq_zero.1 (congrFun hv v)
      rcases i with v | l
      · exact hv' v
      · have := congrFun e l
        simp only [img, hv'] at this
        exact add_left_cancel this
    · refine (chance_mono fun χ e l => ?_).trans (meet_chance _ hv fun l => vec x.2 (.inr l) - vec x.1 (.inr l))
      have := congrFun e l
      simp only [img] at this
      simp only [mul_sub, sum_sub_distrib]
      linear_combination this
  · obtain ⟨u, y, G, hΔ, hy, hG, bad⟩ := hχ
    let A : Finset ((_ : Column) × Digit) := univ.sigma fun c => (G c).erase (Δ c)
    have hA : 1261 ≤ A.card := by
      have e : ∑ c, (G c).card = A.card + ∑ _c : Column, 1 := by
        rw [card_sigma, ← sum_add_distrib]
        exact sum_congr rfl fun c _ => (card_erase_add_one (hΔ c)).symm
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at e
      have := sum_gt _ hG
      omega
    have image : ∀ x ∈ A, img χ (vec x) = u := fun x hx => funext fun l => by
      obtain ⟨ne, hx⟩ := mem_erase.1 (mem_sigma.1 hx).2
      have d := dig_sub_ne hp ne
      have e1 := hy _ _ hx l
      have e2 := hy _ _ (hΔ x.1) l
      simp only [img, vec, ← mul_div_assoc, ← sum_div, mul_sub, sum_sub_distrib]
      rw [← add_div, div_eq_iff d]
      linear_combination e1 - e2
    obtain ⟨x₀, h₀⟩ : A.Nonempty := card_pos.1 (by omega)
    have : ∃ x₁ ∈ A, vec x₀ ≠ vec x₁ := by
      by_contra hn
      have same : ∀ x ∈ A, vec x₀ = vec x := fun x hx => by_contra fun e => hn ⟨x, hx, e⟩
      have line : ∀ i c, (a i).Line (θ i c) (vec x₀ i) (G c) := fun i c =>
        ⟨(a i).key (θ i c) (Δ c) - vec x₀ i * dig (Δ c), fun δ hδ => by
          by_cases e : δ = Δ c
          · rw [e]
          · have := congrFun (same ⟨c, δ⟩ (mem_sigma.2 ⟨mem_univ _, mem_erase.2 ⟨e, hδ⟩⟩)) i
            rw [eq_div_iff (dig_sub_ne hp e)] at this
            linear_combination -this⟩
      obtain ⟨c, hc⟩ := exists_gt _ hG
      exact bad ⟨vec x₀, fun i => ⟨⟨_, _, line i c, hc⟩, line i⟩, fun l => (congrFun (image x₀ h₀) l).symm⟩
    obtain ⟨x₁, h₁, ne⟩ := this
    have sub : ∀ x ∈ A, x ∈ pts := fun x hx =>
      mem_sigma.2 ⟨mem_univ _, mem_erase.2 ⟨(mem_erase.1 (mem_sigma.1 hx).2).1, mem_univ _⟩⟩
    refine le_trans (by omega) (pairs_ge A vec h₀ h₁ ne _ fun x hx y hy e => ?_)
    exact (@mem_filter _ _ (_) _ _).2 ⟨mem_filter.2 ⟨mem_offDiag.2 ⟨sub x hx, sub y hy, fun e' => e (congrArg vec e')⟩, e⟩,
      (image x hx).trans (image y hy).symm⟩
  · have : (665097 : ℝ) ≤ 2 ^ (19.4 : ℝ) := le_rpow 5 97 (by norm_num) (by norm_num) (by norm_num)
    rw [mul_one_div, div_right_comm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    push_cast
    linarith

end Glaze.Samples

end
