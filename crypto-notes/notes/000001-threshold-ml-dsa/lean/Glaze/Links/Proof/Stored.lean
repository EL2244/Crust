import Glaze.Links.Proof.Cells
import Glaze.Links.Proof.Rows
import Glaze.Links.Proof.Many

/-! # Lost marks on links -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Links

open Finset Glaze.Lasting
open scoped Classical

/-- The weight of a column that is not yet known. -/
def odds {Digit : Type} (F : ℕ) (g : Finset Digit) : ℝ := if F + 1 < g.card then (F + 1) / g.card else 1

theorem odds_nonneg {Digit : Type} (F : ℕ) (g : Finset Digit) : 0 ≤ odds F g := by unfold odds; split_ifs <;> positivity

theorem odds_le_one {Digit : Type} (F : ℕ) (g : Finset Digit) : odds F g ≤ 1 := by
  unfold odds
  split_ifs with h
  · exact div_le_one_of_le₀ (by exact_mod_cast h.le) (Nat.cast_nonneg _)
  · exact le_rfl

theorem chord {K F s : ℝ} (F0 : 0 ≤ F) (hs : 2 * F + 1 < s) (hK : s ≤ K) (h2 : 2 * F + 1 < K) :
    1 + (F + 1) / (s - F) ≤ (1 + (F + 1) / (K - F)) * (1 + (K * (1 / s) - 1) / (K / (2 * F + 1) - 1)) := by
  have s0 : 0 < s := by linarith
  have sF : 0 < s - F := by linarith
  have KF : 0 < K - F := by linarith
  have Km : 0 < K - (2 * F + 1) := by linarith
  have m0 : 0 < 2 * F + 1 := by linarith
  have e : (K * (1 / s) - 1) / (K / (2 * F + 1) - 1) = (2 * F + 1) * (K - s) / (s * (K - (2 * F + 1))) := by
    field_simp
  have e' : (F + 1) / (s - F) = (F + 1) / (K - F) + (F + 1) * (K - s) / ((s - F) * (K - F)) := by
    field_simp; ring
  have le : (F + 1) * (K - s) / ((s - F) * (K - F)) ≤ (2 * F + 1) * (K - s) / (s * (K - (2 * F + 1))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : (F + 1) * s ≤ (2 * F + 1) * (s - F) := by nlinarith
    have a2 := mul_le_mul a1 (show K - (2 * F + 1) ≤ K - F by linarith) Km.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 hK)]
  have l0 : 0 ≤ (2 * F + 1) * (K - s) / (s * (K - (2 * F + 1))) := div_nonneg (mul_nonneg m0.le (by linarith)) (by positivity)
  have w0 : 0 ≤ (F + 1) / (K - F) := by positivity
  rw [e, e']
  nlinarith [mul_nonneg w0 l0]

variable {V f q n b F : ℕ}

theorem two_le_base (h : 2 * (2 * F + 1) < 2 ^ b) : (2 : ℝ) < 2 ^ b / (2 * F + 1) := by
  rw [lt_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem one_le_column (h : 2 * (2 * F + 1) < 2 ^ b) : (1 : ℝ) ≤ 1 + (F + 1) / (2 ^ b - F) := by
  have : (2 * (2 * F + 1) : ℝ) < 2 ^ b := by exact_mod_cast h
  have F0 : (0 : ℝ) ≤ F := Nat.cast_nonneg F
  exact le_add_of_nonneg_right (div_nonneg (by positivity) (by linarith))

/-- The product of one link lies under each line of the hull at the gain of the sets that early tests left. -/
theorem link_line (h : 2 * (2 * F + 1) < 2 ^ b) (k : ℕ) {E H : Fin n → Finset (Fin (2 ^ b))} {Y : Finset (Fin n)} {x : ℕ} (hx : x ≤ F)
    (hE : ∀ c, c ∈ Y ∨ (E c).card ≤ (H c).card + x) : ∏ c ∈ Yᶜ, (1 + odds F (H c)) ≤
      thetaLost n b F * (cut (2 ^ b / (2 * F + 1)) k + slope (2 ^ b / (2 * F + 1)) k * gain E) := by
  have hK := two_le_base h
  have θ1 := one_le_column h
  have h' : (2 * (2 * F + 1) : ℝ) < 2 ^ b := by exact_mod_cast h
  have F0 : (0 : ℝ) ≤ F := Nat.cast_nonneg F
  set K' : ℝ := 2 ^ b / (2 * F + 1) with eK
  let u := fun c => min (2 ^ b * inv (E c)) K'
  have low : ∀ c, 1 ≤ u c := fun c => le_min (card_digit b ▸ one_le_mul_inv (E c)) (by linarith)
  have line := prod_le_line hK.le univ low (fun c => min_le_right _ _) k
  have up : ∏ c, u c ≤ gain E := by
    rw [gain, card_digit]
    exact prod_le_prod₀ (fun c _ => zero_le_one.trans (low c)) fun c _ => min_le_left _ _
  have l0 : ∀ c, 0 ≤ (u c - 1) / (K' - 1) := fun c => div_nonneg (by linarith [low c]) (by linarith)
  have each : ∀ c ∉ Y, 1 + odds F (H c) ≤ (1 + (F + 1) / (2 ^ b - F)) * (1 + (u c - 1) / (K' - 1)) := fun c hc => by
    have hs := (hE c).resolve_left hc
    by_cases big : 2 * F + 1 < (E c).card
    · have big' : (2 * F + 1 : ℝ) < (E c).card := by exact_mod_cast big
      have hs' : ((E c).card : ℝ) - F ≤ (H c).card := by
        have : (E c).card ≤ (H c).card + F := by omega
        have : ((E c).card : ℝ) ≤ (H c).card + F := by exact_mod_cast this
        linarith
      have ei : inv (E c) = 1 / (E c).card := by rw [Lasting.inv, max_eq_right (by linarith)]
      have eu : u c = 2 ^ b * (1 / (E c).card) := by
        simp only [u, ei]
        refine min_eq_left ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) big'.le
      rw [eu, odds, if_pos (by omega)]
      refine le_trans (add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by linarith) hs') 1)
        (chord F0 big' ?_ (by linarith))
      rw [← card_digit]
      exact_mod_cast card_le_univ _
    · have eu : u c = K' := by
        refine min_eq_right ?_
        rw [Lasting.inv, mul_one_div]
        refine div_le_div_of_nonneg_left (by positivity) (lt_max_of_lt_left one_pos) (max_le (by linarith) ?_)
        exact_mod_cast not_lt.1 big
      rw [eu, div_self (by linarith)]
      linarith [odds_le_one F (H c)]
  calc _ ≤ ∏ c ∈ Yᶜ, (1 + (F + 1) / (2 ^ b - F) : ℝ) * (1 + (u c - 1) / (K' - 1)) :=
        prod_le_prod₀ (fun c _ => add_nonneg zero_le_one (odds_nonneg _ _)) fun c hc => each c (mem_compl.1 hc)
    _ ≤ ∏ c, (1 + (F + 1) / (2 ^ b - F) : ℝ) * (1 + (u c - 1) / (K' - 1)) := by
        have one : ∀ c, 1 ≤ (1 + (F + 1) / (2 ^ b - F) : ℝ) * (1 + (u c - 1) / (K' - 1)) := fun c =>
          one_le_mul_of_one_le_of_one_le θ1 (le_add_of_nonneg_right (l0 c))
        rw [← prod_mul_prod_compl Y]
        exact le_mul_of_one_le_left (prod_nonneg fun c _ => zero_le_one.trans (one c)) (one_le_prod_real _ one)
    _ ≤ _ := by
        rw [prod_mul_distrib, Fin.prod_const]
        exact mul_le_mul_of_nonneg_left (line.trans (add_le_add_right (mul_le_mul_of_nonneg_left up (slope_nonneg hK.le k)) _))
          (by positivity)

/-- After the fresh value shows, from any cell at which `ok` holds, for a bound `Φ` on the product over the named lists. -/
theorem after_shown_of {Fresh : Type} [Fintype Fresh] {ε : ℝ} {Φ : (Link V f q → ℝ) → ℝ}
    (ok : Book (Link V f q) (Fin (2 ^ b)) n → Prop) (v : List (Shown n) → Fin V)
    (S : List (Shown n) → Finset (Fin f)) (pin : List (Shown n) → Fin f → Fin q)
    (B : List (Shown n) → (Fin f → Finset (Fin n)) → Fresh → Prop) (τ : Fresh → Plan V f q n b)
    (hB : ∀ h J, ∑ x, ind (B h J x) ≤ ε)
    (Φ0 : ∀ N : Link V f q → ℝ, (∀ p, 0 ≤ N p) → 0 ≤ Φ N)
    (bound : ∀ s H N, Slots F s H N → ok s → (∀ j ∈ S s.view, s.fails (v s.view, j, pin s.view j) ≤ F) →
      ∏ j, (if j ∈ S s.view then ∏ c ∈ (s.known (v s.view, j, pin s.view j))ᶜ, (1 + odds F (H (v s.view, j, pin s.view j) c))
        else 1) ≤ Φ N) :
    Held F (fun N => ε * Φ N) fun (Δ : Digits V f q n b) s => ∑ x, ind (ok s ∧ ∃ t J,
      (∀ j ∈ S s.view, (Book.play F (τ x) Δ s t).fails (v s.view, j, pin s.view j) ≤ F ∧
        J j = (Book.play F (τ x) Δ s t).known (v s.view, j, pin s.view j)) ∧ (∀ j ∉ S s.view, J j = ∅) ∧ B s.view J x) := by
  intro s H N hS
  have all := bound s H N hS
  beta_reduce
  generalize s.view = h at all ⊢
  have ε0 : 0 ≤ ε := (sum_nonneg fun x _ => ind_nonneg _).trans (hB h fun _ => ∅)
  have N0 : ∀ p, 0 ≤ N p := fun p => (hS p).1
  have fit : ∀ Δ ∈ cell H, s.Fits Δ := fun Δ hΔ p c => (hS p).2.1 c (mem_cell.1 hΔ p c)
  let e := fun j : Fin f => ((v h, j, pin h j) : Link V f q)
  have he : Function.Injective e := fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1
  by_cases live : ok s ∧ ∀ j ∈ S h, s.fails (e j) ≤ F
  swap
  · exact (sum_eq_zero fun Δ hΔ => sum_eq_zero fun x _ => ind_neg fun ⟨o, t, J, h1, _⟩ => live ⟨o, fun j hj =>
      (((fit Δ hΔ).play (τ x) t).2.2 _).trans (h1 j hj).1⟩).trans_le (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ε0 (Φ0 N N0)))
  let fam := Fintype.piFinset fun j => if j ∈ S h then (s.known (e j))ᶜ.powerset else {∅}
  let full := fun (J : Fin f → Finset (Fin n)) j => if j ∈ S h then J j ∪ s.known (e j) else ∅
  let U := fun J : Fin f → Finset (Fin n) => place e fun j => (J j).filter fun c => F + 1 < (H (e j) c).card
  let G := fun J x (Δ : Digits V f q n b) => ind (∃ t, ∀ p, U J p ≠ ∅ →
    (Book.play F (τ x) Δ s t).fails p ≤ F ∧ U J p ⊆ (Book.play F (τ x) Δ s t).known p)
  have hit : ∀ J x, ∑ Δ ∈ cell H, G J x Δ ≤ (cell H).card * ∏ j, ∏ c ∈ J j, odds F (H (e j) c) := fun J x => by
    refine ((under_family F (U J) (τ x)).cover fun p => (hS p).2.1).trans ?_
    have e1 : ∏ j, ∏ c ∈ J j, odds F (H (e j) c) = ∏ p, ∏ c ∈ U J p, ((F + 1) / (H p c).card : ℝ) := by
      rw [prod_place he _ (fun p Y => ∏ c ∈ Y, ((F + 1) / (H p c).card : ℝ)) fun _ => prod_empty]
      exact prod_congr rfl fun j _ => (prod_filter ..).symm
    rw [needAll, one_mul, e1, card_cell, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun p _ => mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) (need_nonneg ..)) fun p _ => ?_
    have big : ∀ c ∈ U J p, F + 1 < (H p c).card := fun c hc => forall_place he
      (E := fun p Y => ∀ c ∈ Y, F + 1 < (H p c).card) (fun j _ c hc => (mem_filter.1 hc).2) p (ne_empty_of_mem hc) c hc
    rw [vol, ← prod_mul_prod_compl (U J p), mul_right_comm, ← prod_mul_distrib, mul_comm,
      prod_congr rfl (g := fun _ => (F + 1 : ℝ)) fun c hc => mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by have := big c hc; omega)),
      prod_const]
    exact mul_le_mul_of_nonneg_right ((need_le ..).trans (by exact_mod_cast choose_le_pow F _))
      (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have total : ∑ J ∈ fam, ∏ j, ∏ c ∈ J j, odds F (H (e j) c) ≤ Φ N := by
    rw [← prod_univ_sum _ fun j (Y : Finset (Fin n)) => ∏ c ∈ Y, odds F (H (e j) c)]
    refine le_trans (le_of_eq (prod_congr rfl fun j _ => ?_)) (all live.1 live.2)
    by_cases hj : j ∈ S h
    · rw [if_pos hj, if_pos hj, ← prod_one_add]
    · rw [if_neg hj, if_neg hj, sum_singleton, prod_empty]
  calc _ ≤ ∑ Δ ∈ cell H, ∑ x, ∑ J ∈ fam, ind (B h (full J) x) * G J x Δ :=
        sum_le_sum fun Δ hΔ => sum_le_sum fun x _ => ind_le
          (sum_nonneg fun J _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) fun ⟨_, t, J, h1, h2, h3⟩ => by
            let J' := fun j => J j \ s.known (e j)
            have hJ' : J' ∈ fam := Fintype.mem_piFinset.2 fun j => by
              by_cases hj : j ∈ S h
              · rw [if_pos hj]; exact mem_powerset.2 fun c hc => mem_compl.2 (mem_sdiff.1 hc).2
              · simp [J', hj, h2 j hj]
            have eJ : full J' = J := funext fun j => by
              by_cases hj : j ∈ S h
              · simp only [full, J', if_pos hj]
                exact sdiff_union_of_subset ((h1 j hj).2 ▸ ((fit Δ hΔ).play (τ x) t).2.1 _)
              · simp only [full, if_neg hj, h2 j hj]
            have hU := forall_place he (J := fun j => (J' j).filter fun c => F + 1 < (H (e j) c).card)
              (E := fun p Y => (Book.play F (τ x) Δ s t).fails p ≤ F ∧ Y ⊆ (Book.play F (τ x) Δ s t).known p) fun j hj => by
                have := h1 j (by_contra fun h => hj (by simp [J', h2 j h]))
                exact ⟨this.1, (filter_subset _ _).trans (sdiff_subset.trans this.2.le)⟩
            refine le_trans ?_ (single_le_sum (f := fun J => ind (B h (full J) x) * G J x Δ)
              (fun J _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) hJ')
            rw [eJ, ind_pos h3, one_mul]
            exact (ind_pos ⟨t, hU⟩).ge
    _ = ∑ J ∈ fam, ∑ x, ind (B h (full J) x) * ∑ Δ ∈ cell H, G J x Δ := by
        rw [sum_comm, sum_congr rfl fun x _ => sum_comm, sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ J ∈ fam, ε * ((cell H).card * ∏ j, ∏ c ∈ J j, odds F (H (e j) c)) := sum_le_sum fun J _ => by
        refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hit J x) (ind_nonneg _)).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hB h _) (mul_nonneg (Nat.cast_nonneg _)
          (prod_nonneg fun _ _ => prod_nonneg fun _ _ => odds_nonneg _ _))
    _ ≤ _ := by
        rw [← mul_sum, ← mul_sum, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left total ε0) (Nat.cast_nonneg _)

/-- After the fresh value shows, from any cell. -/
theorem after_shown {Fresh : Type} [Fintype Fresh] {ε a d : ℝ} (ha : 1 ≤ a) (hd : 0 ≤ d) (v : List (Shown n) → Fin V)
    (S : List (Shown n) → Finset (Fin f)) (pin : List (Shown n) → Fin f → Fin q)
    (B : List (Shown n) → (Fin f → Finset (Fin n)) → Fresh → Prop) (τ : Fresh → Plan V f q n b)
    (hB : ∀ h J, ∑ x, ind (B h J x) ≤ ε)
    (line : ∀ (E H : Fin n → Finset (Fin (2 ^ b))) (Y : Finset (Fin n)) (x : ℕ), x ≤ F →
      (∀ c, c ∈ Y ∨ (E c).card ≤ (H c).card + x) → ∏ c ∈ Yᶜ, (1 + odds F (H c)) ≤ a + d * gain E) :
    Held F (fun N => ε * (1 + ∑ u, (lift a d u N - 1))) fun (Δ : Digits V f q n b) s => ∑ x, ind (∃ t J,
      (∀ j ∈ S s.view, (Book.play F (τ x) Δ s t).fails (v s.view, j, pin s.view j) ≤ F ∧
        J j = (Book.play F (τ x) Δ s t).known (v s.view, j, pin s.view j)) ∧ (∀ j ∉ S s.view, J j = ∅) ∧ B s.view J x) := by
  intro s H N hS
  refine le_trans (sum_le_sum fun Δ _ => sum_le_sum fun x _ => ind_mono fun h => ⟨True.intro, h⟩)
    (after_shown_of (Φ := fun N => 1 + ∑ u, (lift a d u N - 1)) (fun _ => True) v S pin B τ hB (fun N N0 => ?_)
      (fun s H N hS _ live => ?_) s H N hS)
  · exact add_nonneg zero_le_one (sum_nonneg fun u _ => sub_nonneg.2 (one_le_lift ha hd u N0))
  refine le_lift ha hd (v s.view) (fun p => (hS p).1) (pin s.view) (fun j => ?_) fun j => ?_
  · split_ifs
    exacts [prod_nonneg fun _ _ => add_nonneg zero_le_one (odds_nonneg _ _), zero_le_one]
  · split_ifs with hj
    · obtain ⟨E, h1, -, h3⟩ := (hS _).2.2.1 (live j hj)
      exact (line E _ _ _ (live j hj) h3).trans (add_le_add_right (mul_le_mul_of_nonneg_left h1 hd) _)
    · exact ha.trans (le_add_of_nonneg_right (mul_nonneg hd (hS _).1))

theorem psi_le_theta (h : 2 * (2 * F + 1) < 2 ^ b) : psi n b F ≤ thetaLost n b F := by
  have h' : (2 * (2 * F + 1) : ℝ) < 2 ^ b := by exact_mod_cast h
  have F0 : (0 : ℝ) ≤ F := Nat.cast_nonneg F
  rw [← sum_families, thetaLost, ← Fin.prod_const n, prod_one_add, powerset_univ]
  refine sum_le_sum fun J _ => ?_
  rw [prod_const]
  refine (mul_le_mul_of_nonneg_left (show ((F + J.card).choose J.card : ℝ) ≤ (F + 1) ^ J.card from by
    exact_mod_cast choose_le_pow F _) (by positivity)).trans ?_
  rw [← mul_pow, one_div_mul_eq_div]
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)) _

theorem chance_mono' {α : Type} [Fintype α] {E E' : α → Prop} (h : ∀ x, E x → E' x) : chance E ≤ chance E' := by
  rw [chance_eq, chance_eq]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => ind_mono (h x)) (Nat.cast_nonneg _)

theorem lostLinksClaim : LostLinksClaim := by
  intro V f q n b F h Fresh _ ε σ t₀ v S pin B τ hB
  have hε : 0 ≤ ε := le_trans (by unfold chance; positivity) (hB [] fun _ => ∅)
  have hK := (two_le_base h).le
  have hθ : 1 ≤ thetaLost n b F := one_le_pow₀ (one_le_column h)
  rw [phiLost, hull_eq hK]
  generalize ⌊Real.logb (2 ^ b / (2 * F + 1)) (q : ℝ)⌋₊ = k
  by_cases low : thetaLost n b F * cut (2 ^ b / (2 * F + 1)) k < 1
  · refine (chance_mono' fun ω ⟨t, J, h1, h2⟩ => ⟨t, J, fun j hj => ⟨(h1 j hj).1, (h1 j hj).2.le⟩, h2⟩).trans
      ((lostRowsClaim V f q n b F Fresh ε σ t₀ v S pin B τ hB).trans (mul_le_mul_of_nonneg_right (factor_mono (pin []) fun hq => ?_) hε))
    have := one_le_psi n b F
    exact ⟨add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg q) (by linarith)), le_trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (psi_le_theta h) 1) (Nat.cast_nonneg q)) 1)
      (union_le_line hK k hθ (by exact_mod_cast hq) low)⟩
  have ha := not_lt.1 low
  have hd : 0 ≤ thetaLost n b F * slope (2 ^ b / (2 * F + 1)) k := mul_nonneg (by linarith) (slope_nonneg hK k)
  rw [mul_add, ← mul_assoc]
  set a := thetaLost n b F * cut (2 ^ b / (2 * F + 1)) k with ea
  set d := thetaLost n b F * slope (2 ^ b / (2 * F + 1)) k with ed
  have one : 1 ≤ (a + d * q) ^ f := one_le_pow₀ (ha.trans (le_add_of_nonneg_right (by positivity)))
  refine chance_le (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg V) (by linarith))) hε fun _ => ?_
  have ε0 : 0 ≤ ε * Fintype.card Fresh := by positivity
  have := (after_shown ha hd v S pin B τ (fun h J => sum_le_of_chance (hB h J)) fun E H Y x hx hE => by
    rw [ea, ed, mul_assoc, ← mul_add]; exact link_line h k hx hE).play σ (fun N N0 p => by
      choose α β β0 hαβ using fun u : Fin V => lift_affine' (zero_le_one.trans ha) hd u N0 p
      refine ⟨ε * Fintype.card Fresh * (1 + ∑ u, (α u - 1)), ε * Fintype.card Fresh * ∑ u, β u,
        mul_nonneg ε0 (sum_nonneg fun u _ => β0 u), fun N' hN' => ?_⟩
      simp only [hαβ _ N' hN', sum_sub_distrib, sum_add_distrib, ← sum_mul]
      ring) t₀ Book.start _ _ slots_start
  rw [← univ_eq_cell (all := inferInstance), card_univ] at this
  refine this.trans_eq ?_
  simp only [lift_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Glaze.Links

end
