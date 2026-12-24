import FiniteOracleProbability

/-! Sorted tree: mass bound, moment bound and the cap on valid completions per class. -/
open Finset BigOperators Function Real
namespace SortedDigestTree
open FiniteOracles
set_option linter.unusedSectionVars false

section Mass
variable {Zt Dg : Type} [DecidableEq Dg] (Ev : ℕ → Finset Zt) (dig kl kr : ℕ → Zt → Dg) (K : Finset Dg)

/-- digests reachable from the cap K through the valid evaluations Ev l made so far -/
def reach : ℕ → Finset Dg
  | 0 => K
  | l+1 => ((Ev l).filter fun z => dig l z ∈ reach l).image (kl l) ∪
      ((Ev l).filter fun z => dig l z ∈ reach l).image (kr l)
def edge (l : ℕ) : Finset Zt := (Ev l).filter fun z => dig l z ∈ reach Ev dig kl kr K l
/-- C_l -/
def coll (l : ℕ) : ℕ := (Ev l).card - ((Ev l).image (dig l)).card

lemma edge_le (l) : (edge Ev dig kl kr K l).card ≤ (reach Ev dig kl kr K l).card + coll Ev dig l := by
  set ρ := reach Ev dig kl kr K l
  have h1 := card_filter_add_card_filter_not (s := Ev l) fun z => dig l z ∈ ρ
  have h2 : (Ev l).image (dig l) ⊆ ρ ∪ ((Ev l).filter fun z => ¬ dig l z ∈ ρ).image (dig l) := by
    intro d hd
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hd
    by_cases h : dig l z ∈ ρ
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨hz, h⟩))
  have h3 := (card_le_card h2).trans ((card_union_le _ _).trans (add_le_add le_rfl card_image_le))
  change ((Ev l).filter fun z => dig l z ∈ ρ).card ≤ _
  unfold coll; omega

theorem reach_le (n0 : ℕ) (hK : K.card ≤ n0) (hn : 0 < n0) (l) : ((reach Ev dig kl kr K l).card : ℝ) ≤
    n0 * 2 ^ l * (1 + ∑ j ∈ range l, (coll Ev dig j : ℝ) / (n0 * 2 ^ j)) := by
  have n0' : (n0 : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  induction l with
  | zero => simp [reach]; exact_mod_cast hK
  | succ l ih =>
    have h : (reach Ev dig kl kr K (l+1)).card ≤
        (edge Ev dig kl kr K l).card + (edge Ev dig kl kr K l).card :=
      (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    have h' := edge_le Ev dig kl kr K l
    have : ((reach Ev dig kl kr K (l+1)).card : ℝ) ≤
      2 * ((reach Ev dig kl kr K l).card + coll Ev dig l) := by norm_cast; omega
    have e : (n0 : ℝ) * 2 ^ l * (coll Ev dig l / (n0 * 2 ^ l)) = coll Ev dig l := by field_simp
    rw [sum_range_succ, pow_succ]; linarith

/-- **Mass bound** (Lemma 2): for a cap of at most n0 digests, at most n0 2^d (1+Y) inputs at depth d
are openable, Y = Σ_{l≤d} C_l / (n0 2^l) -/
theorem mass (n0 : ℕ) (hK : K.card ≤ n0) (hn : 0 < n0) (d) : ((edge Ev dig kl kr K d).card : ℝ) ≤
    n0 * 2 ^ d * (1 + ∑ j ∈ range (d+1), (coll Ev dig j : ℝ) / (n0 * 2 ^ j)) := by
  have n0' : (n0 : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := reach_le Ev dig kl kr K n0 hK hn d
  have h' : ((edge Ev dig kl kr K d).card : ℝ) ≤ (reach Ev dig kl kr K d).card + coll Ev dig d := by
    exact_mod_cast edge_le Ev dig kl kr K d
  have e : (n0 : ℝ) * 2 ^ d * (coll Ev dig d / (n0 * 2 ^ d)) = coll Ev dig d := by field_simp
  rw [sum_range_succ]; linarith

/-- an accepted path ends in the counted set -/
theorem path_mem (d) (z : ℕ → Zt) (h0 : dig 0 (z 0) ∈ K) (hv : ∀ l ≤ d, z l ∈ Ev l)
    (hc : ∀ l < d, dig (l+1) (z (l+1)) = kl l (z l) ∨ dig (l+1) (z (l+1)) = kr l (z l)) :
    z d ∈ edge Ev dig kl kr K d := by
  induction d with
  | zero => exact mem_filter.2 ⟨hv 0 le_rfl, by simpa [reach] using h0⟩
  | succ d ih =>
    have := ih (fun l h => hv l (by omega)) fun l h => hc l (by omega)
    refine mem_filter.2 ⟨hv _ le_rfl, ?_⟩
    rcases hc d (by omega) with h | h <;> rw [h]
    · exact mem_union_left _ (mem_image_of_mem _ this)
    · exact mem_union_right _ (mem_image_of_mem _ this)
end Mass

section Moment
variable {L An Dg : Type} [Fintype L] [DecidableEq L] [Fintype An] [Nonempty An] [DecidableEq Dg]

/-- per class (salt, level): completions, distinct valid digests, collisions -/
abbrev St (L Dg : Type) := L → ℕ × Finset Dg × ℕ
def upd (c : ℕ × Finset Dg × ℕ) : Option Dg → ℕ × Finset Dg × ℕ
  | none => (c.1 + 1, c.2)
  | some d => (c.1 + 1, insert d c.2.1, c.2.2 + if d ∈ c.2.1 then 1 else 0)

/-- adaptive strategy: complete an evaluation in class l, or make a Fiat-Shamir query -/
inductive Str (L An : Type) : Type
  | stop : Str L An
  | ev (l : L) (k : An → Str L An) : Str L An
  | fs (bad : An → Prop) (k : An → Str L An) : Str L An

variable (dig : L → An → Option Dg) (w cost : L → ℝ) (η : ℝ) (fin : St L Dg → Prop)
/-- θY for caps: w l = θ / n_l, with n_l = n_0 2^j the node count at the level j of class l -/
def Y (s : St L Dg) : ℝ := ∑ l, w l * (s l).2.2

/-- budget r; an FS query flips with probability at most η e^(θY) -/
def OK : Str L An → St L Dg → ℝ → Prop
  | .stop, _, r => 0 ≤ r
  | .ev l k, s, r => ∀ a, OK (k a) (update s l (upd (s l) (dig l a))) (r - cost l)
  | .fs bad k, s, r => 𝔼 a, χ (bad a) ≤ η * exp (Y w s) ∧ ∀ a, OK (k a) s (r - 1)

/-- Theorem 1(b) meets OK: if S ≤ n(1+Y), as Lemma 2 gives, then η max(1, S/n)^θ ≤ η e^(θY). -/
theorem flip_of_mass {S n Y θ η : ℝ} (hS : S ≤ n * (1 + Y)) (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hY : 0 ≤ Y)
    (hn : 0 < n) : η * (max 1 (S / n)) ^ θ ≤ η * exp (θ * Y) := by
  refine mul_le_mul_of_nonneg_left ?_ hη
  have h1 : max 1 (S / n) ≤ exp Y := by
    refine max_le (one_le_exp hY) ?_
    rw [div_le_iff₀ hn]
    have := mul_le_mul_of_nonneg_left (add_one_le_exp Y) hn.le
    nlinarith
  calc (max 1 (S / n)) ^ θ ≤ exp Y ^ θ := rpow_le_rpow (zero_le_one.trans (le_max_left _ _)) h1 hθ
    _ = exp (θ * Y) := by rw [← exp_mul, mul_comm θ Y]

/-- Pr[some FS query flips, or the final state satisfies fin] -/
noncomputable def win : Str L An → St L Dg → ℝ
  | .stop, s => χ (fin s)
  | .ev l k, s => 𝔼 a, win (k a) (update s l (upd (s l) (dig l a)))
  | .fs bad k, s => 𝔼 a, (χ (bad a) + χ (¬ bad a) * win (k a) s)

lemma win_le_one (A : Str L An) : ∀ s, win dig fin A s ≤ 1 := by
  induction A with
  | stop => exact fun s => χ_le zero_le_one fun _ => le_rfl
  | ev l k ih => exact fun s => expect_le univ_nonempty fun a _ => ih _ _
  | fs bad k ih =>
    refine fun s => expect_le univ_nonempty fun a _ => ?_
    by_cases h : bad a
    · simp [χ, h]
    · simpa [χ, h] using ih a s

lemma OK_nonneg (hc : ∀ l, 0 < cost l) (A : Str L An) : ∀ s r, OK dig w cost η A s r → 0 ≤ r := by
  obtain ⟨a⟩ := ‹Nonempty An›
  induction A with
  | stop => exact fun _ _ h => h
  | ev l k ih => exact fun s r h => by linarith [ih _ _ _ (h a), hc l]
  | fs bad k ih => exact fun s r h => by linarith [ih _ _ _ (h.2 a)]

lemma sum_upd {β : Type} (f : L → β → ℝ) (s : L → β) (l : L) (x : β) :
    ∑ j, f j (update s l x j) = ∑ j, f j (s j) + (f l x - f l (s l)) := by
  rw [← sum_erase_add _ _ (mem_univ l), ← sum_erase_add univ (fun j => f j (s j)) (mem_univ l),
    update_self, sum_congr rfl fun j h => by rw [update_of_ne (mem_erase.1 h).1]]
  ring

lemma exp_χ (p : An → Prop) {θ q : ℝ} (h0 : 0 ≤ θ) (h : 𝔼 a, χ (p a) ≤ q) :
    𝔼 a, exp (θ * χ (p a)) ≤ exp (q * (exp θ - 1)) := by
  have e : ∀ a, exp (θ * χ (p a)) = χ (p a) * (exp θ - 1) + 1 := fun a => by
    by_cases h : p a <;> simp [χ, h]
  simp only [e, expect_add_distrib, ← expect_mul, Fintype.expect_const]
  refine le_trans ?_ (add_one_le_exp _)
  gcongr
  linarith [one_le_exp h0]

variable (pp ν : L → ℝ) (σ β v0 γ δ μ t : ℝ)
noncomputable def Ψ (s : St L Dg) : ℝ := ∑ l, exp (σ * ((s l).2.1.card - β * ν l * (s l).1 - v0))

lemma potential_bound (hc : ∀ l, 0 < cost l) (hw : ∀ l, 0 ≤ w l) (η0 : 0 ≤ η) (γ0 : 0 ≤ γ) (δ0 : 0 ≤ δ)
    (μ0 : 0 ≤ μ) (σ0 : 0 < σ) (hσ : exp σ - 1 ≤ σ * β)
    (hpp : ∀ l d, 𝔼 a, χ (dig l a = some d) ≤ pp l) (pp0 : ∀ l, 0 ≤ pp l)
    (hν : ∀ l, 𝔼 a, χ (dig l a ≠ none) ≤ ν l)
    (hM : ∀ l, pp l * (exp (w l) - 1) * (β * ν l) ≤ 2 * γ * cost l ^ 2)
    (hδ : ∀ l, pp l * (exp (w l) - 1) * v0 ≤ δ * cost l)
    (hfin : ∀ s, fin s → 1 ≤ μ * (exp (Y w s) - 1)) (A : Str L An) :
    ∀ s r u K, OK dig w cost η A s r → (∀ l, (s l).1 * cost l ≤ u) → 0 ≤ u → u + r ≤ t →
      (∀ x, u ≤ x → (r + u - x) * exp (γ * x ^ 2 + δ * x) ≤ K) →
      win dig fin A s ≤ exp (Y w s - (γ * u ^ 2 + δ * u)) * (η * K + μ * exp (γ * t ^ 2 + δ * t)) - μ
        + Ψ ν σ β v0 s := by
  have base : ∀ (s : St L Dg) r u K, 0 ≤ r → 0 ≤ u → u + r ≤ t →
      (∀ x, u ≤ x → (r + u - x) * exp (γ * x ^ 2 + δ * x) ≤ K) → 0 ≤ η * K ∧
      μ * (exp (Y w s) - 1) ≤
        exp (Y w s - (γ * u ^ 2 + δ * u)) * (η * K + μ * exp (γ * t ^ 2 + δ * t)) - μ := by
    intro s r u K hr hu ht hK
    have K0 : 0 ≤ η * K := mul_nonneg η0 (by simpa using hK (r + u) (by linarith))
    have : exp (Y w s) ≤ exp (Y w s - (γ * u ^ 2 + δ * u)) * exp (γ * t ^ 2 + δ * t) := by
      rw [← exp_add]
      have : γ * u ^ 2 + δ * u ≤ γ * t ^ 2 + δ * t := by gcongr <;> linarith
      exact exp_le_exp.2 (by linarith)
    have h1 := mul_le_mul_of_nonneg_left this μ0
    have h2 := mul_nonneg (exp_pos (Y w s - (γ * u ^ 2 + δ * u))).le K0
    exact ⟨K0, by linarith⟩
  have Y0 : ∀ s : St L Dg, 0 ≤ μ * (exp (Y w s) - 1) := fun s => mul_nonneg μ0 (sub_nonneg.2
    (one_le_exp (sum_nonneg fun l _ => mul_nonneg (hw l) (Nat.cast_nonneg _))))
  have Ψ0 : ∀ s : St L Dg, 0 ≤ Ψ ν σ β v0 s := fun s => sum_nonneg fun _ _ => (exp_pos _).le
  induction A with
  | stop =>
    intro s r u K h _ hu ht hK
    exact ((χ_le (Y0 s) (hfin s)).trans (base s r u K h hu ht hK).2).trans
      (le_add_of_nonneg_right (Ψ0 s))
  | fs bad k ih =>
    intro s r u K h hn hu ht hK
    obtain ⟨a0⟩ := ‹Nonempty An›
    have hK' : ∀ x, u ≤ x → (r - 1 + u - x) * exp (γ * x ^ 2 + δ * x) ≤
        K - exp (γ * u ^ 2 + δ * u) := fun x hx => by
      have : exp (γ * u ^ 2 + δ * u) ≤ exp (γ * x ^ 2 + δ * x) := by gcongr
      linarith [hK x hx]
    have b := (Y0 s).trans (base s _ u _ (OK_nonneg _ _ _ _ hc _ _ _ (h.2 a0)) hu (by linarith) hK').2
    have i := fun a => ih a s _ u _ (h.2 a) hn hu (by linarith) hK'
    unfold win
    rw [expect_add_distrib]
    refine (add_le_add h.1 (expect_le univ_nonempty fun a _ => ?_ :
      _ ≤ exp (Y w s - (γ * u ^ 2 + δ * u)) * (η * (K - exp (γ * u ^ 2 + δ * u)) +
        μ * exp (γ * t ^ 2 + δ * t)) - μ + Ψ ν σ β v0 s)).trans (le_of_eq ?_)
    · by_cases hb : ¬ bad a
      · rw [χ_pos hb, one_mul]; exact i a
      · rw [χ_neg hb, zero_mul]; linarith [Ψ0 s]
    · have : exp (Y w s) = exp (Y w s - (γ * u ^ 2 + δ * u)) * exp (γ * u ^ 2 + δ * u) := by
        rw [← exp_add]; ring_nf
      linear_combination η * this
  | ev l k ih =>
    intro s r u K h hn hu ht hK
    obtain ⟨K0, b⟩ := base s r u K (OK_nonneg _ _ _ _ hc _ _ _ h) hu ht hK
    have cl := hc l
    by_cases hg : β * ν l * (s l).1 + v0 ≤ (s l).2.1.card
    · have : 1 ≤ Ψ ν σ β v0 s := le_trans (one_le_exp (mul_nonneg σ0.le (by linarith)))
        (single_le_sum (f := fun l => exp (σ * ((s l).2.1.card - β * ν l * (s l).1 - v0)))
          (fun _ _ => (exp_pos _).le) (mem_univ l))
      linarith [win_le_one dig fin (.ev l k) s, Y0 s]
    have n1 : ∀ o, (upd (s l) o).1 = (s l).1 + 1 := fun o => by cases o <;> rfl
    have i := fun a => ih a _ _ (u + cost l) K (h a) (fun j => by
      by_cases e : j = l
      · subst e; rw [update_self, n1]; push_cast; linarith [hn j]
      · rw [update_of_ne e]; linarith [hn j]) (by linarith) (by linarith)
      fun x hx => by convert hK x (by linarith) using 2; ring
    refine (expect_le_expect fun a _ => i a).trans ?_
    simp only [expect_add_distrib, expect_sub_distrib, ← expect_mul, Fintype.expect_const]
    refine add_le_add (sub_le_sub_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) _) ?_
    · have e : ∀ a, exp (Y w (update s l (upd (s l) (dig l a))) - (γ * (u + cost l) ^ 2 + δ * (u + cost l)))
          = exp (Y w s - (γ * (u + cost l) ^ 2 + δ * (u + cost l))) *
            exp (w l * χ (∃ d ∈ (s l).2.1, dig l a = some d)) := fun a => by
        rw [← exp_add, Y, sum_upd fun j (c : ℕ × Finset Dg × ℕ) => w j * c.2.2]
        congr 1
        rcases dig l a with _ | d
        · simp [upd, χ, Y]
        · by_cases hd : d ∈ (s l).2.1 <;> simp [upd, χ, Y, hd]; ring
      have p : 𝔼 a, χ (∃ d ∈ (s l).2.1, dig l a = some d) ≤ (s l).2.1.card * pp l := by
        refine le_trans (expect_le_expect fun a _ => χ_le (a := ∑ d ∈ (s l).2.1, χ (dig l a = some d))
          (sum_nonneg fun _ _ => χ_nonneg _) fun ⟨d, h1, h2⟩ => (χ_pos h2).ge.trans
          (single_le_sum (f := fun d => χ (dig l a = some d)) (fun _ _ => χ_nonneg _) h1)) ?_
        rw [expect_sum_comm]
        simpa using sum_le_sum fun d (_ : d ∈ (s l).2.1) => hpp l d
      simp only [e, ← mul_expect]
      refine (mul_le_mul_of_nonneg_left (exp_χ _ (hw l) p) (exp_pos _).le).trans ?_
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have k0 : 0 ≤ pp l * (exp (w l) - 1) := mul_nonneg (pp0 l) (by linarith [one_le_exp (hw l)])
      have h1 := mul_le_mul_of_nonneg_left (not_le.1 hg).le k0
      have h2 := mul_le_mul_of_nonneg_right (hM l) (Nat.cast_nonneg (α := ℝ) (s l).1)
      have h3 := mul_le_mul_of_nonneg_left (hn l) (by positivity : 0 ≤ 2 * γ * cost l)
      have h4 : 0 ≤ γ * cost l ^ 2 := by positivity
      nlinarith [hδ l]
    · have e : ∀ a, Ψ ν σ β v0 (update s l (upd (s l) (dig l a))) ≤ Ψ ν σ β v0 s +
          (exp (σ * ((s l).2.1.card - β * ν l * ((s l).1 + 1) - v0)) * exp (σ * χ (dig l a ≠ none)) -
            exp (σ * ((s l).2.1.card - β * ν l * (s l).1 - v0))) := fun a => by
        rw [Ψ, sum_upd fun j (c : ℕ × Finset Dg × ℕ) => exp (σ * (c.2.1.card - β * ν j * c.1 - v0)),
          ← exp_add, ← mul_add, n1]
        refine add_le_add le_rfl (sub_le_sub_right (exp_le_exp.2
          (mul_le_mul_of_nonneg_left ?_ σ0.le)) _)
        rcases dig l a with _ | d
        · simp [upd, χ]
        · have : ((insert d (s l).2.1).card : ℝ) ≤ (s l).2.1.card + 1 := by
            exact_mod_cast card_insert_le _ _
          rw [χ_pos (by simp)]; simp only [upd]; push_cast; linarith
      refine (expect_le_expect fun a _ => e a).trans ?_
      simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
      refine add_le_of_nonpos_right (sub_nonpos.2
        ((mul_le_mul_of_nonneg_left (exp_χ _ σ0.le (hν l)) (exp_pos _).le).trans ?_))
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have ν0 : 0 ≤ ν l := le_trans (expect_nonneg fun _ _ => χ_nonneg _) (hν l)
      nlinarith [mul_le_mul_of_nonneg_left hσ ν0]

lemma one_sub_mul_exp_sq_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (1 - x) * exp (2.45 * x ^ 2) ≤ 1 := by
  have a : (0.882496 : ℝ) ≤ exp (-1 / 8) := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (exp_pos _).le ?_
    rw [← exp_nat_mul, show ((8 : ℕ) : ℝ) * (-1 / 8) = -1 by norm_num]
    exact le_trans (by norm_num) exp_neg_one_gt_d9.le
  have tg : ∀ j : ℕ, 1 - x ≤ 0.882496 ^ j * (1 + j / 8 - 2.45 * x ^ 2) →
      (1 - x) * exp (2.45 * x ^ 2) ≤ 1 := fun j h => by
    have e : exp (-1 / 8) ^ j * exp (j / 8 - 2.45 * x ^ 2) * exp (2.45 * x ^ 2) = 1 := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_eq_one_iff]; ring
    refine le_trans (mul_le_mul_of_nonneg_right (h.trans ?_) (exp_pos _).le) e.le
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (j / 8 - 2.45 * x ^ 2)])
      (by positivity)) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a j) (exp_pos _).le)
  have pc : ∀ {a b : ℝ}, a ≤ x → x ≤ b → 0 ≤ (x - a) * (b - x) := fun h h' =>
    mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')
  rcases le_total x 0.4 with p1 | p1
  · exact tg 0 (by have := pc h0 p1; norm_num; nlinarith)
  rcases le_total x 0.6 with p2 | p2
  · exact tg 7 (by have := pc p1 p2; norm_num; nlinarith)
  rcases le_total x 0.69 with p3 | p3
  · exact tg 9 (by have := pc p2 p3; norm_num; nlinarith)
  rcases le_total x 0.74 with p4 | p4
  · exact tg 10 (by have := pc p3 p4; norm_num; nlinarith)
  rcases le_total x 0.8 with p5 | p5
  · exact tg 11 (by have := pc p4 p5; norm_num; nlinarith)
  · exact tg 12 (by have := pc p5 h1; norm_num; nlinarith)

/-- **Moment bound.**  Intended instance: N = 2^128, t ≤ N queries, pp l = 2^-(b+k) for digests of k bits, where 2^-b bounds the chance that an evaluation is valid,
ν l = 2^-b, cost l = calls per completion, hM the moment condition, fin: θY ≥ y; the last term bounds the chance that a class exceeds the cap on valid completions. -/
theorem moment (N y : ℝ) (hc : ∀ l, 0 < cost l) (hw : ∀ l, 0 ≤ w l) (η0 : 0 ≤ η) (δ0 : 0 ≤ δ)
    (y0 : 0 < y) (σ0 : 0 < σ) (hσ : exp σ - 1 ≤ σ * β) (t0 : 0 < t) (tN : t ≤ N)
    (hpp : ∀ l d, 𝔼 a, χ (dig l a = some d) ≤ pp l) (pp0 : ∀ l, 0 ≤ pp l)
    (hν : ∀ l, 𝔼 a, χ (dig l a ≠ none) ≤ ν l) (γ0 : 0 ≤ γ) (hγ : η = 0 ∨ γ ≤ 2.45)
    (hM : ∀ l, pp l * (exp (w l) - 1) * (β * ν l) ≤ 2 * (γ / N ^ 2) * cost l ^ 2)
    (hδ : ∀ l, pp l * (exp (w l) - 1) * v0 ≤ δ * cost l) (A : Str L An)
    (hA : OK dig w cost η A (fun _ => (0, ∅, 0)) t) :
    win dig (fun s => y ≤ Y w s) A (fun _ => (0, ∅, 0)) ≤ η * t * exp (δ * t) +
      (exp (γ * (t / N) ^ 2 + δ * t) - 1) / (exp y - 1) + Fintype.card L * exp (-(σ * v0)) := by
  have ey : 0 < exp y - 1 := by linarith [add_one_le_exp y]
  have N0 : 0 < N := by linarith
  obtain ⟨K, hK, hK'⟩ : ∃ K, η * K = η * t * exp (δ * t) ∧
      ∀ x, 0 ≤ x → x ≤ t → (t - x) * exp (γ / N ^ 2 * x ^ 2 + δ * x) ≤ K := by
    rcases hγ with rfl | hγ
    · exact ⟨t * exp (γ / N ^ 2 * t ^ 2 + δ * t), by simp, fun x h1 h2 => by gcongr; linarith⟩
    refine ⟨t * exp (δ * t), by ring, fun x h1 h2 => ?_⟩
    have h := one_sub_mul_exp_sq_le_one (x := x / t) (by positivity) (div_le_one_of_le₀ h2 t0.le)
    have h3 : γ / N ^ 2 * x ^ 2 ≤ 2.45 * (x / t) ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]; gcongr
    have h4 : 0 ≤ t - x := by linarith
    calc _ ≤ (t - x) * exp (2.45 * (x / t) ^ 2 + δ * t) := by gcongr
      _ = t * exp (δ * t) * ((1 - x / t) * exp (2.45 * (x / t) ^ 2)) := by
        rw [exp_add]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h
  have := potential_bound dig w cost η (fun s => y ≤ Y w s) pp ν σ β v0 (γ / N ^ 2) δ (exp y - 1)⁻¹ t hc hw η0
    (by positivity) δ0 (by positivity) σ0 hσ hpp pp0 hν hM hδ (fun s h => by
      rw [le_inv_mul_iff₀ ey, mul_one]; gcongr) A _ t 0 K hA (by simp) le_rfl (by simp) fun x hx => by
      rw [add_zero]
      rcases le_total x t with h | h
      · exact hK' x hx h
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le)
          (by simpa using hK' t t0.le le_rfl)
  refine this.trans (le_of_eq ?_)
  have e : γ / N ^ 2 * t ^ 2 = γ * (t / N) ^ 2 := by ring
  simp [Y, Ψ, hK, e]
  ring

/-- σ = 2^-10, β = 1 + 2^-10 satisfy hσ -/
theorem sigma_ok : exp (1 / 1024) - 1 ≤ 1 / 1024 * (1 + 1 / 1024) := by
  have := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1 / 1024) (by rw [abs_of_pos] <;> norm_num))
  linarith [this.2]

/-- the counter kept by upd is C_l: valid evaluations minus distinct digests -/
theorem upd_inv {Zt : Type} [DecidableEq Zt] (E : Finset Zt) (f : Zt → Dg) (n : ℕ) {z} (hz : z ∉ E) :
    upd (n, E.image f, E.card - (E.image f).card) (some (f z)) =
      (n + 1, (insert z E).image f, (insert z E).card - ((insert z E).image f).card) := by
  have := card_image_le (s := E) (f := f)
  simp only [upd, image_insert, card_insert_of_notMem hz, Prod.mk.injEq, true_and]
  split_ifs with h
  · rw [insert_eq_of_mem h]; omega
  · rw [card_insert_of_notMem h]; omega

/-- A single flipping FS query wins with probability 1, and meets OK with budget 1 iff 1 ≤ η. -/
theorem win_flip : win dig fin (.fs (fun _ => True) fun _ => .stop) (fun _ => (0, ∅, 0)) = 1 ∧
    (OK dig w cost η (.fs (fun _ => True) fun _ => .stop) (fun _ => (0, ∅, 0)) 1 ↔ 1 ≤ η) := by
  have hY : Y w (fun _ : L => ((0:ℕ), (∅ : Finset Dg), (0:ℕ))) = 0 := by simp [Y]
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · simp only [win, χ_pos trivial, χ_neg (fun h : ¬True => h trivial), zero_mul, add_zero,
      Fintype.expect_const]
  · simp only [OK] at h
    obtain ⟨h1, -⟩ := h
    rw [χ_pos trivial, Fintype.expect_const, hY, exp_zero, mul_one] at h1
    exact h1
  · simp only [OK]
    refine ⟨?_, fun _ => by norm_num⟩
    rw [χ_pos trivial, Fintype.expect_const, hY, exp_zero, mul_one]
    exact h

/-- n challenge calls, each of which flips on the answers in bad -/
def calls (bad : An → Prop) : ℕ → Str L An
  | 0 => .stop
  | n + 1 => .fs bad fun _ => calls bad n

/-- n challenge calls that each flip with probability p ≤ η meet OK with budget n, and win with probability 1 - (1 - p)^n. -/
theorem win_calls (bad : An → Prop) (hp : 𝔼 a, χ (bad a) ≤ η) (n : ℕ) :
    OK dig w cost η (calls bad n) (fun _ => (0, ∅, 0)) n ∧
    win dig (fun _ => False) (calls bad n) (fun _ => (0, ∅, 0)) = 1 - (1 - 𝔼 a, χ (bad a)) ^ n := by
  have hY : Y w (fun _ : L => ((0:ℕ), (∅ : Finset Dg), (0:ℕ))) = 0 := by simp [Y]
  have hn : ∀ a, χ (¬ bad a) = 1 - χ (bad a) := fun a => by by_cases h : bad a <;> simp [χ, h]
  induction n with
  | zero => simp [calls, OK, win, χ]
  | succ n ih =>
    refine ⟨⟨by rwa [hY, exp_zero, mul_one], fun _ => by simpa using ih.1⟩, ?_⟩
    simp only [calls, win, ih.2, hn, expect_add_distrib, ← expect_mul, expect_sub_distrib, Fintype.expect_const]
    ring

/-- the same strategy with challenge calls that never flip -/
def calm : Str L An → Str L An
  | .stop => .stop
  | .ev l k => .ev l fun a => calm (k a)
  | .fs _ k => .fs (fun _ => False) fun a => calm (k a)

lemma win_nonneg (A : Str L An) : ∀ s, 0 ≤ win dig fin A s := by
  induction A with
  | stop => exact fun s => χ_nonneg _
  | ev l k ih => exact fun s => expect_nonneg fun a _ => ih _ _
  | fs bad k ih => exact fun s => expect_nonneg fun a _ => add_nonneg (χ_nonneg _) (mul_nonneg (χ_nonneg _) (ih _ _))

lemma OK_calm (A : Str L An) : ∀ s r, OK dig (fun _ => 0) cost η A s r → OK dig w cost 0 (calm A) s r := by
  induction A with
  | stop => exact fun _ _ h => h
  | ev l k ih => exact fun s r h a => ih _ _ _ (h a)
  | fs bad k ih => exact fun s r h => ⟨by simp [χ], fun a => ih _ _ _ (h.2 a)⟩

/-- The union bound over challenge calls that each flip with probability at most η. -/
lemma win_calm (hc : ∀ l, 0 ≤ cost l) (η0 : 0 ≤ η) (A : Str L An) :
    ∀ s r, OK dig (fun _ => 0) cost η A s r → win dig fin A s ≤ η * r + win dig fin (calm A) s := by
  induction A with
  | stop => exact fun s r h => le_add_of_nonneg_left (mul_nonneg η0 h)
  | ev l k ih =>
    intro s r h
    calc _ ≤ 𝔼 a, (η * r + win dig fin (calm (k a)) (update s l (upd (s l) (dig l a)))) :=
          expect_le_expect fun a _ => (ih a _ _ (h a)).trans (by nlinarith [mul_nonneg η0 (hc l)])
      _ = _ := by simp only [expect_add_distrib univ, Fintype.expect_const, calm, win]
  | fs bad k ih =>
    intro s r h
    have h1 : 𝔼 a, χ (bad a) ≤ η := by simpa [Y] using h.1
    calc _ ≤ 𝔼 a, (χ (bad a) + (η * (r - 1) + win dig fin (calm (k a)) s)) :=
          expect_le_expect fun a _ => add_le_add le_rfl <|
            (mul_le_of_le_one_left (win_nonneg dig fin _ _) (χ_le zero_le_one fun _ => le_rfl)).trans (ih a _ _ (h.2 a))
      _ ≤ _ := by
          simp only [expect_add_distrib univ, Fintype.expect_const, calm, win, χ_neg not_false, χ_pos not_false,
            zero_add, one_mul]
          linarith
end Moment

/-- A constant (broken) hash: two evaluations meet OK with budget 2c and reach Y ≥ w surely. -/
theorem win_two_evals {An Dg : Type} [Fintype An] [Nonempty An] [DecidableEq Dg] (d : Dg)
    (w c : ℝ) (hw : 0 < w) (hc : 0 ≤ c) :
    OK (fun (_ : Unit) (_ : An) => some d) (fun _ => w) (fun _ => c) 0
      (.ev () fun _ => .ev () fun _ => .stop) (fun _ => (0, ∅, 0)) (2 * c) ∧
    win (fun (_ : Unit) (_ : An) => some d) (fun s => w ≤ Y (fun _ => w) s)
      (.ev () fun _ => .ev () fun _ => .stop) (fun _ => (0, ∅, 0)) = 1 := by
  refine ⟨?_, ?_⟩
  · simp only [OK]
    intro _ _
    linarith
  · simp [win, Y, upd, χ_pos, Fintype.expect_const]

/-- The same two-evaluation strategy does not meet OK with a budget below 2c. -/
theorem budget_needed {An Dg : Type} [Fintype An] [Nonempty An] [DecidableEq Dg] (d : Dg)
    (w c r : ℝ) (hr : r < 2 * c) :
    ¬ OK (fun (_ : Unit) (_ : An) => some d) (fun _ => w) (fun _ => c) 0
      (.ev () fun _ => .ev () fun _ => .stop) (fun _ => (0, ∅, 0)) r := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty An›
  simp only [OK] at h
  have h2 := h a a
  linarith

/-- The level parameters give the moment conditions hM and hδ for c calls per completion,
2^-b validity and s-bit digests. -/
theorem params_ok {E X c : ℝ} {s b : ℕ} (hE : 0 ≤ E) (hX0 : 0 ≤ X) (hc : 1 ≤ c)
    (hcb : c * 2 ^ b ≤ (2:ℝ) ^ 60)
    (hX : 1.002 * E * 2 ^ 255 ≤ X * (c * 2 ^ b) ^ 2 * 2 ^ s) :
    ((2:ℝ) ^ (b + s))⁻¹ * E * ((1 + 1 / 1024) * ((2:ℝ) ^ b)⁻¹) ≤
      2 * (((1 + 1 / 1024) * X / 1.002) / (2 ^ 128) ^ 2) * c ^ 2 ∧
    ((2:ℝ) ^ (b + s))⁻¹ * E * 2 ^ 21 ≤ (X / 2 ^ 174) * c := by
  have h1002 : (1.002:ℝ) = 501 / 500 := by norm_num
  have e1 : ((2:ℝ) ^ 128) ^ 2 = 2 * ((2:ℝ) ^ 60 * 2 ^ 21 * 2 ^ 174) := by norm_num
  have e2 : (2:ℝ) ^ 255 = 2 ^ 60 * 2 ^ 21 * 2 ^ 174 := by norm_num
  rw [h1002, e2] at hX
  rw [h1002, e1, pow_add]
  have hP : (0:ℝ) < 2 ^ b := by positivity
  have hQ : (0:ℝ) < 2 ^ s := by positivity
  have hA : (0:ℝ) < 2 ^ 60 := by positivity
  have hB : (0:ℝ) < 2 ^ 21 := by positivity
  have hM : (0:ℝ) < 2 ^ 174 := by positivity
  generalize (2:ℝ) ^ b = P at hP hcb hX ⊢
  generalize (2:ℝ) ^ s = Q at hQ hX ⊢
  generalize (2:ℝ) ^ 60 = A at hA hcb hX ⊢
  generalize (2:ℝ) ^ 21 = B at hB hX ⊢
  generalize (2:ℝ) ^ 174 = M at hM hX ⊢
  constructor
  · have key : E / (P ^ 2 * Q) ≤ X * c ^ 2 / ((501 / 500) * (A * B * M)) := by
      rw [div_le_div_iff₀ (mul_pos (pow_pos hP 2) hQ)
        (mul_pos (by norm_num) (mul_pos (mul_pos hA hB) hM))]
      linarith [hX, show X * (c * P) ^ 2 * Q = X * c ^ 2 * (P ^ 2 * Q) by ring]
    calc (P * Q)⁻¹ * E * ((1 + 1 / 1024) * P⁻¹) = (1 + 1 / 1024) * (E / (P ^ 2 * Q)) := by ring
      _ ≤ (1 + 1 / 1024) * (X * c ^ 2 / ((501 / 500) * (A * B * M))) :=
        mul_le_mul_of_nonneg_left key (by norm_num)
      _ = _ := by ring
  · have key : E * B * M ≤ X * c * P * Q := by
      have h0 : 0 ≤ X * c * P * Q :=
        mul_nonneg (mul_nonneg (mul_nonneg hX0 (by linarith)) hP.le) hQ.le
      have h1 : X * (c * P) ^ 2 * Q ≤ X * c * P * Q * A := by
        have := mul_le_mul_of_nonneg_left hcb h0
        linarith [this, show X * (c * P) ^ 2 * Q = X * c * P * Q * (c * P) by ring]
      have h2 : 0 ≤ E * B * M := mul_nonneg (mul_nonneg hE hB.le) hM.le
      have h3 : E * B * M * A ≤ X * c * P * Q * A := by
        linarith [mul_nonneg h2 hA.le, show E * B * M * A = E * (A * B * M) by ring]
      exact le_of_mul_le_mul_right h3 hA
    rw [show (P * Q)⁻¹ * E * B = E * B / (P * Q) by ring, show X / M * c = X * c / M by ring,
      div_le_div_iff₀ (mul_pos hP hQ) hM]
    linarith [key]

/-- The tail of the moment bound is at most τ (e^X - 1), by convexity of exp. -/
theorem convex_tail {X τ : ℝ} (hX : 0 ≤ X) (ht0 : 0 < τ) (ht1 : τ ≤ 1) :
    exp ((1 + 1 / 1024) * X / 1.002 * τ ^ 2 + X / 2 ^ 174 * (τ * 2 ^ 128)) - 1 ≤ τ * (exp X - 1) := by
  have h : (1 + 1 / 1024) * X / 1.002 * τ ^ 2 + X / 2 ^ 174 * (τ * 2 ^ 128) ≤ τ * X := by
    rw [show (2:ℝ) ^ 174 = 2 ^ 46 * 2 ^ 128 by norm_num]
    have hN : (0:ℝ) < 2 ^ 128 := by positivity
    generalize (2:ℝ) ^ 128 = N at hN ⊢
    rw [show X / (2 ^ 46 * N) * (τ * N) = X * τ * N / (2 ^ 46 * N) by ring,
      mul_div_mul_right _ _ hN.ne', show (1.002:ℝ) = 501 / 500 by norm_num,
      show (2:ℝ) ^ 46 = 70368744177664 by norm_num]
    have hXt : 0 ≤ X * τ := mul_nonneg hX ht0.le
    have hsq : X * τ ^ 2 ≤ X * τ := by nlinarith [mul_nonneg hXt (by linarith : (0:ℝ) ≤ 1 - τ)]
    linarith
  have hc := convexOn_exp.2 (Set.mem_univ X) (Set.mem_univ 0) ht0.le (by linarith : (0:ℝ) ≤ 1 - τ)
    (by ring : τ + (1 - τ) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hc
  linarith [exp_le_exp.2 h, hc]

/-- **Moment bound in the page's parameters** (Lemma 3 with t = τ 2^128 calls): the chance of a
flip or of θY ≥ y is at most (1+2^-44) η t + τ (e^X - 1)/(e^y - 1) + 2^-2000. -/
theorem moment_page {L An Dg : Type} [Fintype L] [DecidableEq L] [Fintype An] [Nonempty An]
    [DecidableEq Dg] (dig : L → An → Option Dg) (w cost : L → ℝ) (η X y τ : ℝ) (sig b : L → ℕ)
    (hL : Fintype.card L ≤ 2 ^ 600) (hc1 : ∀ l, 1 ≤ cost l)
    (hcb : ∀ l, cost l * 2 ^ (b l) ≤ (2:ℝ) ^ 60) (hw : ∀ l, 0 ≤ w l) (hX0 : 0 ≤ X)
    (hX : ∀ l, 1.002 * (exp (w l) - 1) * 2 ^ 255 ≤ X * (cost l * 2 ^ (b l)) ^ 2 * 2 ^ (sig l))
    (hpp : ∀ l d, 𝔼 a, χ (dig l a = some d) ≤ ((2:ℝ) ^ (b l + sig l))⁻¹)
    (hν : ∀ l, 𝔼 a, χ (dig l a ≠ none) ≤ ((2:ℝ) ^ (b l))⁻¹)
    (η0 : 0 ≤ η) (hηX : η = 0 ∨ X ≤ 2.45) (y0 : 0 < y) (τ0 : 0 < τ) (τ1 : τ ≤ 1)
    (A : Str L An) (hA : OK dig w cost η A (fun _ => (0, ∅, 0)) (τ * 2 ^ 128)) :
    win dig (fun s => y ≤ Y w s) A (fun _ => (0, ∅, 0)) ≤
      (1 + 1 / 2 ^ 44) * η * (τ * 2 ^ 128) + τ * (exp X - 1) / (exp y - 1) + 1 / 2 ^ 2000 := by
  have hL' : (Fintype.card L : ℝ) ≤ ((2 ^ 600 : ℕ) : ℝ) := Nat.cast_le.2 hL
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hL'
  clear hL
  have ey : 0 < exp y - 1 := by linarith [add_one_le_exp y]
  have M := moment (dig := dig) (w := w) (cost := cost) (η := η)
    (pp := fun l => ((2:ℝ) ^ (b l + sig l))⁻¹) (ν := fun l => ((2:ℝ) ^ (b l))⁻¹)
    (σ := 1 / 1024) (β := 1 + 1 / 1024) (v0 := 2 ^ 21) (γ := (1 + 1 / 1024) * X / 1.002)
    (δ := X / 2 ^ 174) (t := τ * 2 ^ 128) (N := 2 ^ 128) (y := y)
    (hc := fun l => by linarith [hc1 l]) (hw := hw) (η0 := η0)
    (δ0 := div_nonneg hX0 (by positivity)) (y0 := y0) (σ0 := by norm_num) (hσ := sigma_ok)
    (t0 := mul_pos τ0 (by positivity)) (tN := mul_le_of_le_one_left (by positivity) τ1)
    (hpp := hpp) (pp0 := fun l => by positivity) (hν := hν)
    (γ0 := div_nonneg (mul_nonneg (by norm_num) hX0) (by norm_num))
    (hγ := hηX.imp id fun h => by rw [div_le_iff₀ (by norm_num)]; linarith)
    (hM := fun l => (params_ok (by linarith [one_le_exp (hw l)]) hX0 (hc1 l) (hcb l) (hX l)).1)
    (hδ := fun l => (params_ok (by linarith [one_le_exp (hw l)]) hX0 (hc1 l) (hcb l) (hX l)).2)
    (A := A) (hA := hA)
  rw [mul_div_cancel_right₀ τ (by norm_num : (2:ℝ) ^ 128 ≠ 0)] at M
  have T2 := (div_le_div_iff_of_pos_right ey).2 (convex_tail hX0 τ0 τ1)
  have T1 : η * (τ * 2 ^ 128) * exp (X / 2 ^ 174 * (τ * 2 ^ 128)) ≤
      (1 + 1 / 2 ^ 44) * η * (τ * 2 ^ 128) := by
    rcases hηX with h | h
    · rw [h]; simp
    · have hx0 : 0 ≤ X / 2 ^ 174 * (τ * 2 ^ 128) :=
        mul_nonneg (div_nonneg hX0 (by positivity)) (mul_pos τ0 (by positivity)).le
      have hx1 : X / 2 ^ 174 * (τ * 2 ^ 128) ≤ 2.45 / 2 ^ 46 := by
        rw [show X / 2 ^ 174 * (τ * 2 ^ 128) = X * τ / 2 ^ 46 by ring]
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left τ1 hX0]
      generalize X / 2 ^ 174 * (τ * 2 ^ 128) = x at hx0 hx1 ⊢
      have hb := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := x)
        (by rw [abs_of_nonneg hx0]; linarith))).2
      have hex : exp x ≤ 1 + 1 / 2 ^ 44 := by
        nlinarith [mul_le_mul hx1 hx1 hx0 (by norm_num : (0:ℝ) ≤ 2.45 / 2 ^ 46)]
      have ht : 0 ≤ η * (τ * 2 ^ 128) := mul_nonneg η0 (mul_pos τ0 (by positivity)).le
      nlinarith [mul_le_mul_of_nonneg_left hex ht]
  have e1 : (2.7:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have hE : exp (-(1 / 1024 * (2:ℝ) ^ 21)) ≤ 1 / 2 ^ 2600 := by
    rw [show -(1 / 1024 * (2:ℝ) ^ 21) = -2048 by norm_num, exp_neg, one_div,
      inv_le_inv₀ (exp_pos _) (by positivity)]
    calc (2:ℝ) ^ 2600 ≤ 2 ^ 2800 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (2 ^ 14) ^ 200 := by rw [← pow_mul]
      _ ≤ ((2.7:ℝ) ^ 10) ^ 200 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 2.7 ^ 2000 := by rw [← pow_mul]
      _ ≤ 2.7 ^ 2048 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ exp 1 ^ 2048 := pow_le_pow_left₀ (by norm_num) e1 _
      _ = exp 2048 := by rw [← exp_nat_mul]; norm_num
  have T3 : (Fintype.card L : ℝ) * exp (-(1 / 1024 * (2:ℝ) ^ 21)) ≤ 1 / 2 ^ 2000 :=
    calc (Fintype.card L : ℝ) * exp (-(1 / 1024 * (2:ℝ) ^ 21)) ≤ 2 ^ 600 * (1 / 2 ^ 2600) :=
          mul_le_mul hL' hE (exp_pos _).le (by positivity)
      _ = 1 / 2 ^ 2000 := by
        rw [show (2:ℝ) ^ 2600 = 2 ^ 600 * 2 ^ 2000 by rw [← pow_add], one_div, one_div, mul_inv,
          ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 600 (two_ne_zero : (2:ℝ) ≠ 0)), one_mul]
  linarith [M, T1, T2, T3]

/-- **The first two terms of Theorem 1(a)**, for any X: each challenge call flips with probability at most η, whatever the mass. -/
theorem moment_page_flat {L An Dg : Type} [Fintype L] [DecidableEq L] [Fintype An] [Nonempty An]
    [DecidableEq Dg] (dig : L → An → Option Dg) (w cost : L → ℝ) (η X y τ : ℝ) (sig b : L → ℕ)
    (hL : Fintype.card L ≤ 2 ^ 600) (hc1 : ∀ l, 1 ≤ cost l)
    (hcb : ∀ l, cost l * 2 ^ (b l) ≤ (2:ℝ) ^ 60) (hw : ∀ l, 0 ≤ w l) (hX0 : 0 ≤ X)
    (hX : ∀ l, 1.002 * (exp (w l) - 1) * 2 ^ 255 ≤ X * (cost l * 2 ^ (b l)) ^ 2 * 2 ^ (sig l))
    (hpp : ∀ l d, 𝔼 a, χ (dig l a = some d) ≤ ((2:ℝ) ^ (b l + sig l))⁻¹)
    (hν : ∀ l, 𝔼 a, χ (dig l a ≠ none) ≤ ((2:ℝ) ^ (b l))⁻¹)
    (η0 : 0 ≤ η) (y0 : 0 < y) (τ0 : 0 < τ) (τ1 : τ ≤ 1)
    (A : Str L An) (hA : OK dig (fun _ => 0) cost η A (fun _ => (0, ∅, 0)) (τ * 2 ^ 128)) :
    win dig (fun s => y ≤ Y w s) A (fun _ => (0, ∅, 0)) ≤
      η * (τ * 2 ^ 128) + τ * (exp X - 1) / (exp y - 1) + 1 / 2 ^ 2000 := by
  have M := moment_page dig w cost 0 X y τ sig b hL hc1 hcb hw hX0 hX hpp hν le_rfl (.inl rfl) y0 τ0 τ1
    (calm A) (OK_calm dig w cost η A _ _ hA)
  rw [mul_zero, zero_mul, zero_add] at M
  rw [add_assoc]
  exact (win_calm dig cost η _ (fun l => zero_le_one.trans (hc1 l)) η0 A _ _ hA).trans (add_le_add le_rfl M)

/-- Among a < N ≤ 2^k m, at most m have a % 2^k = r. -/
theorem card_mod_le (k m r N : ℕ) (hN : N ≤ 2 ^ k * m) :
    ((range N).filter (fun a => a % 2 ^ k = r)).card ≤ m := by
  calc _ ≤ (range m).card := card_le_card_of_injOn (fun a => a / 2 ^ k) ?_ ?_
    _ = m := card_range m
  · intro a ha
    simp only [coe_filter, mem_coe, mem_filter, mem_range, Set.mem_setOf_eq] at ha ⊢
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2
      (lt_of_lt_of_le ha.1 (hN.trans_eq (mul_comm _ _)))
  · intro a ha b hb hab
    simp only [coe_filter, mem_coe, mem_filter, mem_range, Set.mem_setOf_eq] at ha hb
    have hab' : a / 2 ^ k = b / 2 ^ k := hab
    calc a = 2 ^ k * (a / 2 ^ k) + a % 2 ^ k := (Nat.div_add_mod a _).symm
      _ = 2 ^ k * (b / 2 ^ k) + b % 2 ^ k := by rw [hab', ha.2, hb.2]
      _ = b := Nat.div_add_mod b _

/-- The same count on Fin N, for any predicate forcing a % 2^k = r. -/
theorem card_fin_mod_le (k m r N : ℕ) (hN : N ≤ 2 ^ k * m) (P : Fin N → Prop) [DecidablePred P]
    (hP : ∀ a, P a → (a : ℕ) % 2 ^ k = r) : (univ.filter P).card ≤ m := by
  calc (univ.filter P).card ≤ ((range N).filter (fun a => a % 2 ^ k = r)).card :=
        card_le_card_of_injOn (fun a => (a : ℕ)) (fun a ha => by
          simp only [coe_filter, mem_coe, mem_filter, mem_univ, true_and, mem_range,
            Set.mem_setOf_eq] at ha ⊢
          exact ⟨a.isLt, hP a ha⟩) (fun a _ b _ h => Fin.ext h)
    _ ≤ m := card_mod_le k m r N hN

lemma expect_χ_le_card {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (c : ℝ)
    (h : ((univ.filter P).card : ℝ) ≤ c) : 𝔼 a, χ (P a) ≤ c / N := by
  have e : ∀ a, χ (P a) = if P a then (1:ℝ) else 0 := fun a => by
    by_cases h : P a
    · rw [χ_pos h, if_pos h]
    · rw [χ_neg h, if_neg h]
  simp only [e]
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ, Fintype.card_fin]
  gcongr

/-- Concrete hash model: valid iff the low b bits vanish; the digest is the next s bits. -/
def digOf (s b : ℕ) (a : Fin (2 ^ 256)) : Option ℕ :=
  if (a : ℕ) % 2 ^ b = 0 then some ((a : ℕ) / 2 ^ b % 2 ^ s) else none

lemma digOf_some_mod {s b d : ℕ} {a : Fin (2 ^ 256)} (h : digOf s b a = some d) :
    (a : ℕ) % 2 ^ (b + s) = 2 ^ b * d := by
  unfold digOf at h
  by_cases h0 : (a : ℕ) % 2 ^ b = 0
  · rw [if_pos h0, Option.some.injEq] at h
    rw [← h, pow_add, Nat.mod_mul, h0, zero_add]
  · rw [if_neg h0] at h; cases h

lemma digOf_valid_mod {s b : ℕ} {a : Fin (2 ^ 256)} (h : digOf s b a ≠ none) :
    (a : ℕ) % 2 ^ b = 0 := by
  by_contra h0
  exact h (by unfold digOf; rw [if_neg h0])

/-- Each digest value has probability at most 2^-(b+s). -/
theorem digOf_some (s b d : ℕ) (hsb : s + b ≤ 256) :
    𝔼 a, χ (digOf s b a = some d) ≤ ((2:ℝ) ^ (b + s))⁻¹ := by
  have hc := card_fin_mod_le (b + s) (2 ^ (256 - (b + s))) (2 ^ b * d) (2 ^ 256)
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
    (fun a => digOf s b a = some d) (fun a h => digOf_some_mod h)
  refine (expect_χ_le_card _ ((2:ℝ) ^ (256 - (b + s))) (by exact_mod_cast hc)).trans (le_of_eq ?_)
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2:ℝ) ^ 256 = 2 ^ (256 - (b + s)) * 2 ^ (b + s) by
    rw [← pow_add, Nat.sub_add_cancel (by omega : b + s ≤ 256)]]
  rw [div_mul_cancel_left₀ (by positivity)]

/-- An input is valid with probability at most 2^-b. -/
theorem digOf_valid (s b : ℕ) (hsb : s + b ≤ 256) :
    𝔼 a, χ (digOf s b a ≠ none) ≤ ((2:ℝ) ^ b)⁻¹ := by
  have hc := card_fin_mod_le b (2 ^ (256 - b)) 0 (2 ^ 256)
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
    (fun a => digOf s b a ≠ none) (fun a h => digOf_valid_mod h)
  refine (expect_χ_le_card _ ((2:ℝ) ^ (256 - b)) (by exact_mod_cast hc)).trans (le_of_eq ?_)
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [show (2:ℝ) ^ 256 = 2 ^ (256 - b) * 2 ^ b by
    rw [← pow_add, Nat.sub_add_cancel (by omega : b ≤ 256)]]
  rw [div_mul_cancel_left₀ (by positivity)]
/-- Taylor bound: for 0 ≤ x ≤ 1, exp x is at most its degree-9 Taylor sum plus x^10/3000000. -/
theorem exp_le_taylor {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    exp x ≤ ∑ i ∈ range 10, x ^ i / (Nat.factorial i : ℝ) + x ^ 10 / 3000000 := by
  have h := Real.exp_bound (x := x) (n := 10) (by rw [abs_of_nonneg h0]; exact h1) (by norm_num)
  rw [abs_of_nonneg h0] at h
  have h2 := (abs_le.1 h).2
  have h3 : (((Nat.succ 10 : ℕ) : ℝ) / ((Nat.factorial 10 : ℕ) * ((10 : ℕ) : ℝ))) ≤ 1 / 3000000 := by
    norm_num [Nat.factorial, Nat.succ_eq_add_one]
  have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg h0 10)
  linarith

lemma X_small {x E : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h : 1.002 * (∑ i ∈ range 10, x ^ i / (Nat.factorial i : ℝ) + x ^ 10 / 3000000 - 1) * 2 ^ 255 ≤ E) :
    1.002 * (exp x - 1) * 2 ^ 255 ≤ E := by
  have := exp_le_taylor h0 h1
  linarith

lemma X_large {x E : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 4)
    (h : 1.002 * ((∑ i ∈ range 10, (x / 4) ^ i / (Nat.factorial i : ℝ) + (x / 4) ^ 10 / 3000000) ^ 4 - 1)
      * 2 ^ 255 ≤ E) :
    1.002 * (exp x - 1) * 2 ^ 255 ≤ E := by
  have e : exp x = exp (x / 4) ^ 4 := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hT := exp_le_taylor (x := x / 4) (by positivity) (by linarith)
  have hp := pow_le_pow_left₀ (exp_pos _).le hT 4
  rw [e]; linarith

/-- First row of the page's table: (digest bits σ, calls per completion c, grinding bits b) for levels 0..22. -/
def row1 : Fin 23 → ℕ × ℕ × ℕ :=
  ![(227, 30493, 0), (224, 32682, 0), (213, 24913, 5), (213, 31124, 4), (214, 29344, 3),
    (219, 28514, 0), (218, 28113, 0), (217, 27917, 0), (216, 27819, 0), (216, 19637, 0),
    (217, 9810, 0), (218, 4903, 0), (219, 2451, 0), (219, 1733, 0), (221, 613, 0),
    (222, 307, 0), (222, 217, 0), (224, 77, 0), (225, 39, 0), (226, 20, 0),
    (227, 10, 0), (228, 5, 0), (232, 1, 0)]

/-- The first row, with θ = 25 and n_j = 7·2^j, meets the X condition of moment_page with X = 10.01. -/
theorem row1_X : ∀ j : Fin 23, 1.002 * (exp (25 / (7 * 2 ^ (j : ℕ))) - 1) * 2 ^ 255 ≤
    10.01 * (((row1 j).2.1 : ℝ) * 2 ^ (row1 j).2.2) ^ 2 * 2 ^ (row1 j).1 := by
  intro j
  fin_cases j
  · refine X_large ?_ ?_ ?_ <;> norm_num [row1, Finset.sum_range_succ, Nat.factorial]
  · refine X_large ?_ ?_ ?_ <;> norm_num [row1, Finset.sum_range_succ, Nat.factorial]
  all_goals refine X_small ?_ ?_ ?_ <;> norm_num [row1, Finset.sum_range_succ, Nat.factorial]
/-- The same widths meet it with X = 2.45 at θ = 6. -/
theorem row1_X_six : ∀ j : Fin 23, 1.002 * (exp (6 / (7 * 2 ^ (j : ℕ))) - 1) * 2 ^ 255 ≤
    2.45 * (((row1 j).2.1 : ℝ) * 2 ^ (row1 j).2.2) ^ 2 * 2 ^ (row1 j).1 := by
  intro j
  fin_cases j
  all_goals refine X_small ?_ ?_ ?_ <;> norm_num [row1, Finset.sum_range_succ, Nat.factorial]

/-- Classes of the first row: a salt and a level. -/
abbrev Cl := Fin (2 ^ 256) × Fin 23
def dig1 (l : Cl) := digOf (row1 l.2).1 (row1 l.2).2.2
noncomputable def cost1 (l : Cl) : ℝ := (row1 l.2).2.1
noncomputable def w1 (θ : ℝ) (l : Cl) : ℝ := θ / (7 * 2 ^ (l.2 : ℕ))
lemma row1_bits (l : Cl) : (row1 l.2).1 + (row1 l.2).2.2 ≤ 256 := by
  obtain ⟨_, j⟩ := l; fin_cases j <;> norm_num [row1]
lemma row1_one (l : Cl) : 1 ≤ cost1 l := by
  obtain ⟨_, j⟩ := l; fin_cases j <;> norm_num [row1, cost1]
lemma row1_work (l : Cl) : cost1 l * 2 ^ (row1 l.2).2.2 ≤ (2:ℝ) ^ 60 := by
  obtain ⟨_, j⟩ := l; fin_cases j <;> norm_num [row1, cost1]
lemma row1_card : Fintype.card Cl ≤ 2 ^ 600 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  calc 2 ^ 256 * 23 ≤ 2 ^ 256 * 2 ^ 344 :=
        Nat.mul_le_mul_left _ ((by norm_num : 23 ≤ 2 ^ 5).trans
          (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
    _ = 2 ^ 600 := (pow_add 2 256 344).symm
/-- η* = 2^-128.2 -/
lemma eta_star : (2:ℝ) ^ (-128.2 : ℝ) * 2 ^ 128 ≤ 0.871 := by
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
  rw [← rpow_natCast (2:ℝ) 128, ← rpow_add two_pos, ← rpow_natCast _ 5, ← rpow_mul zero_le_two,
    show ((-128.2 : ℝ) + (128:ℕ)) * (5:ℕ) = -1 by norm_num, rpow_neg_one]
  norm_num

/-- First row under part (a), with θ = 25 and Y0 = 1/2: the chance that a call flips or θY reaches 12.5
is at most η t + 0.085 τ + 2^-2000. -/
theorem row1_part_a (η τ : ℝ) (η0 : 0 ≤ η) (τ0 : 0 < τ) (τ1 : τ ≤ 1) (A : Str Cl (Fin (2 ^ 256)))
    (hA : OK dig1 (fun _ => 0) cost1 η A (fun _ => (0, ∅, 0)) (τ * 2 ^ 128)) :
    win dig1 (fun s => 12.5 ≤ Y (w1 25) s) A (fun _ => (0, ∅, 0)) ≤ η * (τ * 2 ^ 128) + 0.085 * τ + 1 / 2 ^ 2000 := by
  have e1 : (2.718:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have e2 : (1.275:ℝ) ≤ exp 0.245 := by linarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.245)]
  have a1 := mul_le_mul e1 e1 (by norm_num) (exp_pos 1).le
  have a2 := mul_le_mul e2 e2 (by norm_num) (exp_pos 0.245).le
  have a3 := mul_le_mul a1 a2 (by norm_num) (by positivity)
  have eF : exp 2.49 = exp 1 * exp 1 * (exp 0.245 * exp 0.245) := by
    rw [← exp_add, ← exp_add, ← exp_add]; norm_num
  have hF : (11.8:ℝ) ≤ exp 2.49 := by rw [eF]; linarith
  have hE : exp 12.5 = exp 10.01 * exp 2.49 := by rw [← exp_add]; norm_num
  have hE1 : 1 ≤ exp 10.01 := one_le_exp (by norm_num)
  have hG : 0 < exp 12.5 - 1 := by linarith [add_one_le_exp (12.5:ℝ)]
  have hr : τ * (exp 10.01 - 1) / (exp 12.5 - 1) ≤ 0.085 * τ := by
    rw [div_le_iff₀ hG, hE]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hF (by linarith : (0:ℝ) ≤ exp 10.01)) τ0.le
    have h2 := mul_nonneg τ0.le (le_trans zero_le_one hE1)
    linarith [h1, h2]
  have M := moment_page_flat dig1 (w1 25) cost1 _ 10.01 12.5 τ
    (fun l => (row1 l.2).1) (fun l => (row1 l.2).2.2) row1_card row1_one row1_work
    (fun l => by unfold w1; positivity) (by norm_num)
    (fun l => row1_X l.2) (fun l d => digOf_some _ _ d (row1_bits l)) (fun l => digOf_valid _ _ (row1_bits l))
    η0 (by norm_num) τ0 τ1 A hA
  exact M.trans (add_le_add (add_le_add le_rfl hr) le_rfl)

/-- At η* = 2^-128.2 the first term is at most 0.871 τ. -/
theorem row1_two_terms (τ : ℝ) (τ0 : 0 < τ) (τ1 : τ ≤ 1) (A : Str Cl (Fin (2 ^ 256)))
    (hA : OK dig1 (fun _ => 0) cost1 (2 ^ (-128.2 : ℝ)) A (fun _ => (0, ∅, 0)) (τ * 2 ^ 128)) :
    win dig1 (fun s => 12.5 ≤ Y (w1 25) s) A (fun _ => (0, ∅, 0)) ≤ 0.871 * τ + 0.085 * τ + 1 / 2 ^ 2000 := by
  refine (row1_part_a _ τ (by positivity) τ0 τ1 A hA).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [mul_left_comm, mul_comm τ]
  exact mul_le_mul_of_nonneg_right eta_star τ0.le

/-- The widths of the first row under part (b), with any η, θ = 6 and θ Y0 = 10.5. -/
theorem row1_part_b (η τ : ℝ) (η0 : 0 ≤ η) (τ0 : 0 < τ) (τ1 : τ ≤ 1) (A : Str Cl (Fin (2 ^ 256)))
    (hA : OK dig1 (w1 6) cost1 η A (fun _ => (0, ∅, 0)) (τ * 2 ^ 128)) :
    win dig1 (fun s => 10.5 ≤ Y (w1 6) s) A (fun _ => (0, ∅, 0)) ≤
      (1 + 1 / 2 ^ 44) * η * (τ * 2 ^ 128) + τ / 2 ^ 11 + 1 / 2 ^ 2000 := by
  have M := moment_page dig1 (w1 6) cost1 η 2.45 10.5 τ
    (fun l => (row1 l.2).1) (fun l => (row1 l.2).2.2) row1_card row1_one row1_work
    (fun l => by unfold w1; positivity) (by norm_num)
    (fun l => row1_X_six l.2) (fun l d => digOf_some _ _ d (row1_bits l)) (fun l => digOf_valid _ _ (row1_bits l))
    η0 (Or.inr le_rfl) (by norm_num) τ0 τ1 A hA
  refine M.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  have e1 : (2.718:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have e8 : (2048:ℝ) ≤ exp 8.05 :=
    calc (2048:ℝ) ≤ 2.718 ^ 8 := by norm_num
      _ ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) e1 _
      _ = exp 8 := by rw [← exp_nat_mul]; norm_num
      _ ≤ exp 8.05 := exp_le_exp.2 (by norm_num)
  have hE : exp 10.5 = exp 2.45 * exp 8.05 := by rw [← exp_add]; norm_num
  have h1 : 1 ≤ exp 2.45 := one_le_exp (by norm_num)
  have hG : 0 < exp 10.5 - 1 := by linarith [add_one_le_exp (10.5:ℝ)]
  rw [div_le_div_iff₀ hG (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ τ0.le
  rw [hE]
  nlinarith [mul_le_mul_of_nonneg_left e8 (zero_le_one.trans h1)]
end SortedDigestTree
#print axioms SortedDigestTree.row1_part_a
#print axioms SortedDigestTree.row1_two_terms
#print axioms SortedDigestTree.row1_part_b
#print axioms SortedDigestTree.moment_page_flat
#print axioms SortedDigestTree.win_calls
#print axioms SortedDigestTree.win_flip
#print axioms SortedDigestTree.win_two_evals
#print axioms SortedDigestTree.budget_needed
#print axioms SortedDigestTree.exp_le_taylor
#print axioms SortedDigestTree.row1_X
#print axioms SortedDigestTree.mass
#print axioms SortedDigestTree.path_mem
#print axioms SortedDigestTree.moment
#print axioms SortedDigestTree.sigma_ok
#print axioms SortedDigestTree.upd_inv
#print axioms SortedDigestTree.flip_of_mass
#print axioms SortedDigestTree.params_ok
#print axioms SortedDigestTree.convex_tail
#print axioms SortedDigestTree.moment_page
#print axioms SortedDigestTree.card_mod_le
#print axioms SortedDigestTree.card_fin_mod_le
#print axioms SortedDigestTree.digOf_some
#print axioms SortedDigestTree.digOf_valid
