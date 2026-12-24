import Quantum.Hybrid.Statement
import Quantum.Extract.Main
import Quantum.Proof.Compressed.LiftReal
/-! # Binding, with classical queries in squares

The potential weighs three nested sets of bad databases by 1, 1 and 2: all bad ones, those that are bad at an unread
cell, and those with a clash of two unread cells. A classical query at an unread cell at most doubles the weight that
enters a set by that cell, and the same weight leaves the smaller sets. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract.Induct
open Classical Common Matrix Function Textbook Reset
open scoped ENNReal
variable {C T Q Y α σ : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
variable (mark : C → Y → T)

def BadOn (P : C → C → Prop) (P' : C → Prop) (E : List (T × Option C)) (D : DB C Y) : Prop :=
  (∃ c y c' y', c ≠ c' ∧ D c = some y ∧ D c' = some y' ∧ mark c y = mark c' y' ∧ P c c') ∨
    ∃ e ∈ E, ∃ c y, D c = some y ∧ mark c y = e.1 ∧ e.2 ≠ some c ∧ P' c
variable {mark} {P : C → C → Prop} {P' : C → Prop} {E : List (T × Option C)} {D : DB C Y} {c : C}
theorem BadOn.of_drop (h : BadOn mark P P' E (update D c none)) : BadOn mark P P' E D := by
  have keep {c' y'} (h : update D c none c' = some y') : D c' = some y' := by
    by_cases e : c' = c
    · subst e; simp at h
    · rwa [update_of_ne e] at h
  rcases h with ⟨a, u, b, v, ne, ha, hb, e⟩ | ⟨e, he, a, u, ha, r⟩
  · exact .inl ⟨a, u, b, v, ne, keep ha, keep hb, e⟩
  · exact .inr ⟨e, he, a, u, keep ha, r⟩
/-- A database is bad without the cell c, or by a clash or a mark at c. -/
theorem BadOn.cases (h : BadOn mark P P' E D) : BadOn mark (fun a b => a ≠ c ∧ b ≠ c ∧ P a b) (fun a => a ≠ c ∧ P' a) E (update D c none) ∨
    ∃ y, D c = some y ∧ ((∃ b v, b ≠ c ∧ D b = some v ∧ mark c y = mark b v ∧ (P c b ∨ P b c)) ∨
      ∃ e ∈ E, mark c y = e.1 ∧ e.2 ≠ some c ∧ P' c) := by
  rcases h with ⟨a, u, b, v, ne, ha, hb, e, p⟩ | ⟨e, he, a, u, ha, r⟩
  · by_cases ea : a = c
    · subst ea; exact .inr ⟨u, ha, .inl ⟨b, v, ne.symm, hb, e, .inl p⟩⟩
    · by_cases eb : b = c
      · subst eb; exact .inr ⟨v, hb, .inl ⟨a, u, ea, ha, e.symm, .inr p⟩⟩
      · exact .inl (.inl ⟨a, u, b, v, ne, by rwa [update_of_ne ea], by rwa [update_of_ne eb], e, ea, eb, p⟩)
  · by_cases ea : a = c
    · subst ea; exact .inr ⟨u, ha, .inr ⟨e, he, r⟩⟩
    · exact .inl (.inr ⟨e, he, a, u, by rwa [update_of_ne ea], r.1, r.2.1, ea, r.2.2⟩)
theorem BadOn.imp {P₁ P₁'} (h : BadOn mark P P' E D) (a : ∀ x y, P x y → P₁ x y) (b : ∀ x, P' x → P₁' x) : BadOn mark P₁ P₁' E D :=
  Or.imp (fun ⟨x, u, y, v, r₁, r₂, r₃, r₄, p⟩ => ⟨x, u, y, v, r₁, r₂, r₃, r₄, a _ _ p⟩)
    (fun ⟨e, he, x, u, r₁, r₂, r₃, p⟩ => ⟨e, he, x, u, r₁, r₂, r₃, b _ p⟩) h
theorem scarceOn {γ γ' : ℝ} (rare : Rare mark γ) (apart : Apart mark γ') (n l : ℕ) (hl : E.length ≤ l) :
    Scarce (BadOn mark P P' E) n (n * γ' + l * γ) := by
  intro c D hc
  have e0 (y) : update (update D c (some y)) c none = D := by rw [update_idem, ← hc, update_eq_self]
  refine ⟨fun h y => BadOn.of_drop (c := c) (by rwa [e0]), fun nb hn => ?_⟩
  let old : List C := (Finset.univ.filter fun c => D c ≠ none).toList
  have len : old.length ≤ n := by rw [Finset.length_toList]; exact hn
  refine (share_mono (P' := fun y => (∃ c' ∈ old, mark c y = mark c' ((D c').getD default)) ∨ ∃ e ∈ E, mark c y = e.1)
    fun y h => ?_).trans ((share_or _ _).trans (add_le_add
      ((share_le_sum old _ fun c' hc' => apart.2 c c' _ fun e => by simp [old, ← e, hc] at hc').trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast len) apart.1))
      ((share_le_sum E _ fun e _ => rare.2 c e.1).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) rare.1))))
  rcases h.cases (c := c) with h | ⟨y', hy, h⟩
  · rw [e0] at h; exact (nb (h.imp (fun _ _ p => p.2.2) fun _ p => p.2)).elim
  · obtain rfl : y = y' := by simpa using hy
    rcases h with ⟨b, v, ne, hb, e, -⟩ | ⟨e, he, r, -⟩
    · rw [update_of_ne ne] at hb; exact .inl ⟨b, by simp [old, hb], by simp [hb, e]⟩
    · exact .inr ⟨e, he, r⟩
/-- The weight in A' after a classical query at c. A' lies inside the scarce set A. -/
theorem look_squares {A A' : DB C Y → Prop} {n m : ℕ} {μ : ℝ} (h : Scarce A n μ) (hμ : 0 ≤ μ) (sub : ∀ D, A' D → A D)
    {φ : (regs S C Y).Basis → ℂ} (hφ : Within m φ) (hm : m ≤ n) (L : Finset C) (c : C) :
    ∑ v, mass (pj A' (look L c v *ᵥ φ)) ≤ mass (pj (fun D => A (update D c none)) φ) +
      (if c ∈ L then 1 else 2) * mass (pj (fun D => A' D ∧ ¬ A (update D c none)) φ) +
      if ∀ D, A' D → A (update D c none) then 0 else 5 * μ * mass φ := by
  let I (D : DB C Y) := A (update D c none)
  let N (D : DB C Y) := A' D ∧ Good A n (update D c none)
  have hI : ∀ D u, I (update D c u) ↔ I D := fun D u => by simp only [I, update_idem]
  set ψ := pj (¬ I ·) φ with hψ
  have comm (Z : DB C Y → Prop) (hZ : ∀ D u, Z (update D c u) ↔ Z D) (v) : look L c v *ᵥ pj Z φ = pj Z (look L c v *ᵥ φ) := by
    rw [look_eq, ← mulVec_mulVec, ← mulVec_mulVec, pj, part_cell _ hZ, part_cell _ hZ, pj]
  have split (v) : mass (pj A' (look L c v *ᵥ φ)) ≤ mass (look L c v *ᵥ pj I φ) + mass (pj A' (look L c v *ᵥ ψ)) := by
    rw [hψ, comm I hI, comm _ fun D u => not_congr (hI D u)]
    simp only [mass, ← Finset.sum_add_distrib, pj_apply]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases a : A' (db z) <;> by_cases b : I (db z) <;> simp [a, b]
  refine (Finset.sum_le_sum fun v _ => split v).trans ?_
  rw [Finset.sum_add_distrib, sum_mass_look, add_assoc]
  refine add_le_add le_rfl ?_
  have m0 := mass_nonneg (S := regs S C Y) (pj (fun D => A' D ∧ ¬ I D) φ)
  have r : Rest c (Good A n) ψ := fun z hz => by
    rw [hψ, pj_apply] at hz
    exact ⟨fun k => hz (if_neg (not_not.2 k)), ((size_drop _ c).1.trans (hφ z fun e => hz (by simp [e]))).trans hm⟩
  have e (v) : pj A' (look L c v *ᵥ ψ) = pj N (J S c v *ᵥ (G S Y L c *ᵥ ψ)) := funext fun z => by
    rw [look_eq, ← mulVec_mulVec, pj_apply, pj_apply]
    by_cases k : (J S c v *ᵥ (G S Y L c *ᵥ ψ)) z = 0
    · simp [k]
    · by_cases a : A' (db z)
      · rw [if_pos a, if_pos ⟨a, (r.cell _).cell _ z k⟩]
      · rw [if_neg a, if_neg fun b => a b.1]
  simp only [e]
  by_cases all : ∀ D, A' D → I D
  · have z (χ : (regs S C Y).Basis → ℂ) : pj N χ = 0 := funext fun z => by rw [pj_apply, if_neg fun k => k.2.1 (all _ k.1)]; rfl
    simp only [z, mass_zero, Finset.sum_const_zero]
    split_ifs <;> positivity
  rw [if_neg all, Fintype.sum_sum_type]
  have s : Small c N μ := fun D hD => ⟨fun k => ((h.small hμ c) D hD).1 ⟨sub _ k.1, k.2⟩,
    (Extract.share_mono fun y k => by exact ⟨sub _ k.1, k.2⟩).trans ((h.small hμ c) D hD).2⟩
  have a1 := read_le (c := c) (G S Y L c *ᵥ ψ) N
  have a2 := fill_le (G S Y L c *ᵥ ψ) s
  have a3 := left_le L ψ s
  have a4 : mass ψ ≤ mass φ := mass_part_le φ _
  have a5 : mass (pj N ψ) ≤ mass (pj (fun D => A' D ∧ ¬ I D) φ) := Finset.sum_le_sum fun z _ => by
    simp only [hψ, pj_apply]
    by_cases a : N (db z)
    · simp [a, a.1, show ¬ I (db z) from a.2.1]
    · simp only [if_neg a, norm_zero, zero_pow two_ne_zero]; positivity
  rw [mass_G] at a2
  have b4 := mul_le_mul_of_nonneg_left a4 hμ
  have b0 := mul_nonneg hμ (mass_nonneg (S := regs S C Y) φ)
  unfold pj at *
  split_ifs with k
  · rw [G_of_mem L ψ k] at a1 a2 ⊢; linarith
  · have t := sqrt_mass_add_le (S := regs S C Y) (onDB (part N) *ᵥ ψ) (onDB (part N) *ᵥ (G S Y L c *ᵥ ψ - ψ))
    rw [← mulVec_add, add_sub_cancel] at t
    have t2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) t 2
    rw [Real.sq_sqrt (mass_nonneg _)] at t2
    nlinarith [Real.sq_sqrt (mass_nonneg (S := regs S C Y) (onDB (part N) *ᵥ ψ)),
      Real.sq_sqrt (mass_nonneg (S := regs S C Y) (onDB (part N) *ᵥ (G S Y L c *ᵥ ψ - ψ))),
      sq_nonneg (√(mass (S := regs S C Y) (onDB (part N) *ᵥ ψ)) - √(mass (S := regs S C Y) (onDB (part N) *ᵥ (G S Y L c *ᵥ ψ - ψ))))]
variable (mark) in
abbrev A₀ := BadOn mark (fun _ _ => True) fun _ => True
variable (mark) in
abbrev A₁ (L : Finset C) := BadOn mark (fun a b => a ∉ L ∨ b ∉ L) (· ∉ L)
variable (mark) in
abbrev A₂ (L : Finset C) := BadOn mark (fun a b => a ∉ L ∧ b ∉ L) fun _ => False
variable (mark) in
def Φ (L : Finset C) (E : List (T × Option C)) (φ : (regs S C Y).Basis → ℂ) : ℝ :=
  mass (pj (A₀ mark E) φ) + mass (pj (A₁ mark L E) φ) + 2 * mass (pj (A₂ mark L E) φ)
theorem Φ_nonneg (L) (φ : (regs S C Y).Basis → ℂ) : 0 ≤ Φ mark L E φ :=
  add_nonneg (add_nonneg (mass_nonneg _) (mass_nonneg _)) (mul_nonneg zero_le_two (mass_nonneg _))
def one (p : Prop) : ℝ := if p then 1 else 0
theorem mass_pj (Z : DB C Y → Prop) (φ : (regs S C Y).Basis → ℂ) : mass (pj Z φ) = ∑ z, one (Z (db z)) * ‖φ z‖ ^ 2 :=
  Finset.sum_congr rfl fun z _ => by rw [pj_apply, one]; split_ifs <;> simp
/-- The count on one database: x are its sets before the query, y those of the rest, and w the middle set after it. -/
theorem pointwise {k x₀ x₁ x₂ y₀ y₁ y₂ w n : Prop} [Decidable k] (hn : ¬ n) (a : x₂ → x₁) (b : x₁ → x₀) (c : y₂ → y₁) (d : y₁ → y₀)
    (e : w → x₁) (d₀ : y₀ → x₀) (d₁ : y₁ → x₁) (d₂ : y₂ → x₂) (u₁ : ¬ k → x₀ → ¬ y₀ → x₁) (u₂ : ¬ k → w → ¬ y₁ → x₂) :
    let r : ℝ := if k then 1 else 2
    one y₀ + r * one (x₀ ∧ ¬ y₀) + (one y₁ + r * one (w ∧ ¬ y₁)) + 2 * (one y₂ + r * one n) ≤ one x₀ + one x₁ + 2 * one x₂ := by
  by_cases k : k <;> by_cases x₂ : x₂ <;> by_cases y₀ : y₀ <;> by_cases y₁ : y₁ <;> by_cases y₂ : y₂ <;> by_cases w : w <;>
    by_cases x₁ : x₁ <;> by_cases x₀ : x₀ <;> simp_all [one] <;> norm_num
theorem three_roots {a b c a' b' c' K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hK : 0 ≤ K) (e₀ : √a' ≤ √a + K) (e₁ : √b' ≤ √b + K)
    (e₂ : √c' ≤ √c + K) : √(a' + b' + 2 * c') ≤ √(a + b + 2 * c) + 2 * K := by
  have p := Real.sq_sqrt (show 0 ≤ a + b + 2 * c by positivity)
  have q₀ := Real.sq_sqrt ha; have q₁ := Real.sq_sqrt hb; have q₂ := Real.sq_sqrt hc
  have cs : √a + √b + 2 * √c ≤ 2 * √(a + b + 2 * c) := (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg (√a - √b), sq_nonneg (√a - √c), sq_nonneg (√b - √c)]) (by positivity)).2
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right cs hK, (Real.sqrt_le_iff.1 e₀).2, (Real.sqrt_le_iff.1 e₁).2, (Real.sqrt_le_iff.1 e₂).2]
theorem Φ_look {γ γ' : ℝ} (rare : Rare mark γ) (apart : Apart mark γ') {n l m : ℕ} (hl : E.length ≤ l)
    {φ : (regs S C Y).Basis → ℂ} (hφ : Within m φ) (hm : m ≤ n) (L : Finset C) (c : C) :
    ∑ v, Φ mark (insert c L) E (look L c v *ᵥ φ) ≤ Φ mark L E φ + 10 * (n * γ' + l * γ) * mass φ := by
  have hμ : 0 ≤ n * γ' + l * γ := by have := rare.1; have := apart.1; positivity
  have off {a} (h : a ∉ insert c L) : a ∉ L := fun k => h (Finset.mem_insert_of_mem k)
  have s₁ (D) (h : A₁ mark (insert c L) E D) : A₁ mark L E D := h.imp (fun _ _ p => p.imp off off) fun _ => off
  have s₂ (D) (h : A₂ mark (insert c L) E D) : A₂ mark L E (update D c none) := by
    rcases h.cases (c := c) with h | ⟨_, _, ⟨_, _, _, _, _, p | p⟩ | ⟨_, _, _, _, p⟩⟩
    exacts [h.imp (fun _ _ p => ⟨off p.2.2.1, off p.2.2.2⟩) fun _ p => p.2, (p.1 (Finset.mem_insert_self _ _)).elim,
      (p.2 (Finset.mem_insert_self _ _)).elim, p.elim]
  have a₀ := look_squares (scarceOn (P := fun _ _ => True) (P' := fun _ => True) rare apart n l hl) hμ (fun _ => id) hφ hm L c
  have a₁ := look_squares (scarceOn rare apart n l hl) hμ s₁ hφ hm L c
  have a₂ := look_squares (scarceOn rare apart n l hl) hμ (fun D h => (s₂ D h).of_drop) hφ hm L c
  rw [if_pos s₂] at a₂
  have b (p : Prop) [Decidable p] : (if p then 0 else 5 * (n * γ' + l * γ) * mass φ) ≤ 5 * (n * γ' + l * γ) * mass φ := by
    have := mul_nonneg hμ (mass_nonneg (S := regs S C Y) φ)
    split_ifs <;> linarith
  have b₀ := a₀.trans (add_le_add le_rfl (b _))
  have b₁ := a₁.trans (add_le_add le_rfl (b _))
  simp only [Φ, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine le_trans (add_le_add (add_le_add b₀ b₁) (mul_le_mul_of_nonneg_left a₂ zero_le_two)) ?_
  suffices key : ∀ D : DB C Y, let r : ℝ := if c ∈ L then 1 else 2; let i := one
      i (A₀ mark E (update D c none)) + r * i (A₀ mark E D ∧ ¬ A₀ mark E (update D c none)) +
      (i (A₁ mark L E (update D c none)) + r * i (A₁ mark (insert c L) E D ∧ ¬ A₁ mark L E (update D c none))) +
      2 * (i (A₂ mark L E (update D c none)) + r * i (A₂ mark (insert c L) E D ∧ ¬ A₂ mark L E (update D c none))) ≤
      i (A₀ mark E D) + i (A₁ mark L E D) + 2 * i (A₂ mark L E D) by
    have := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => mul_le_mul_of_nonneg_right (key (db z)) (sq_nonneg ‖φ z‖)
    simp only [add_mul, mul_add, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at this
    simp only [mass_pj, mul_add, add_zero]
    linarith
  intro D r i
  have i21 (D) (h : A₂ mark L E D) : A₁ mark L E D := h.imp (fun _ _ p => .inl p.1) fun _ p => p.elim
  have i10 (D) (h : A₁ mark L E D) : A₀ mark E D := h.imp (fun _ _ _ => trivial) fun _ _ => trivial
  have n₂ : ¬ (A₂ mark (insert c L) E D ∧ ¬ A₂ mark L E (update D c none)) := fun h => h.2 (s₂ D h.1)
  have d₀ : A₀ mark E (update D c none) → A₀ mark E D := BadOn.of_drop
  have d₁ : A₁ mark L E (update D c none) → A₁ mark L E D := BadOn.of_drop
  have d₂ : A₂ mark L E (update D c none) → A₂ mark L E D := BadOn.of_drop
  have u₁ : c ∉ L → A₀ mark E D → ¬ A₀ mark E (update D c none) → A₁ mark L E D := fun k h nh => by
    rcases h.cases (c := c) with h | ⟨y, hy, ⟨b, v, ne, hb, e, -⟩ | ⟨e, he, r₁, r₂, -⟩⟩
    exacts [(nh (h.imp (fun _ _ _ => trivial) fun _ _ => trivial)).elim, .inl ⟨c, y, b, v, ne.symm, hy, hb, e, .inl k⟩,
      .inr ⟨e, he, c, y, hy, r₁, r₂, k⟩]
  have u₂ : c ∉ L → A₁ mark (insert c L) E D → ¬ A₁ mark L E (update D c none) → A₂ mark L E D := fun k h nh => by
    have me := Finset.mem_insert_self c L
    rcases h.cases (c := c) with h | ⟨y, hy, ⟨b, v, ne, hb, e, p⟩ | ⟨e, he, r₁, r₂, p⟩⟩
    · exact (nh (h.imp (fun _ _ p => p.2.2.imp off off) fun _ p => off p.2)).elim
    · exact .inl ⟨c, y, b, v, ne.symm, hy, hb, e, k, off (by tauto)⟩
    · exact (p me).elim
  exact pointwise n₂ (i21 D) (i10 D) (i21 _) (i10 _) (s₁ D) d₀ d₁ d₂ u₁ u₂
theorem Φ_mono {L L' E'} {φ : (regs S C Y).Basis → ℂ} {ι : Type} [Fintype ι] (f : ι → (regs S C Y).Basis → ℂ) (E₁ : ι → List (T × Option C))
    (h : ∀ {P P'}, (∀ {a b}, a ≠ b → P' a → P a b) → ∑ i, mass (pj (BadOn mark P P' (E₁ i)) (f i)) ≤ mass (pj (BadOn mark P P' E') φ))
    (e : L = L') : ∑ i, Φ mark L (E₁ i) (f i) ≤ Φ mark L' E' φ := by
  subst e
  simp only [Φ, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (add_le_add (h fun _ _ => trivial) (h fun _ p => .inl p)) (mul_le_mul_of_nonneg_left (h fun _ p => p.elim) zero_le_two)
theorem Φ_query {γ γ' : ℝ} (rare : Rare mark γ) (apart : Apart mark γ') {n l m : ℕ} (hl : E.length ≤ l)
    {φ : (regs S C Y).Basis → ℂ} (hφ : Within m φ) (L : Finset C) (l₀) (f : S.X → Code C T Y R S.V) (hm : m + l₀.card ≤ n) :
    √(Φ mark L E (query L l₀ f *ᵥ φ)) ≤ √(Φ mark L E φ) + l₀.card * (2 * (2 * √(2 * (n * γ' + l * γ)))) * √(mass φ) := by
  have e {P P'} := (enter C T Q Y R S _ n m _ L φ (scarceOn (P := P) (P' := P') (E := E) rare apart n l hl) hφ).1 l₀ f hm
  rw [show ∀ a b c : ℝ, a * (2 * b) * c = 2 * (a * b * c) from fun _ _ _ => by ring]
  exact three_roots (mass_nonneg _) (mass_nonneg _) (mass_nonneg _) (by positivity) e e e
variable (mark)
theorem squares_run {γ γ' : ℝ} (rare : Rare mark γ) (apart : Apart mark γ') (n l : ℕ) {ok}
    (host : (x : Q) → σ → PMF (R x × σ)) (val) (t : Player S C T Y R α) :
    ∀ {q d h q' d' l' m : ℕ} L E H (φ : (regs S C Y).Basis → ℂ) s, t.Caps (· matches .hash _) ok q d h →
    t.Caps (· matches .extract _) ok q' d' l' → Within m φ → m + q + h ≤ n → E.length + l' ≤ l → Holds L H φ →
    (compress mark (logged t E H) L).form host val (Textbook.ind fun r => Missed mark r.1.2.1 r.1.2.2) φ s ≤
      .ofReal ((√(Φ mark L E φ + h * (10 * (n * γ' + l * γ)) * mass φ) + q * (2 * (2 * √(2 * (n * γ' + l * γ)))) * √(mass φ)) ^ 2) := by
  have hμ : 0 ≤ 10 * (n * γ' + l * γ) := by have := rare.1; have := apart.1; positivity
  set κ := 2 * (2 * √(2 * (n * γ' + l * γ)))
  set μ := 10 * (n * γ' + l * γ) with eμ
  have hκ : 0 ≤ κ := by positivity
  have join {ι : Type} [Fintype ι] (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {r u X Y' : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
      (b : ∑ i, y i = Y') (a : ∑ i, x i + u * Y' ≤ X) :
      ∑ i, ENNReal.ofReal ((√(x i + u * y i) + r * √(y i)) ^ 2) ≤ .ofReal ((√X + r * √Y') ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine ENNReal.ofReal_le_ofReal (sum_sq_le _ y (fun i => add_nonneg (hx i) (mul_nonneg hu (hy i))) hy hr (Real.sqrt_le_sqrt ?_) b)
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, b]
  induction t with
  | ret a =>
    intro q d h q' d' l' m L E H φ s _ _ _ _ _ holds
    simp only [logged, compress, Tree.form, Textbook.ind]
    split_ifs with miss
    · obtain ⟨e, he, v, hv, a1, a2⟩ := miss
      have : pj (A₀ mark E) φ = φ := funext fun z => by
        rw [pj_apply]
        by_cases hz : φ z = 0
        · rw [hz, ite_self]
        · exact if_pos (.inr ⟨e, he, v.1, v.2, (holds v hv).2 z hz, a1, a2, trivial⟩)
      rw [one_mul]
      refine ENNReal.ofReal_le_ofReal ((Real.sq_sqrt (mass_nonneg φ)).symm.le.trans ?_)
      refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_le_of_nonneg (Real.sqrt_le_sqrt ?_) (by positivity)) 2
      have m0 := mass_nonneg (S := regs S C Y) φ
      rw [Φ, this]
      have := mass_nonneg (S := regs S C Y) (pj (A₁ mark L E) φ)
      have := mass_nonneg (S := regs S C Y) (pj (A₂ mark L E) φ)
      have : 0 ≤ h * μ * mass φ := by positivity
      linarith
    · simp
  | draw p k ih =>
    intro q d h q' d' l' m L E H φ s c1 c2 w a b holds
    simp only [logged, compress, Tree.form]
    exact (wsum_le fun x hx => ih x L E H φ s (c1 x hx) (c2 x hx) w a b holds).trans (psum_const p _).le
  | ask x k ih =>
    intro q d h q' d' l' m L E H φ s c1 c2 w a b holds
    cases x with
    | other x =>
      simp only [logged, compress, Tree.form]
      exact (wsum_le fun r _ => ih r.1 L E H φ r.2 (c1.2 r.1) (c2.2 r.1) w a b holds).trans (psum_const (host x s) _).le
    | hash c =>
      obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h from c1.1)
      simp only [logged, compress, form_measuring]
      refine (Finset.sum_le_sum fun v _ => ih _ _ E _ _ s (c1.2 _) (c2.2 _)
        (((sparse C T Q Y R S φ m L).2 w).2.1 c v) (by simp; omega) b (holds.look c v)).trans ?_
      refine join _ _ (fun _ => Φ_nonneg _ _) (fun _ => mass_nonneg _) (by positivity) (by positivity) (sum_mass_look L c φ) ?_
      have := Φ_look (E := E) rare apart (n := n) (l := l) (by omega) w (by omega) L c
      simp only [Bool.toNat_true, Nat.add_sub_cancel]
      push_cast; rw [← eμ] at this; linarith
    | extract τ =>
      obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ l' from c2.1)
      simp only [logged, compress, form_measuring]
      refine (Finset.sum_le_sum fun v _ => ih _ _ _ H _ s (c1.2 _) (c2.2 _)
        (((sparse C T Q Y R S φ m L).2 w).2.2.1 _) a (by simp; omega) (holds.pj _)).trans ?_
      refine join _ _ (fun _ => Φ_nonneg _ _) (fun _ => mass_nonneg _) (by positivity) (by positivity)
        (sum_mass_pj (first mark τ) φ) (add_le_add (Φ_mono _ _ (fun {P P'} hP => ?_) rfl) le_rfl)
      rw [← sum_mass_pj (first mark τ) (pj (BadOn mark P P' E) φ)]
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ => ?_
      change ‖pj _ (pj _ φ) z‖ ^ 2 ≤ _
      simp only [pj_apply]
      by_cases e : first mark τ (db z) = v
      · subst e
        by_cases bad : BadOn mark P P' ((τ, first mark τ (db z)) :: E) (db z)
        · have : BadOn mark P P' E (db z) := by
            rcases bad with h | ⟨e, he, c, y, a, b, n, p⟩
            · exact .inl h
            · rcases List.mem_cons.1 he with rfl | he
              · obtain ⟨c', y', f, a', b'⟩ := first_some mark a b
                have ne : c ≠ c' := fun e => n (f.trans (congrArg some e.symm))
                exact .inl ⟨c, y, c', y', ne, a, a', b.trans b'.symm, hP ne p⟩
              · exact .inr ⟨e, he, c, y, a, b, n, p⟩
          simp [bad, this]
        · simp [bad]
      · simp [e]
  | act m' op k ih =>
    intro q d h q' d' l' m L E H φ s c1 c2 w a b holds
    simp only [logged, compress, Tree.form]
    refine (Finset.sum_le_sum fun i _ => ih i L E H _ s (c1.2 i) (c2.2 i)
      (((sparse C T Q Y R S φ m L).2 w).2.2.2.1 _) a b (holds.onOwn _)).trans ?_
    refine join _ _ (fun _ => Φ_nonneg _ _) (fun _ => mass_nonneg _) (by positivity) (by positivity) (sum_mass_onOwn c1.1 φ)
      (add_le_add (Φ_mono _ (fun _ => E) (fun _ => le_of_eq ?_) rfl) le_rfl)
    simp only [pj_onOwn, sum_mass_onOwn c1.1]
  | layer l₀ f k ih =>
    intro q d h q' d' l' m L E H φ s c1 c2 w a b holds
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' c1.2.1
    rw [logged, form_layer]
    have w1 := ((sparse C T Q Y R S φ m L).2 w).1 l₀ f
    refine (ih L E H _ s c1.2.2.2 c2.2.2.2 (((sparse C T Q Y R S _ _ L).2 w1).2.2.2.2 _ _) (by simp; omega) b
      ((holds.query l₀ f).shift _ _)).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2))
    have e := Compressed.sqrt_shift _ _ _ (h * μ * mass φ) (Φ_nonneg _ _) (Φ_nonneg _ _) (by positivity)
      (mul_nonneg (by positivity) (mass_nonneg _)) (Φ_query (E := E) rare apart (n := n) (l := l) (by omega) w L l₀ f (by omega))
    have e' : Φ mark L E (shift (S := regs S C Y) l₀ (fun x => val s (rest (f x))) (query L l₀ f *ᵥ φ)) = Φ mark L E (query L l₀ f *ᵥ φ) := by
      simp only [Φ, pj_shift, mass_shift]
    rw [e', mass_shift, mass_query]
    simp only [Nat.add_sub_cancel]
    push_cast; linarith
theorem bindingHybrid : Hybrid.BindingHybrid := by
  intro C T Q Y α σ R S _ _ _ _ mark t ψ o j q d h l γ γ' host s one fits rare apart still
  rw [simulated_form stays mark still (caps_logged fits.1 [] []) one]
  have := squares_run mark rare apart (q + h) l host (value host) t ∅ [] [] (empty ψ) s fits.1 fits.2
    ((sparse C T Q Y R S 0 0 ∅).1 ψ) (by omega) (by simp) fun _ hv => nomatch hv
  have zero (P P') : mass (pj (BadOn mark P P' []) (empty ψ : (regs S C Y).Basis → ℂ)) = 0 := mass_eq_zero.2 (funext fun z => by
    rw [pj_apply, empty]
    split_ifs with a b
    · rw [b] at a; rcases a with ⟨_, _, _, _, _, a, _⟩ | ⟨_, a, _⟩ <;> cases a
    all_goals rfl)
  rw [Φ, zero, zero, zero, mass_empty, one] at this
  refine (ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) this).trans (le_of_eq ?_)
  have hμ : 0 ≤ 2 * ((q + h : ℕ) * γ' + l * γ) := by have := rare.1; have := apart.1; positivity
  rw [Real.sqrt_one, show (0 : ℝ) + 0 + 2 * 0 + h * (10 * ((q + h : ℕ) * γ' + l * γ)) * 1 = 5 * h * (2 * ((q + h : ℕ) * γ' + l * γ)) by ring,
    Real.sqrt_mul' _ hμ]
  have s := Real.sq_sqrt hμ
  push_cast at s ⊢
  linear_combination (4 * q + √(5 * h)) ^ 2 * s
end Quantum.Extract.Induct
