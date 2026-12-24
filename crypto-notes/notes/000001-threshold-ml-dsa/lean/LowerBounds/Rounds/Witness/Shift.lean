import LowerBounds.Rounds.Witness.Triangle
/-! # A conversion that may fail

A response holds an echo of the challenge and a number `z`, which must be at most 3. The commitment is the parity of
`z`, and a public rule `f` on the message picks it. Adding one to an odd `z` moves a signature to the even commitment, so
both commitments form one class. The shift fails at `z = 3`, which sessions never give. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle
variable {M : Type} (f : M → Bool) (Y : Type)

/-- The scheme signs at the commitment `f μ` with the least number of that parity. -/
def parity : Scheme Unit Unit M Bool Y Y (Y × ℕ) where
  view _ := ()
  fmt _ := ⟨id, fun c z => if z.1 = c ∧ z.2 ≤ 3 then some (z.2 % 2 = 1) else none⟩
  session _ μ R := some (R (f μ), R (f μ), if f μ then 1 else 0)

/-- The lister names the one point of the session. -/
def parityList : Lister (parity f Y) 1 1 where
  prog _ μ := .ask () (f μ) fun y => .ret [(f μ, y)]
  calls _ _ _ := le_rfl
  size _ _ _ := le_rfl
  queried _ μ R e he := by
    obtain rfl : e = (f μ, R (f μ)) := by simpa [Tree.run] using he
    simp [Tree.tr]

/-- One class for both commitments. The conversion adds one to an odd number. -/
def shift : Convert Unit Bool Y (Y × ℕ) Unit where
  cls _ _ := some ()
  target _ _ := false
  φ _ _ := 1
  conv _ σ := (σ.2.1, σ.2.2 + σ.2.2 % 2)

theorem pr_const {α : Type} {i : Fintype α} [Nonempty α] {E : α → Prop} {c : ℝ} (h : ∀ x, ind (E x) = c) :
    @pr α i E = c := by
  rw [pr_eq]; exact (congrArg avg (funext h)).trans (avg_const c)

variable [Fintype Y] [Nonempty Y]

theorem shift_ends (μ : M) : ends (parityList f Y) (shift Y) μ = 1 := by
  refine pr_const fun x => ?_
  refine ind_pos ⟨f μ, ⟨_, rfl, ?_⟩, ⟨(), _, _, rfl, rfl, ?_⟩, by simp [parityList, Tree.run]⟩ <;>
    cases f μ <;> simp [parity, shift]

/-- **A shift is a conversion.** A response with the number 3 verifies at the odd commitment and does not move. Yet
each session ends on its list with a signature that moves, so $K = L = P = p = 1$ for each rule `f`, and the birthday
forger costs under $2^{192}$ calls for each success. -/
theorem shift_falls (hY : Fintype.card Y = ballSize 49) :
    let m := requests 1 1 (Fintype.card Unit) (ballSize 49)
    let m' := targets 1 1 (Fintype.card Unit) (ballSize 49)
    ∀ f : Fin m ⊕ Fin m' → Bool,
      (∀ R, ((parity f Y).fmt ()).Lands R (some (R true, R true, 3)) true ∧
        ¬(shift Y).Moves ((parity f Y).fmt ()) () (some (R true, R true, 3)) true) ∧
      ((0 : ℕ) + m * (1 : ℕ) + m' : ℝ) < 2 ^ 192 * success (parityList f Y) (shift Y) Sum.inl Sum.inr := by
  intro m m' f
  have hc : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  refine ⟨fun R => ⟨⟨_, rfl, by simp [parity]⟩, ?_⟩, levels.1 _ _ _ _ _ _ _ Unit _ 1 1 0 (parityList f Y) (shift Y) 1
    Sum.inl Sum.inr (by rw [Sum.elim_inl_inr]; exact injective_id) (fun _ c => ?_) one_pos le_rfl (Nat.zero_le _)
    one_pos (by simp only [shift_ends, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]) ?_⟩
  · rintro ⟨_, y, z, h, -, hm⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp [parity, shift] at hm
  · have := balanced Bool Y (fun c (z : Y × ℕ) => if z.1 = c ∧ z.2 ≤ 3 then some (decide (z.2 % 2 = 1)) else none) c
    rw [← hY]
    exact ⟨le_trans (div_le_div_of_nonneg_right (by norm_num) hc.le) this.1,
      this.2.trans (div_le_div_of_nonneg_right (by norm_num) hc.le)⟩
  · simpa using Real.one_le_rpow one_le_two (by norm_num : (0 : ℝ) ≤ 154.6)

/-- **Control.** The plain conversion with one class serves the even commitment only. -/
theorem shift_control (μ : M) (h : f μ = true) : ends (parityList f Y) (same Unit Bool Y (Y × ℕ)) μ = 0 := by
  refine pr_const fun x => ind_neg ?_
  rintro ⟨w, -, hm, hl⟩
  obtain ⟨rfl, -⟩ : w = f μ ∧ x.2 w = x.2 (f μ) := by simpa [parityList, Tree.run] using hl
  exact hm.cls_ne (by simp [same, h])

end LowerBounds.Rounds.Witness
