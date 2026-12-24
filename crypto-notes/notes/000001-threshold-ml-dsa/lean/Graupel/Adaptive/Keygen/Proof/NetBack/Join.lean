import Graupel.Adaptive.Keygen.Proof.NetBack.Shares
/-! # Part (b) on the lattice engine: the steps give the claim -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Moulin.Engine (soundnessError)
open Graupel.Keygen.Whole (TailMatrix checks price lead)
open Net (Seat rivals)
open Back (Rises rises_bound rises_back rises_price rises_rejection reach reach_le)
open After.Exact
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}
  {A : Net.Padded.Adversary T N D F}

theorem first_eq : Keygen.Program.everyChance (Net.alone T N F c h) N (rivals N h)
    (Keygen.Program.reduce (Net.alone T N F c h) N N (rivals N h) 0 n (cell T N loads D F c n h A)) =
    (solo T N h.party F c).chance N (others N h.party) (soloist T N loads D F c n h A) := Keygen.Program.Main.first_session ..
attribute [local irreducible] Law.Calls Leaves bound price checks Back.back Back.core soloist in
/-- One cell, over the ideal engine. -/
theorem solo_le (one : OneParty) (reaches : Back.Reaches) (rounds : Back.Rounds) (tables : Back.Tables) (long : Back.Long)
    (tails : Back.Tails) (eager : Back.Eager) (lowers : Back.Lowers) (hosts : Back.Hosts) (laws : Back.Laws) (mirrors : Back.Mirrors)
    (matrix : TailMatrix) (fit : Fit T N h.party) (blind : IdealKeygen.Blind E) {ε a₀ a₁ a₂ : ℝ} (ε0 : 0 ≤ ε)
    (right : IdealKeygen.Correct E ε) {qH M : ℕ} (u : Net.Padded.Counted T N D F A qH M) (top : reach (qH + 9 * M) (M + 1) ≤ 2 ^ 256)
    (a2 : 0 ≤ a₂) (terms : let B := forger T N loads D F c n h A; let S := After.central F T N B
      After.advCollision F T N B ≤ a₀ ∧
      After.Ideal.table c.late S + After.advGenerator c.late After.drawn S + After.advLock c.late After.drawn S ≤ a₁ ∧
      advantage IdealKeygen.circular (Back.toCircular c.late S) + advantage IdealKeygen.openingLwe (Back.toOpening c.late S) +
        (Back.longRate + 2 ^ (-20 : ℝ)) * Back.core c (Back.toLong c.late S) ≤ a₂) :
    (solo T N h.party F c).chance N (others N h.party) (soloist T N loads D F c n h A) ≤ checks (qH + 9 * M) +
      price (bound (calls (qH + 9 * M) (M + 1)) ε (a₀ + calls (qH + 9 * M) (M + 1) / 2 ^ 256) a₁
        (Back.back a₂ (Back.portion T N h.party F c (soloist T N loads D F c n h A)).toReal)) := by
  obtain ⟨h1, h2, h3, -⟩ := id fit
  have pos : 1 ≤ T := one_le_two.trans h1
  have n0 := Figure.calls_nonneg (qH + 9 * M) (M + 1)
  obtain ⟨t₀, t₁, t₂⟩ := terms
  have few := forger_bounded (loads := loads) (c := c) (n := n) (h := h) u
  rw [forger_eq] at few t₀ t₁ t₂
  have low (i) := (After.central_costs After.fronted After.imitated After.paid pos h2 h3 few 1 1 1 i).calls (c := fun _ => true) Back.marks_le
  have cell := Back.cell_le rounds tables long tails eager lowers hosts laws mirrors matrix fit _ low top t₂
  have main := one T N h.party E F c _ _ h1 h2 h3 fit.2.2.2 blind (within (loads := loads) (n := n) u)
  push_cast at main
  refine main.trans (add_le_add_right (Join.price_after ((reaches T N E F c _ ε _ _ _ pos h2 h3 ε0 right few cell).trans ?_)) _)
  have r0 := rises_rejection.nonneg _ ((rises_back a2).nonneg _ (ENNReal.toReal_nonneg (a := Back.portion T N h.party F c
    (soloist T N loads D F c n h A))))
  generalize Solo.forger T N F c h.party (soloist T N loads D F c n h A) = B at t₀ t₁ ⊢
  have m0 : 0 ≤ After.Ideal.table c.late (After.central F T N B) + After.advGenerator c.late After.drawn (After.central F T N B) +
      After.advLock c.late After.drawn (After.central F T N B) :=
    add_nonneg (add_nonneg (After.ideal_nonneg ..) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)
  unfold bound
  exact add_le_add (add_le_add_left (add_le_add_left t₀ _) _) (Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left t₁ _) _) (by norm_num)) (by norm_num))
attribute [local irreducible] Law.Calls Leaves bound price checks Back.back Back.core soloist forger cell oblivious in
theorem wayBack_of (parts : Parts) (gathers : Gathers) (widens : Widens) (kernels : Kernels) (one : OneParty) (reaches : Back.Reaches)
    (rounds : Back.Rounds) (tables : Back.Tables) (long : Back.Long) (tails : Back.Tails) (ends : Back.Ends) (eager : Back.Eager)
    (lowers : Back.Lowers) (hosts : Back.Hosts) (laws : Back.Laws) (mirrors : Back.Mirrors) (matrix : TailMatrix) : WayBack :=
  fun T N loads D E F c A qH M ε e e' a₀ a₁ a₂ a₃ h1 h2 h3 ε0 blind right u terms => by
  intro m
  have pos : 1 ≤ T := one_le_two.trans h1
  have m0 : 0 ≤ m := Figure.calls_nonneg ..
  obtain ⟨y₀, y₁, z₀, z₁, z₂, z₃⟩ := terms ⟨0, pos.trans h2⟩ pos
  have e0 : 0 ≤ e := le_trans (add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) y₀
  have e1 : 0 ≤ e' := le_trans (add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
    (sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (by positivity)) y₁
  have a0 : 0 ≤ a₀ := le_trans ENNReal.toReal_nonneg z₀
  have a1 : 0 ≤ a₁ := le_trans (add_nonneg (add_nonneg (After.ideal_nonneg ..) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)) z₁
  have k0 (K) : 0 ≤ Back.core c K := by
    have : 0 ≤ World.rom.nma65 true K := Env.pr_nonneg ..
    unfold Back.core; split_ifs <;> positivity
  have a2 : 0 ≤ a₂ := le_trans (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (add_nonneg ENNReal.toReal_nonneg (by positivity)) (k0 _))) z₂
  have a3 : 0 ≤ a₃ := le_trans (sum_nonneg fun _ _ => abs_nonneg _) z₃
  have c0 : 0 ≤ checks (qH + 9 * M) := le_trans (by positivity) (Figure.checks_ge (by positivity))
  have s0 : 0 ≤ soundnessError 1 := by unfold soundnessError; positivity
  have f1 : 1 ≤ Moulin.Engine.factor 1 := Real.one_le_exp (by positivity)
  have shift : Rises fun x => x + a₃ + (1 + 1) * 2 ^ (-200 : ℝ) := (Rises.same.add a3).add (by positivity)
  have inner := (rises_bound m0 ε0 (show 0 ≤ a₀ + m / 2 ^ 256 by positivity) a1).comp (rises_back a2)
  have outer := Rises.plus (add_nonneg e0 s0) (Rises.times (zero_le_one.trans f1) (Rises.plus (add_nonneg e1 c0) (rises_price.comp inner)))
  have whole := outer.comp shift
  rw [Nat.cast_one]
  by_cases top : reach (qH + 9 * M) (M + 1) ≤ 2 ^ 256
  swap
  · have big : 1 ≤ m / 2 ^ 256 := (one_le_div (by positivity)).2 (le_trans (by exact_mod_cast (not_le.1 top).le) (reach_le ..))
    refine (Env.pr_le_one ..).trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (by positivity)) (by exact_mod_cast pos)) (le_add_of_nonneg_of_le (add_nonneg e0 s0)
        (one_le_mul_of_one_le_of_one_le f1 (le_add_of_nonneg_of_le (add_nonneg e1 c0) (Figure.one_le_price ?_)))))
    have := (rises_bound m0 le_rfl le_rfl a1).nonneg _ ((rises_back a2).nonneg _ (shift.nonneg _
      (div_nonneg (k0 (oblivious T N loads D F c 1 A)) T.cast_nonneg)))
    unfold bound at this ⊢
    linarith
  have card : #{h : Seat N | h.val < T} = T := (Fin.card_filter_val_lt ..).trans (min_eq_right h2)
  have sum := whole.sum_le _ _ (fun _ _ => ENNReal.toReal_nonneg) (shares_le (loads := loads) (c := c) (n := 1) hosts h2 h3 ends pos u
    (le_trans (by simp only [reach, max_self]; omega) top)) (card.symm ▸ pos)
  rw [card] at sum
  rw [mul_assoc]
  have first := parts T N loads D E F c 1 A pos h2 h3
  rw [Nat.cast_one] at first
  refine first.trans (mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun h l => ?_) sum) (Real.exp_pos _).le)
  have lt := (mem_filter.1 l).2
  obtain ⟨t, t', t₀, t₁, t₂, t₃⟩ := terms h lt
  have alone := solo_le (n := 1) one reaches rounds tables long tails eager lowers hosts laws mirrors matrix
    ⟨h1, h2, h3, (Net.party_val h3 h).trans_lt lt⟩ blind ε0 right u top a2 ⟨t₀, t₁, t₂⟩
  refine (Keygen.Program.Main.on_network _ _ N N _ 0 1 _ (Net.sized (h1.trans h2) h3 h)).trans (le_trans ?_
    (outer.mono _ _ ENNReal.toReal_nonneg (share_le hosts h2 h3 lt gathers widens kernels t₃)))
  exact add_le_add (add_le_add_left t _) (mul_le_mul_of_nonneg_left
    ((add_le_add t' (first_eq.trans_le alone)).trans_eq (add_assoc ..).symm) (zero_le_one.trans f1))
end Graupel.Adaptive.Keygen.NetBack
