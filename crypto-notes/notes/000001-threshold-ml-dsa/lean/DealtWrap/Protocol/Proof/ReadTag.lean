import DealtWrap.Protocol.Proof.ReadLock
/-! # The key of the check at loading is uniform, unless all honest members hold the true vector -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open scoped ENNReal
set_option synthInstance.maxSize 4096

theorem unshift {G : Type} [AddCommGroup G] {a b c s : G} (h : a - c - (b - c - s) = s) : a = b := by
  rw [← sub_eq_zero, ← sub_self s]
  nth_rewrite 1 [← h]
  abel
section Check
variable (A : Mat) (t : Vec 6 Fq) (D : Vec 5 Fq)
/-- The part of the message of step 2 beside the share of `κ_S`. -/
def form₂ (σ : SetShare) : Nine := ∑ j, (coef (checked A t (D - 4) j) 0 • σ.1.2.2.2.2 j +
  ∑ a : Fin 9, coef (checked A t (D - 4) j) (a.val + 1) • σ.2.2.2.2 j a)
theorem check_form (σ : SetShare) : check A t D σ = σ.1.2.2.2.1 + form₂ A t D σ := rfl
theorem form_congr {σ σ' : SetShare} (h1 : σ.1.2.2.2.2 = σ'.1.2.2.2.2) (h2 : σ.2.2.2.2 = σ'.2.2.2.2) : form₂ A t D σ = form₂ A t D σ' := by
  rw [form₂, form₂, h1, h2]
theorem form_add (σ σ' : SetShare) : form₂ A t D (σ + σ') = form₂ A t D σ + form₂ A t D σ' := by
  have := check_add A t D σ σ'
  rw [check_form, check_form, check_form, add_add_add_comm] at this
  exact add_left_cancel this
theorem form_key (δ : Nine) : form₂ A t D ((0, 0, 0, δ, 0), 0) = 0 := by
  rw [form₂]
  exact sum_eq_zero fun j _ => by
    change _ • (0 : Nine) + ∑ a : Fin 9, _ • (0 : Nine) = 0
    simp only [smul_zero, sum_const_zero, add_zero]
theorem form_power (l : Fin (5 * 256)) (δ : Nine) : form₂ A t D (0, 0, 0, 0, Pi.single (.inl l) (Pi.single 7 δ)) = (9 * (D l - 4)) • δ := by
  rw [form₂, sum_eq_single (Sum.inl l) (fun j _ h => ?_) (fun h => absurd (mem_univ _) h)]
  · change _ • (0 : Nine) + ∑ a : Fin 9, _ • (Pi.single (Sum.inl l : Place) (Pi.single 7 δ) : Place → Fin 9 → Nine) (.inl l) a = _
    rw [smul_zero, zero_add, Pi.single_eq_same, sum_eq_single 7 (fun a _ h => by rw [Pi.single_eq_of_ne h, smul_zero])
      (fun h => absurd (mem_univ _) h), Pi.single_eq_same]
    exact congrArg (· • δ) (coef_eight _)
  · change _ • (0 : Nine) + ∑ a : Fin 9, _ • (Pi.single (Sum.inl l : Place) (Pi.single 7 δ) : Place → Fin 9 → Nine) j a = _
    simp only [Pi.single_eq_of_ne h, Pi.zero_apply, smul_zero, sum_const_zero, add_zero]
end Check

attribute [local irreducible] form₂ check product checked
variable {S : Setting} (g : Ctx S)
namespace Ring
variable (p : Ring S)
/-- The same set with other hidden values. -/
abbrev at' (u : SetHid S) : Ring S := { p with hs := u }
/-- What one member adds to the value under the star's message, from its hidden share. -/
def piece (D : Vec 5 Fq) (i : Party S) (σ : SetShare) : Nine :=
  (p.vector i).elim σ.1.2.2.2.1 (fun D' => p.G.check i - form₂ g.A g.t D' σ) + form₂ g.A g.t D σ
theorem check_raw (D i) : check g.A g.t D (p.raw g i) = p.piece g D i (p.hs.2 i) := by
  have k : (p.raw g i).1.2.2.2.1 = (p.vector i).elim (p.hs.2 i).1.2.2.2.1 fun D => p.G.check i - check g.A g.t D (p.bare g i) := rfl
  have z : (p.bare g i).1.2.2.2.1 = 0 := rfl
  have b : (fun D => p.G.check i - check g.A g.t D (p.bare g i)) = fun D => p.G.check i - form₂ g.A g.t D (p.hs.2 i) :=
    funext fun D => by rw [check_form, z, zero_add, form_congr g.A g.t D (σ := p.bare g i) (σ' := p.hs.2 i) rfl rfl]
  rw [check_form, k, b, piece, form_congr g.A g.t D (σ := p.raw g i) (σ' := p.hs.2 i) rfl rfl]
variable {g p}
theorem key_at {D} (e : p.vector p.G.star = some D) (u : SetHid S) : (p.at' u).key g = p.G.check p.G.star +
    (check g.A g.t D p.G.outside + ∑ i ∈ (honest p.G.members).erase p.G.star, p.piece g D i (u.2 i)) -
      ∑ j, product (checked g.A g.t (D - 4 - (p.G.D - 4 - modq g.s.1)) j) • u.1.2.2.2.2 j := by
  rw [key]
  change (p.vector p.G.star).elim _ _ = _
  rw [e, Option.elim_some, others, check_add, check_sum, sum_congr rfl fun i _ => check_raw g (p.at' u) D i, totalAt, check_true]
  exact congrArg₂ (· - ·) rfl (zero_add _)
theorem key_loaded (good : g.Good) (star : p.G.star ∈ honest p.G.members) (h : ∀ i ∈ honest p.G.members, p.vector i = some p.G.D) :
    p.key g = ∑ i ∈ honest p.G.members, p.G.check i + check g.A g.t p.G.D p.G.outside := by
  have s : ∑ i ∈ (honest p.G.members).erase p.G.star, p.piece g p.G.D i (p.hs.2 i) =
      ∑ i ∈ (honest p.G.members).erase p.G.star, p.G.check i := sum_congr rfl fun i hi => by
    rw [piece, h i (mem_of_mem_erase hi), Option.elim_some, sub_add_cancel]
  refine (key_at (h _ star) p.hs).trans ?_
  have z : ∑ j, product (checked g.A g.t (modq g.s.1) j) • p.hs.1.2.2.2.2 j = 0 :=
    sum_eq_zero fun j _ => by rw [checked_key g.A good.short, zero_smul]
  rw [s, sub_sub_cancel, z, sub_zero, ← add_sum_erase _ _ star, add_comm (check _ _ _ _), add_assoc]
theorem key_lift {D} (e : p.vector p.G.star = some D) {i} (hi : i ∈ (honest p.G.members).erase p.G.star) (a : SetShare) {z : Nine}
    (h : ∀ σ, p.piece g D i (σ + a) = p.piece g D i σ + z) (u : SetHid S) :
    (p.at' (u + (0, Pi.single i a))).key g = (p.at' u).key g + z := by
  have t : (u + (0, Pi.single i a)).1 = u.1 := add_zero _
  rw [key_at e, key_at e, t, sum_moved hi (p.piece g D) (f := u.2) (z := z) (fun l hl => ?_) ?_]
  · abel
  · simp only [Prod.snd_add, Pi.add_apply, Pi.single_eq_same, h]
  · simp only [Prod.snd_add, Pi.add_apply, Pi.single_eq_of_ne hl, add_zero]
theorem rare_of (e : Nine → SetHid S) {c : Fq} (hc : c ≠ 0)
    (hf : ∀ u δ, (p.at' (u + e δ)).key g = (p.at' u).key g + c • δ) (κ : Nine) :
    mean (unif (SetHid S)) (fun u => ind ((p.at' u).key g = κ)) ≤ (Fintype.card Nine : ℝ≥0∞)⁻¹ :=
  mean_moved (fun u => (p.at' u).key g) e hc hf κ
theorem key_rare (good : g.Good) (loads : S.loads) (shut : ¬ ∀ i ∈ honest p.G.members, p.vector i = some p.G.D) (κ : Nine) :
    mean (unif (SetHid S)) (fun u => ind ((p.at' u).key g = κ)) ≤ (Fintype.card Nine : ℝ≥0∞)⁻¹ := by
  rcases e : p.vector p.G.star with _ | D
  · have h (u : SetHid S) : (p.at' u).key g = u.1.2.2.2.1 := by
      rw [key]; change (p.vector p.G.star).elim _ _ = _; rw [e]; rfl
    simp only [h]
    exact mean_meets (fun u : SetHid S => u.1.2.2.2.1) (fun u b => ((u.1.1, u.1.2.1, u.1.2.2.1, b, u.1.2.2.2.2), u.2)) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun u => u.1.2.2.2.1) (fun _ _ _ h => h) κ
  by_cases hD : D = p.G.D
  swap
  · obtain ⟨j, hj⟩ : ∃ j, product (checked g.A g.t (D - 4 - (p.G.D - 4 - modq g.s.1)) j) ≠ 0 := by
      by_contra n
      push Not at n
      refine good.alone loads ⟨_, fun x => hD ?_, fun j => product_eq_zero.1 (n j)⟩
      exact unshift x
    refine rare_of (fun δ => ((0, 0, 0, 0, Pi.single j δ), 0)) (neg_ne_zero.2 hj) (fun u δ => ?_) κ
    have x : (u + ((0, 0, 0, 0, Pi.single j δ), 0)).2 = u.2 := add_zero _
    have y : (u + ((0, 0, 0, 0, Pi.single j δ), 0)).1.2.2.2.2 = u.1.2.2.2.2 + Pi.single j δ := rfl
    rw [key_at e, key_at e, x, y]
    simp only [Pi.add_apply, smul_add, sum_add_distrib]
    rw [sum_eq_single j (f := fun l => _ • (Pi.single j δ : Place → Nine) l) (fun l _ h => by rw [Pi.single_eq_of_ne h, smul_zero])
      (fun h => absurd (mem_univ _) h), Pi.single_eq_same, neg_smul, sub_add_eq_sub_sub, ← sub_eq_add_neg]
  obtain ⟨i, hi, ne⟩ : ∃ i ∈ honest p.G.members, p.vector i ≠ some p.G.D := by
    by_contra n
    push Not at n
    exact shut n
  have hi' : i ∈ (honest p.G.members).erase p.G.star := mem_erase.2 ⟨fun x => ne (x ▸ hD ▸ e), hi⟩
  rcases e' : p.vector i with _ | D'
  · refine rare_of (fun δ => (0, Pi.single i ((0, 0, 0, δ, 0), 0))) one_ne_zero
      (fun u δ => key_lift e hi' _ (fun σ => ?_) u) κ
    rw [piece, piece, e', Option.elim_none, Option.elim_none, form_add, form_key, add_zero, one_smul, add_right_comm]
    rfl
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (show D ≠ D' from fun x => ne (by rw [e', ← x, hD]))
  have nine : (9 : Fq) ≠ 0 := by decide +kernel
  refine rare_of (fun δ => (0, Pi.single i (0, 0, 0, 0, Pi.single (.inl l) (Pi.single 7 δ)))) (mul_ne_zero nine (sub_ne_zero.2 hl))
    (fun u δ => key_lift e hi' _ (fun σ => ?_) u) κ
  rw [piece, piece, e', Option.elim_some, Option.elim_some, form_add, form_add, form_power, form_power,
    show 9 * (D l - D' l) = 9 * (D l - 4) - 9 * (D' l - 4) by ring, sub_smul]
  abel
end Ring
end DealtWrap.Protocol
