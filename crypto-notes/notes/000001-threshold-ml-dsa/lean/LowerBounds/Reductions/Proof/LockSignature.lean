import LowerBounds.Reductions.Proof.LockSpace
/-! # The length of a lock for each signature, by slices -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
noncomputable section
namespace LowerBounds.Reductions
open Common Finset Classical
variable {F : Type} [Field F] [Fintype F] {m r k : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem share_pi (W : Fin m → Finset F) : share (Fintype.piFinset W) = (∏ l, #(W l) : ℕ) / (Fintype.card F : ℝ) ^ m := by
  rw [share, Fintype.card_piFinset]

theorem share_compl (S : Finset (Fin m → F)) : share Sᶜ = 1 - share S := by
  have : (0 : ℝ) < Fintype.card F ^ m := by positivity
  rw [share, share, card_compl, Nat.cast_sub (card_le_univ _), Fintype.card_fun, Fintype.card_fin]
  push_cast; field_simp

/-- Fix the last `r` values at the point where the lock releases most often. -/
theorem slice (L : Lock F (m + r) I J K) (W : Fin (m + r) → Finset F) (hD : L.Degree 1) (hk : 0 < k)
    (hW : ∀ x, ¬ (∀ l, x l ∈ W l) → k ≤ L.gap x) (G : Finset (Fin (m + r) → F)) (hG : ∀ x ∈ G, L.gap x = 0) :
    ∃ U B : Finset (Fin m → F), U ⊆ Fintype.piFinset (fun l => W (l.castAdd r)) ∧
      share B = 1 - share (Fintype.piFinset fun l : Fin m => W (l.castAdd r)) ∧
      share G ≤ share (Fintype.piFinset fun l => W (l.natAdd m)) * share U ∧ ∀ a v : Fin m → F,
      (k : ℝ) * min (#{t : F | a + t • v ∈ U} : ℝ) #{t : F | a + t • v ∈ B} ≤ Fintype.card I := by
  let U : (Fin r → F) → Finset (Fin m → F) := fun ρ => {a | L.gap (Fin.append a ρ) = 0}
  have pass : ∀ x, L.gap x = 0 → ∀ l, x l ∈ W l := fun x hx => by_contra fun h => by have := hW x h; omega
  obtain ⟨ρ, -, hρ⟩ := exists_max_image univ (fun ρ => #(U ρ)) univ_nonempty
  refine ⟨U ρ, _, fun a ha => Fintype.mem_piFinset.2 fun l => ?_, share_compl _, ?_, fun a v => ?_⟩
  · simpa using pass _ (mem_filter.1 ha).2 (l.castAdd r)
  · have : #G ≤ #(Fintype.piFinset fun l : Fin r => W (l.natAdd m)) * #(U ρ) := by
      refine (card_le_card_of_injOn (t := (Fintype.piFinset fun l : Fin r => W (l.natAdd m)).sigma U)
        (fun x => ⟨fun l => x (l.natAdd m), fun l => x (l.castAdd r)⟩) (fun x hx => ?_) fun x _ y _ e => ?_).trans ?_
      · refine mem_sigma.2 ⟨Fintype.mem_piFinset.2 fun l => pass x (hG x hx) _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        rw [← hG x hx]; exact congrArg _ Fin.append_castAdd_natAdd
      · obtain ⟨e1, e2⟩ := Sigma.mk.inj e
        exact funext (Fin.addCases (congrFun (eq_of_heq e2)) (congrFun e1))
      · rw [card_sigma]; exact sum_le_card_nsmul _ _ _ fun σ _ => hρ σ (mem_univ _)
    rw [share, share, share, div_mul_div_comm, ← pow_add, add_comm r]
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
  · have e : ∀ t : F, Fin.append a ρ + t • Fin.append v 0 = Fin.append (a + t • v) ρ := fun t =>
      funext (Fin.addCases (fun l => by simp) fun l => by simp)
    have := lockOnLine F _ I J K L 1 0 k (Fin.append a ρ) (Fin.append v 0) {t | a + t • v ∈ U ρ}
      {t | a + t • v ∈ (Fintype.piFinset fun l => W (l.castAdd r))ᶜ} hD
      (fun t ht => by rw [e]; exact (mem_filter.1 (mem_filter.1 ht).2).2.le)
      fun t ht => by
        rw [e]
        refine hW _ fun h => mem_compl.1 (mem_filter.1 ht).2 (Fintype.mem_piFinset.2 fun l => ?_)
        simpa using h (l.castAdd r)
    rw [Nat.sub_zero, one_mul] at this
    exact_mod_cast this

theorem ratio_le {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) : (a : ℝ) / b ≤ c / d := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast h

theorem lockPerSignature : LockPerSignature := fun I J K _ _ _ L W hD hc hW => by
  have mG : ∀ x, x ∈ ({x | L.gap x = 0} : Finset _) ↔ L.gap x = 0 := mem_set _
  generalize ({x | L.gap x = 0} : Finset _) = G at mG ⊢
  obtain ⟨U, B, hU, sB, h1, h2⟩ := slice (m := 1553) (r := 1263) L W hD (by norm_num) hW G fun x hx => (mG x).1 hx
  have s1 : share (Fintype.piFinset fun l : Fin 1553 => W (l.castAdd 1263)) ≤ (5002 : ℕ) / (10000 : ℕ) := by
    have : ∏ l : Fin 1553, #(W (l.castAdd 1263)) ≤ 8377281 ^ 1280 * 8373856 ^ 273 := by
      refine (prod_le_prod' fun l _ => hc (l.castAdd 1263)).trans_eq ?_
      refine (Fin.prod_univ_add (a := 1280) (b := 273) fun l => if l.val < 1280 then q - 3136 else q - 6561).trans ?_
      rw [prod_congr rfl fun l _ => if_pos (show (Fin.castAdd 273 l).val < 1280 from l.2),
        prod_congr rfl fun l _ => if_neg (show ¬ (Fin.natAdd 1280 l).val < 1280 from Nat.not_lt.2 (Nat.le_add_right _ _)),
        prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
      rfl
    rw [share_pi, ZMod.card, ← Nat.cast_pow]
    exact ratio_le (by positivity) (by norm_num) ((Nat.mul_le_mul_right _ this).trans (by decide +kernel))
  have s2 : share (Fintype.piFinset fun l : Fin 1263 => W (l.natAdd 1553)) ≤ (372 : ℕ) / (1000 : ℕ) := by
    have : ∏ l : Fin 1263, #(W (l.natAdd 1553)) ≤ 8373856 ^ 1263 := by
      refine (prod_le_prod' fun l _ => (hc (l.natAdd 1553)).trans_eq (if_neg (show ¬ 1553 + l.val < 1280 by omega))).trans_eq ?_
      rw [prod_const, card_univ, Fintype.card_fin]
      rfl
    rw [share_pi, ZMod.card, ← Nat.cast_pow]
    exact ratio_le (by positivity) (by norm_num) ((Nat.mul_le_mul_right _ this).trans (by decide +kernel))
  have u0 : 0 ≤ share U := by rw [share]; positivity
  have u1 : share U ≤ share (Fintype.piFinset fun l : Fin 1553 => W (l.castAdd 1263)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hU) (by positivity)
  have g := h1.trans (mul_le_mul_of_nonneg_right s2 u0)
  generalize share (Fintype.piFinset fun l : Fin 1553 => W (l.castAdd 1263)) = p at *
  replace g : share G ≤ _ := g
  generalize share G = s at g ⊢
  push_cast at s1 g h2
  rcases le_or_gt (share U) (4 / 10) with c | c
  · obtain ⟨a, v, h⟩ := exists_line_uneven (G := U) (B := B) (by linarith)
    have := h2 a v
    have d : 1 / (4 * (share B - share U)) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [ZMod.card] at h
    simp only [q, Nat.cast_ofNat] at h ⊢
    linarith
  · obtain ⟨a, v, h⟩ := exists_line U B
    have := h2 a v
    have h5 : √((8380417 : ℝ) / 2) ≤ 2048 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h6 : share U - 4 / 10000 ≤ min (share U) (share B) := le_min (by linarith) (by linarith)
    rw [ZMod.card] at h
    simp only [q, Nat.cast_ofNat] at h ⊢
    linarith

end LowerBounds.Reductions
