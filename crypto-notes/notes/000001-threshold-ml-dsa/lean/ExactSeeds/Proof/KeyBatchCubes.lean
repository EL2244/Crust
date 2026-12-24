import ExactSeeds.Statement.KeyBatch
import ExactSeeds.Proof.LinesFill
/-! # Digits from cubes, and places in order -/
noncomputable section
namespace ExactSeeds.Proof.KeyBatch
open Classical Finset ExactSeeds.Lines ExactSeeds.KeyBatch
open Common hiding shown
open scoped BigOperators ENNReal

/-! ## Cubes -/

theorem primeQ : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
attribute [local instance] primeQ
/-- The digit as an element of `{0, 1, 2}`. -/
def code (a : Fq) : Fin 3 := .ofNat _ (digitOf a).val
/-- The residue with the cube `u` and the digit `τ`. -/
def build (u : Fq) (τ : Fin 3) : Fq := root u * 949247 ^ (τ.val + 2)

theorem unit_cube (τ : Fin 3) : ((949247 : Fq) ^ (τ.val + 2)) ^ 3 = 1 := by revert τ; decide +kernel
theorem root_cube {a : Fq} (h : a ^ 3 ≠ 0) : root (a ^ 3) ^ 3 = a ^ 3 := by
  have e : a ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one (ne_zero_pow (by norm_num) h)
  rw [root, ← pow_mul, ← pow_mul, show 3 * (1862315 * 3) = 3 + (q - 1) * 2 by norm_num [q], pow_add, pow_mul, e, one_pow, mul_one]
theorem root_ne {a : Fq} (h : a ^ 3 ≠ 0) : root (a ^ 3) ≠ 0 := fun z => h (by
  rw [← root_cube h, z, zero_pow three_ne_zero])
theorem build_cube {a : Fq} (h : a ^ 3 ≠ 0) (τ : Fin 3) : build (a ^ 3) τ ^ 3 = a ^ 3 := by
  rw [build, mul_pow, root_cube h, unit_cube, mul_one]
theorem digitOf_build {a : Fq} (h : a ^ 3 ≠ 0) (τ : Fin 3) : digitOf (build (a ^ 3) τ) = τ.val := by
  have e (w : Fq) : (root (a ^ 3))⁻¹ * (root (a ^ 3) * w) - (root (a ^ 3))⁻¹ ^ 2 * (root (a ^ 3) * w) ^ 2 = w - w ^ 2 := by
    rw [← mul_pow, inv_mul_cancel_left₀ (root_ne h)]
  rw [digitOf, build_cube h, build, e, ← eq_sub_iff_add_eq', inv_mul_eq_iff_eq_mul₀ (by decide +kernel)]
  revert τ; decide +kernel
theorem code_build {a : Fq} (h : a ^ 3 ≠ 0) (τ : Fin 3) : code (build (a ^ 3) τ) = τ := by
  rw [code, digitOf_build h]
  revert τ; decide +kernel
theorem exists_build {a : Fq} (h : a ^ 3 ≠ 0) : ∃ τ, build (a ^ 3) τ = a := by
  obtain ⟨w, hw⟩ : ∃ w, a = root (a ^ 3) * w := ⟨_, (mul_inv_cancel_left₀ (root_ne h) a).symm⟩
  have one : w ^ 3 = 1 := mul_left_cancel₀ h (by conv_rhs => rw [mul_one, hw, mul_pow, root_cube h])
  have s : (949247 : Fq) ^ 2 + 949247 + 1 = 0 := by decide +kernel
  have u : (949247 : Fq) ^ 3 = 1 := by decide +kernel
  have : (w - 949247 ^ 2) * ((w - 949247 ^ 3) * (w - 949247 ^ 4)) = 0 := by
    rw [show (949247 : Fq) ^ 4 = 949247 by decide +kernel, u]
    linear_combination one - (w - 1) * w * s + (w - 1) * u
  simp only [mul_eq_zero, sub_eq_zero] at this
  rcases this with e | e | e
  exacts [⟨0, (hw.trans (congrArg _ e)).symm⟩, ⟨1, (hw.trans (congrArg _ e)).symm⟩, ⟨2, (hw.trans (congrArg _ e)).symm⟩]
theorem build_zero (τ : Fin 3) : build 0 τ = 0 := by rw [build, root, zero_pow (by norm_num), zero_mul]
theorem build_code (a : Fq) : build (a ^ 3) (code a) = a := by
  by_cases h : a ^ 3 = 0
  · rw [h, build_zero, (pow_eq_zero_iff three_ne_zero).1 h]
  · obtain ⟨τ, e⟩ := exists_build h
    rw [← congrArg code e, code_build h, e]
theorem digitOf_eq {a : Fq} (h : a ^ 3 ≠ 0) : digitOf a = (code a).val := by
  conv_lhs => rw [← build_code a, digitOf_build h]
theorem cube_whole : Whole (fun a : Fq => a ^ 3) (· ≠ 0) code build :=
  ⟨fun a _ => build_code a, fun _ τ h => build_cube h τ, fun _ τ h => code_build h τ⟩
theorem cube_ne (a : Fq) : a ^ 3 ≠ 0 ↔ a ≠ 0 := by simp

/-! ## Ranks -/

variable {α β : Type} {n : ℕ}
theorem rank_zero (K : Fin (n + 1) → Prop) : rank K 0 = 0 := by simp [rank]
theorem rank_succ (K : Fin (n + 1) → Prop) (l : Fin n) :
    rank K l.succ = rank (fun i => K i.succ) l + if K 0 then 1 else 0 := by
  have := card_succ fun k => k < l.succ ∧ K k
  simp only [Fin.succ_lt_succ_iff, Fin.succ_pos, true_and] at this
  unfold rank
  convert this
theorem marked_rank (K : Fin n → Prop) (v : Fin n → β) {l : Fin n} (h : K l) : (marked K v)[rank K l]? = some (v l) := by
  induction n with
  | zero => exact l.elim0
  | succ n ih =>
    rw [marked_succ]
    cases l using Fin.cases with
    | zero => rw [rank_zero, if_pos h]; rfl
    | succ l =>
      rw [rank_succ]
      split_ifs
      exacts [ih (fun i => K i.succ) (fun i => v i.succ) h, ih (fun i => K i.succ) (fun i => v i.succ) h]
theorem exists_rank (K : Fin n → Prop) [d : DecidablePred K] {k : ℕ} (h : k < #{i | K i}) : ∃ l, K l ∧ rank K l = k := by
  obtain rfl : d = fun _ => propDecidable _ := Subsingleton.elim _ _
  induction n generalizing k with
  | zero => simp at h
  | succ n ih =>
    rw [card_succ] at h
    by_cases z : K 0
    · rw [if_pos z] at h
      cases k with
      | zero => exact ⟨0, z, rank_zero K⟩
      | succ k =>
        obtain ⟨l, a, b⟩ := ih (fun i => K i.succ) (k := k) (by omega)
        exact ⟨l.succ, a, by rw [rank_succ, b, if_pos z]⟩
    · rw [if_neg z] at h
      obtain ⟨l, a, b⟩ := ih (fun i => K i.succ) h
      exact ⟨l.succ, a, by rw [rank_succ, b, if_neg z]; rfl⟩
theorem rank_inj {K : Fin n → Prop} {l l' : Fin n} (h : K l) (h' : K l') (e : rank K l = rank K l') : l = l' :=
  Option.some.inj ((marked_rank K id h).symm.trans (e ▸ marked_rank K id h'))
theorem marked_map (K : Fin n → Prop) (v : Fin n → α) (f : α → β) : marked K (fun i => f (v i)) = (marked K v).map f := by
  induction n with
  | zero => simp [marked]
  | succ n ih => rw [marked_succ, marked_succ, ih]; split_ifs <;> rfl
theorem getD_marked [Zero α] [Zero β] (K : Fin n → Prop) (v : Fin n → α) (f : α → β) (z : f 0 = 0) (k : ℕ) :
    (marked K fun i => f (v i)).getD k 0 = f ((marked K v).getD k 0) := by
  rw [marked_map, ← z, List.getD_map]
theorem getD_cases [Zero α] (K : Fin n → Prop) (v : Fin n → α) (k : ℕ) :
    (marked K v).getD k 0 = 0 ∨ ∃ i, (marked K v).getD k 0 = v i := by
  rw [show marked K v = (marked K id).map v from marked_map K id v, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (marked K id)[k]? with
  | none => exact .inl rfl
  | some i => exact .inr ⟨i, rfl⟩

/-! ## Draws given what shows -/

/-- Given what shows, the code of each kept draw may be drawn again. -/
theorem mean_again {γ τ ι : Type} {sh : α → τ} {keep : τ → Prop} {code : α → γ} {build : τ → γ → α} (W : Whole sh keep code build)
    [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ] [Fintype ι] [DecidableEq ι] (G : (ι → τ) → (ι → α) → ℝ≥0∞) :
    (mean (unif (ι → α)) fun s => G (fun i => sh (s i)) s) = mean (unif (ι → α)) fun s => mean (unif (ι → γ)) fun y =>
      G (fun i => sh (s i)) fun i => if keep (sh (s i)) then build (sh (s i)) (y i) else s i := by
  have e := mean_unif_equiv (W.swap (ι := ι)).toPerm fun x => G (fun i => sh (x.1 i)) x.1
  rw [mean_unif_prod, mean_unif_prod] at e
  simp only [mean_const] at e
  rw [← e]
  refine congrArg _ (funext fun s => congrArg _ (funext fun y => congrArg (G · _) (funext fun i => ?_)))
  by_cases h : keep (sh (s i)) <;> simp [h, W.shows]
/-- Uniform values stay uniform if some give way to fresh uniform values, each of which serves once. -/
theorem mean_merge {γ ι J : Type} [Fintype γ] [Nonempty γ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (use : ι → Option J) (once : ∀ l l' j, use l = some j → use l' = some j → l = l') (G : (ι → γ) → ℝ≥0∞) :
    (mean (unif (J → γ)) fun κ => mean (unif (ι → γ)) fun y => G fun l => (use l).elim (y l) κ) = mean (unif (ι → γ)) G := by
  have hσ : Function.Involutive fun x : (J → γ) × (ι → γ) =>
      (fun j => if h : ∃ l, use l = some j then x.2 h.choose else x.1 j, fun l => (use l).elim (x.2 l) x.1) := fun x => by
    refine Prod.ext (funext fun j => ?_) (funext fun l => ?_) <;> dsimp only
    · split_ifs with h
      · rw [h.choose_spec]; rfl
      · rfl
    · cases e : use l with
      | none => rfl
      | some j =>
        have h : ∃ l, use l = some j := ⟨l, e⟩
        rw [Option.elim_some, dif_pos h, once _ _ _ h.choose_spec e]
  have e := mean_unif_equiv hσ.toPerm fun x => G x.2
  rw [mean_unif_prod, mean_unif_prod] at e
  simp only [mean_const] at e
  exact e
end ExactSeeds.Proof.KeyBatch
