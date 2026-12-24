import ExactSeeds.Proof.KeyBatchPlain
/-! # The distribution of key generation, and its residues given the openings and the key -/
noncomputable section
namespace ExactSeeds.Proof.KeyBatch
open Classical Finset ExactSeeds.Lines ExactSeeds.KeyBatch
open Common hiding shown
open scoped BigOperators ENNReal
variable {c g : ℕ}

/-! ## Changes of variables -/

/-- The bits of the seed and its bytes. -/
def rhoEquiv : (Fin 32 → Fin 8 → Bit) ≃ Rho where
  toFun := rhoOf
  invFun rho i e := bit (rho i) e
  left_inv b := funext fun i => funext fun e => by
    have : number (b i) < 256 := num_lt 8 _
    show bit (number (b i) % 256) e = _
    rw [Nat.mod_eq_of_lt this]
    simp [number, bit_num, below]
  right_inv rho := funext fun i => Fin.ext (by
    show (num 8 fun e => if h : e < 8 then bit (rho i) e else 0) % 256 = _
    rw [num_congr (y := bit (rho i)) fun e he => dif_pos he, num_bit]
    have := (rho i).2
    omega)
/-- What opens of the values `r` that lines modulo `p` hide. -/
def tops {n : ℕ} (r : Fin n → Fp) (i : Fin n) : Option ℕ := shown 0 ((r i).val + 3)
/-- These values, from what opens and from a value under 61 at each dropped line. -/
def lift {n : ℕ} (top : Fin n → Option ℕ) (low : Fin n → Fin 61) (i : Fin n) : Fp := (top i).elim ((low i).val : Fp) fun h => h - 3
/-- The residues, from the openings, the digits and these values. -/
def rebuild (o : Early c g) (rho : Rho) (τ : Fin c → ℕ) (r : Fin (g * 5) → Fp) : Residues c g :=
  ⟨fun l => root (o.cube l) * 949247 ^ (τ l + 2), fun j => packed (coef o.cube fun l => τ l) j - o.diff j,
    fun i => coef o.cube (fun l => (τ l : Fp)) i + 4 - r i, fun i e => bit (rho i) e⟩
/-- A test on openings, seed, key and residues, as a function of digits and hidden values. -/
def onDigits (φ : Early c g → Rho → Option Pair → Residues c g → ℝ≥0∞) (o : Early c g) (rho : Rho) (τ : Fin c → Fin 3)
    (r : Fin (g * 5) → Fp) : ℝ≥0∞ := φ o rho (o.gives (keyAt o τ)) (rebuild o rho (fun l => τ l) r)

theorem mean_real (φ : Early c g → Rho → Option Pair → Residues c g → ℝ≥0∞) :
    (mean (draw c g) fun ξ => φ (earlyBy ξ) (rhoOf ξ.bits) (keyBy ξ) ξ) =
    mean (unif (Fin c → Fq)) fun a => mean (unif (Fin g → Fq)) fun D => mean (unif (Fin (g * 5) → Fp)) fun r =>
      mean (unif Rho) fun rho => onDigits φ ⟨(a · ^ 3), D, tops r⟩ rho (fun l => code (a l)) r := by
  simp only [draw, mean_bind', mean_pure']
  refine congrArg _ (funext fun a => Eq.symm ?_)
  refine (mean_unif_equiv (Equiv.subLeft fun j : Fin g => packed (value a ·) j) _).symm.trans (congrArg _ (funext fun x => ?_))
  refine (mean_unif_equiv (Equiv.subLeft fun i : Fin (g * 5) => (value a i : Fp) + 4) _).symm.trans
    (congrArg _ (funext fun y => ?_))
  refine (mean_unif_congr rhoEquiv _).symm.trans (congrArg _ (funext fun b => ?_))
  have o : (⟨(a · ^ 3), Equiv.subLeft (fun j : Fin g => packed (value a ·) j) x,
      tops (Equiv.subLeft (fun i : Fin (g * 5) => (value a i : Fp) + 4) y)⟩ : Early c g) = earlyBy ⟨a, x, y, b⟩ := by
    rw [earlyBy, Early.mk.injEq]
    exact ⟨rfl, rfl, rfl⟩
  rw [onDigits, o]
  refine congrArg (φ _ _ _) ?_
  rw [rebuild, Residues.mk.injEq]
  refine ⟨funext fun l => build_code _, funext fun j => ?_, funext fun i => ?_, rhoEquiv.left_inv b⟩
  · rw [funext (coef_eq _ _)]
    exact sub_sub_cancel _ _
  · rw [coef_eq]
    exact sub_sub_cancel _ _
theorem onDigits_congr (φ) (o : Early c g) (rho r) {τ τ' : Fin c → Fin 3} (h : ∀ l, o.cube l ≠ 0 → τ l = τ' l) :
    onDigits φ o rho τ r = onDigits φ o rho τ' r := by
  have e {R : Type} [Ring R] : coef o.cube (fun l => ((τ l).val : R)) = coef o.cube fun l => ((τ' l).val : R) :=
    coef_congr _ fun l k => by rw [h l k]
  have e' : (fun l => build (o.cube l) (τ l)) = fun l => build (o.cube l) (τ' l) := funext fun l => by
    by_cases k : o.cube l = 0
    · rw [k, build_zero, build_zero]
    · rw [h l k]
  simp only [build] at e'
  simp only [onDigits, keyAt, rebuild, pair_congr _ h, e, e']
/-- Given the cubes, the digits are uniform. -/
theorem mean_cubes (H : (Fin c → Fq) → (Fin c → Fin 3) → ℝ≥0∞) (h : ∀ u τ τ', (∀ l, u l ≠ 0 → τ l = τ' l) → H u τ = H u τ') :
    (mean (unif (Fin c → Fq)) fun a => H (a · ^ 3) fun l => code (a l)) =
      mean (unif (Fin c → Fq)) fun a => mean (unif (Fin c → Fin 3)) (H (a · ^ 3)) :=
  (mean_again cube_whole fun u a => H u fun l => code (a l)).trans (congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    h _ _ _ fun _ k => (congrArg code (if_pos k)).trans (code_build k _))))
theorem dropped_iff (r : Fp) : shown 0 (r.val + 3) = none ↔ r.val < 61 := by
  unfold shown
  split_ifs <;> simp <;> omega
theorem low_whole : Whole (fun r : Fp => shown 0 (r.val + 3)) (· = none) (fun r => (Fin.ofNat 61 r.val)) fun _ y => (y.val : Fp) where
  back r h := by
    show ((r.val % 61 : ℕ) : Fp) = r
    rw [Nat.mod_eq_of_lt ((dropped_iff r).1 h), ZMod.natCast_zmod_val]
  shows r y h := h.symm ▸ (dropped_iff _).2 (by rw [ZMod.val_cast_of_lt (by omega)]; exact y.2)
  codes r y _ := Fin.ext (by
    show (y.val : Fp).val % 61 = y
    rw [ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt y.2])
/-- Given what opens, the value at a dropped line is uniform under 61. -/
theorem mean_tops {n : ℕ} (G : (Fin n → Option ℕ) → (Fin n → Fp) → ℝ≥0∞) : (mean (unif (Fin n → Fp)) fun r => G (tops r) r) =
    mean (unif (Fin n → Fp)) fun r => mean (unif (Fin n → Fin 61)) fun low => G (tops r) (lift (tops r) low) := by
  refine (mean_again low_whole G).trans (congrArg _ (funext fun r => congrArg _ (funext fun low =>
    congrArg (G _) (funext fun i => ?_))))
  unfold lift tops
  cases e : shown 0 ((r i).val + 3) with
  | none => exact if_pos rfl
  | some h =>
    rw [if_neg nofun, (shown_some e).2]
    simp

/-! ## The digits that the key fixes -/

/-- The key from the digits of its coefficients. -/
def keyFor (κ : Fin (5 * 256 + 6 * 256) × Bool → Fin 3) : Pair :=
  (fun i => coefficient (κ (i.castAdd _, false), κ (i.castAdd _, true)),
    fun i => coefficient (κ (i.natAdd _, false), κ (i.natAdd _, true)))
theorem mean_key (G : Pair → ℝ≥0∞) :
    mean Stock.key G = mean (unif (Fin (5 * 256 + 6 * 256) × Bool → Fin 3)) fun κ => G (keyFor κ) := by
  simp only [Stock.key, mean_bind', mean_pure', mean_boxInt]
  rw [← mean_unif_append (5 * 256) (6 * 256) fun a b => G (fun i => coefficient (a i), fun i => coefficient (b i)),
    ← mean_unif_congr ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.boolArrowEquivProd (Fin 3)))]
  rfl
theorem append_get {α : Type} (m n : ℕ) (y : Fin (m + n) → α) (k : ℕ) :
    (List.ofFn (fun i => y (i.castAdd n)) ++ List.ofFn fun i => y (i.natAdd m))[k]? =
      if h : k < m + n then some (y ⟨k, h⟩) else none := by
  rw [← List.ofFn_fin_append, Fin.append_castAdd_natAdd, List.getElem?_ofFn]
/-- The digit of the key that cube `l` serves. -/
def serves (o : Early c g) (l : Fin c) : Option (Fin (5 * 256 + 6 * 256) × Bool) :=
  if h : o.cube l ≠ 0 ∧ ∃ h : rank (o.cube · ≠ 0) l / 2 < g * 5, o.top ⟨_, h⟩ ≠ none then
    if k : rank (o.top · ≠ none) ⟨_, h.2.1⟩ < 5 * 256 + 6 * 256 then some (⟨_, k⟩, rank (o.cube · ≠ 0) l % 2 ≠ 0) else none
  else none
theorem fixed_eq (o : Early c g) (κ) (l : Fin c) : o.fixed (keyFor κ) l = (serves o l).map fun j => (κ j).val := by
  have e (τ : Fin 3 × Fin 3) : (coefficient τ + 4).toNat / 3 = τ.1 ∧ (coefficient τ + 4).toNat % 3 = τ.2 := by
    revert τ; decide
  unfold Early.fixed serves
  dsimp only
  split
  · rw [show ∀ k, (List.ofFn (keyFor κ).1 ++ List.ofFn (keyFor κ).2)[k]? = _ from
      append_get (5 * 256) (6 * 256) fun m => coefficient (κ (m, false), κ (m, true))]
    split_ifs with k <;> simp only [Option.map_some, Option.map_none, e, k, ne_eq, not_true, not_false_eq_true,
      decide_true, decide_false]
  · rfl
theorem serves_once (o : Early c g) (l l' : Fin c) (j) (h : serves o l = some j) (h' : serves o l' = some j) : l = l' := by
  unfold serves at h h'
  split_ifs at h h' with a b a' b'
  obtain ⟨e, e'⟩ := Prod.mk.inj (Option.some.inj (h.trans h'.symm))
  have half := congrArg Fin.val (rank_inj (K := (o.top · ≠ none)) a.2.2 a'.2.2 (congrArg Fin.val e))
  have odd := decide_eq_decide.1 e'
  exact rank_inj (K := (o.cube · ≠ 0)) a.1 a'.1 (by simp only at half; omega)
theorem keyAt_merge {o : Early c g} (full : o.Full) (κ) (y : Fin c → Fin 3) :
    keyAt o (fun l => (serves o l).elim (y l) κ) = keyFor κ := by
  have e (m : Fin (5 * 256 + 6 * 256)) :
      (marked (o.top · ≠ none) fun i => coefficient (pair o.cube (fun l => (serves o l).elim (y l) κ) i)).getD m 0 =
        coefficient (κ (m, false), κ (m, true)) := by
    obtain ⟨i, kept, at_m⟩ := exists_rank (o.top · ≠ none) (k := m) (m.2.trans_le full.2)
    have one (b : Bool) : (marked (o.cube · ≠ 0) fun l => (serves o l).elim (y l) κ).getD (2 * i + b.toNat) 0 = κ (m, b) := by
      obtain ⟨l, a, k⟩ := exists_rank (o.cube · ≠ 0) (k := 2 * i + b.toNat) 
        (lt_of_lt_of_le (by have := i.2; have := b.toNat_le; omega) full.1)
      have half : rank (o.cube · ≠ 0) l / 2 = i := by have := b.toNat_le; omega
      have s : serves o l = some (m, b) := by
        have e : (⟨_, half ▸ i.2⟩ : Fin (g * 5)) = i := Fin.ext half
        rw [serves, dif_pos ⟨a, half ▸ i.2, by rwa [e]⟩, dif_pos (by rw [e, at_m]; exact m.2)]
        refine congrArg some (Prod.ext (Fin.ext ((congrArg _ e).trans at_m)) ?_)
        dsimp only
        rw [k]
        cases b <;> simp
      rw [List.getD_eq_getElem?_getD, ← k, marked_rank (o.cube · ≠ 0) _ a, s]
      rfl
    rw [List.getD_eq_getElem?_getD, ← at_m, marked_rank (o.top · ≠ none) _ kept]
    exact congrArg coefficient (Prod.ext (one false) (one true))
  rw [keyAt, lay_eq]
  exact Prod.ext (funext fun i => e (i.castAdd _)) (funext fun i => e (i.natAdd _))
/-- Uniform digits give a key with the standard's distribution, and the other digits are uniform given the key. -/
theorem mean_digits (o : Early c g) (ψ : Option Pair → (Fin c → ℕ) → ℝ≥0∞) :
    (mean (unif (Fin c → Fin 3)) fun τ => ψ (o.gives (keyAt o τ)) fun l => τ l) = mean Stock.key fun s =>
      mean (unif (Fin c → Fin 3)) fun y => ψ (o.gives s) fun l => ((o.gives s).bind (o.fixed · l)).getD (y l) := by
  unfold Early.gives
  by_cases full : o.Full
  · simp only [if_pos full, Option.bind_some]
    rw [mean_key, ← mean_merge (serves o) (serves_once o)]
    refine congrArg _ (funext fun κ => congrArg _ (funext fun y => ?_))
    rw [keyAt_merge full]
    refine congrArg _ (funext fun l => ?_)
    rw [fixed_eq]
    dsimp only
    cases serves o l <;> rfl
  · simp only [if_neg full, mean_const]
    rfl

/-! ## The joint distribution -/

theorem mean_redraw (φ : Early c g → Rho → Option Pair → Residues c g → ℝ≥0∞) :
    (mean (draw c g) fun ξ => φ (earlyBy ξ) (rhoOf ξ.bits) (keyBy ξ) ξ) = mean (openings c g) fun o => mean (unif Rho) fun rho =>
      mean Stock.key fun s => mean (redraw o rho (o.gives s)) (φ o rho (o.gives s)) := by
  rw [mean_real, mean_cubes (fun u τ => mean (unif (Fin g → Fq)) fun D => mean (unif (Fin (g * 5) → Fp)) fun r =>
    mean (unif Rho) fun rho => onDigits φ ⟨u, D, tops r⟩ rho τ r) fun u τ τ' h => by
      simp only [fun D r rho => onDigits_congr φ ⟨u, D, tops r⟩ rho r h]]
  simp only [openings, draw, redraw, mean_map', mean_bind', mean_pure', mean_const, mean_comm (unif (Fin c → Fin 3))]
  refine congrArg _ (funext fun a => congrArg _ (funext fun D => ?_))
  refine (mean_tops fun top r => mean (unif Rho) fun rho => mean (unif (Fin c → Fin 3)) fun τ =>
    onDigits φ ⟨(a · ^ 3), D, top⟩ rho τ r).trans (congrArg _ (funext fun r => ?_))
  rw [mean_comm]
  refine congrArg _ (funext fun rho => ?_)
  rw [mean_comm]
  refine (mean_digits ⟨(a · ^ 3), D, tops r⟩ fun key τ => mean (unif (Fin (g * 5) → Fin 61)) fun low =>
    φ _ rho key (rebuild ⟨(a · ^ 3), D, tops r⟩ rho τ (lift (tops r) low))).trans (congrArg _ (funext fun s => ?_))
  exact mean_comm ..
end ExactSeeds.Proof.KeyBatch

namespace ExactSeeds.Proof
open Common ExactSeeds.KeyBatch KeyBatch
theorem keySpoil : Spoil := fun _ _ E rule h => ext_mean fun φ => by
  have e := mean_redraw fun o rho key ξ => mean (rule ξ) fun T => φ (o.close E rho key, key.map sharings, ξ, T)
  simp only [mean_bind', mean_pure']
  rw [← e]
  exact congrArg _ (funext fun ξ => mean_congr _ fun T hT => by rw [opened_eq (h ξ T hT), key_eq (h ξ T hT)])
theorem keyBatchLaw : Law := fun c g E rule h => ext_mean fun φ => by
  have e := congrArg (mean · fun y => φ (y.1, y.2.1)) (keySpoil c g E rule h)
  simpa only [mean_bind', mean_pure', mean_const] using e
end ExactSeeds.Proof
