import Refine.GlazeNamed.Proof.Own.Rows
import Refine.GlazeNamed.Proof.Game.Programs
import Refine.GlazeNamed.Proof.Game.Answer
/-! # The key check of the game is the program of the crate -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical Finset
open Common (Pair)
open Fips204 (R)
open Mldsa (intProduct)
open _root_.JointTest (polyMul conjugate)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

/-- What the check reads of the game's row. -/
def checkRow (σ : Row) : Listed.Row :=
  { l := 5, k := 6, tau := 49, spread := 4476, b := σ.b, half := σ.fixedHalf, v₁ := σ.reduced 0, v₂ := σ.reduced 2, v₀ := σ.reduced 1
    scale := σ.fixedScale, smooth := 1183 }
theorem rows_fixed : ∀ σ ∈ rows, Glaze.scale σ.bt = σ.fixedScale ∧ ∀ b, varOf σ b = σ.reduced b := by decide +kernel
theorem rowOf_eq {r d σ} (h : Prints r σ) (hσ : σ ∈ rows) (D : Derives r d) : Listed.rowOf d = checkRow σ := by
  obtain ⟨-, b, -, -, -, -, -, vars⟩ := h.derived hσ D
  obtain ⟨f, -, -, -, -, -, -, -, -, fb, -⟩ := h.fields
  obtain ⟨sc, v⟩ := rows_fixed σ hσ
  have e := D.format.1.trans f
  have half : d.half_b2.val = σ.fixedHalf := by
    rw [D.half.1, halfSquare, ← D.scale.2.2.1, b, fb, sc, Row.fixedHalf, rounded]
    generalize σ.b * 2 ^ 64 * 2 ^ 64 / σ.fixedScale = y
    rw [abs_of_nonneg (sq_nonneg y), ← pow_two]
    rcases (sq_nonneg y).eq_or_lt with c | c
    · rw [← c]; rfl
    · rw [Int.sign_eq_one_of_pos c, one_mul]
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, and_true, v] at vars
  simp only [Listed.rowOf, KeyCheck.rowOf, checkRow, e, b, half, vars.1, vars.2.1, vars.2.2, D.scale.2.1, fb, sc]
  rfl

theorem sum_half (f : ℕ → ℤ) : ∑ t ∈ Ico 1 128, f t = ∑ t : Fin 128 with t ≠ 0, f t :=
  (sum_bij (s := univ.filter fun t : Fin 128 => t ≠ 0) (fun j _ => j.val) (fun j h => mem_Ico.2 ⟨Nat.pos_of_ne_zero fun e => (mem_filter.1 (show j ∈ univ.filter (· ≠ 0) from h)).2 (Fin.ext e), j.2⟩) (fun _ _ _ _ => Fin.ext)
    (fun n h => ⟨⟨n, (mem_Ico.1 h).2⟩, mem_filter.2 ⟨mem_univ _, fun e => by have := mem_Ico.1 h; have := congrArg Fin.val e; simp at this; omega⟩, rfl⟩)
    fun _ _ => rfl).symm
theorem inf_half (f : ℕ → ℤ) : (range 128).inf' (by simp) f = univ.inf' univ_nonempty fun z : Fin 128 => f z :=
  le_antisymm (le_inf' _ _ fun z _ => inf'_le _ (mem_range.2 z.2))
    (le_inf' _ _ fun z m => inf'_le (b := (⟨z, mem_range.1 m⟩ : Fin 128)) (fun z : Fin 128 => f z) (mem_univ _))
theorem cosine_eq (t z : Fin 128) : Listed.cosine t z = Row.cosine t z := by rw [Listed.cosine, Row.cosine, cossin_eq]
theorem atRoot_eq {p : ℕ → ℤ} {p' : Fin 128 → ℤ} (h : ∀ t : Fin 128, p t = p' t) (z : Fin 128) : Listed.atRoot p z = Row.atRoot p' z := by
  rw [Listed.atRoot, Row.atRoot, sum_half, show p 0 = p' 0 from h 0]
  simp only [h, cosine_eq]
theorem poly_eq (x : Pair) (j : Fin 11) (k : Fin 256) : ((polys x)[j.val]!)[k] = polyOf x j k := by
  have := k.isLt
  rw [polys, getElem!_pos _ _ (by simp), List.getElem_ofFn, Fin.getElem_fin, Vector.getElem_ofFn]
  unfold Spec.poly Spec.flat polyOf
  by_cases c : j.val < 5
  · rw [dif_pos c, dif_pos (by rw [finProdFinEquiv_apply_val]; dsimp only; omega)]; rfl
  · rw [dif_neg c, dif_neg (by rw [finProdFinEquiv_apply_val]; dsimp only; omega)]
    refine congrArg x.2 (Fin.ext ?_)
    simp only [finProdFinEquiv_apply_val]; omega
theorem part_sum (x : Pair) (a b : ℕ) (hb : b ≤ 11) (S : Finset (Fin 11)) (hS : ∀ j, j ∈ S ↔ a ≤ j.val ∧ j.val < b) (i : Fin 256) :
    KeyCheck.part (polys x) a b i = ∑ j ∈ S, polyMul (polyOf x j) (conjugate (polyOf x j)) i := by
  rw [KeyCheck.part]
  refine (sum_bij (fun j _ => j.val) (fun j h => mem_Ico.2 ((hS j).1 h)) (fun _ _ _ _ => Fin.ext)
    (fun n h => ⟨⟨n, by have := mem_Ico.1 h; omega⟩, (hS _).2 (mem_Ico.1 h), rfl⟩) fun j _ => ?_).symm
  have adj : ((Nonce.adjoint (polys x)[j.val]!)[·]) = conjugate (polyOf x j) := funext fun k : Fin 256 => by
    rw [Nonce.adjoint, Fin.getElem_fin, Vector.getElem_ofFn, conjugate, ← poly_eq, ← poly_eq]; rfl
  rw [product_fn, adj, funext (poly_eq x j)]
  exact Late.nega_comm ..
theorem gamma_eq (σ : Row) (x : Pair) (t : Fin 128) : (Listed.gamma (checkRow σ) (polys x) σ.D)[t.val]! = σ.gamma x t := by
  have a := part_sum x 0 5 (by decide) (univ.filter (Row.sort · = 0)) (by decide)
  have b := part_sum x 5 6 (by decide) (univ.filter (Row.sort · = 1)) (by decide)
  have c := part_sum x 6 11 (by decide) (univ.filter (Row.sort · = 2)) (by decide)
  rw [getElem!_pos _ _ (by omega), Listed.gamma, Vector.getElem_ofFn, Row.gamma, Fin.sum_univ_three]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (by rw [← a]; rfl) (by rw [← b]; rfl)) (by rw [← c]; rfl)
variable {σ : Row} {g : ℕ → ℤ} {G : Fin 128 → ℤ} (h : ∀ t : Fin 128, g t = G t)
include h
theorem target_eq (z : Fin 128) : Listed.target (checkRow σ) g z =
    σ.fixedScale / 2 ^ 20 * (max ((Row.atRoot G z / 2 ^ 48 * σ.cover + 2 ^ 63) / 2 ^ 64) (2 ^ 44) * 2 ^ 64).sqrt / 2 ^ 76 := by
  have c : Listed.cover (checkRow σ) = σ.cover := by rw [Listed.cover, Row.cover, Listed.reserve, max_comm]; rfl
  have r (y : ℤ) : max (rounded y 64) (2 ^ 44) = max ((y + 2 ^ 63) / 2 ^ 64) (2 ^ 44) := by
    rw [rounded]
    rcases lt_trichotomy y 0 with c | rfl | c
    · rw [Int.sign_eq_neg_one_of_neg c, abs_of_neg c]; omega
    · rfl
    · rw [Int.sign_eq_one_of_pos c, abs_of_pos c, one_mul]
  rw [Listed.target, atRoot_eq h, c, r]; rfl
theorem kappa_eq : Listed.kappa (checkRow σ) g = .ofFn (selfAdjoint (σ.kappa G)) := by
  have cut (t : Fin 128) : Listed.cut (checkRow σ) g t = (let near := (∑ z : Fin 128, Listed.target (checkRow σ) g z * Row.cosine t z + 2 ^ 86) / 2 ^ 87
      if t = 0 then near else min (max near (-364)) 364) := by
    simp only [Listed.cut, ← Fin.sum_univ_eq_sum_range (fun z => Listed.target (checkRow σ) g z * Listed.cosine t z) 128, cosine_eq, add_comm,
      Fin.ext_iff, Fin.val_zero]
  have least : ((range 128).inf' (by simp) fun z => Listed.atRoot (Listed.cut (checkRow σ) g) z - 2 ^ 16 * Listed.target (checkRow σ) g z) =
      univ.inf' univ_nonempty fun z : Fin 128 => Listed.atRoot (Listed.cut (checkRow σ) g) z - 2 ^ 16 * Listed.target (checkRow σ) g z :=
    inf_half _
  have half (t : Fin 128) : ((List.range 128).map fun t => if t = 0 then Listed.cut (checkRow σ) g 0 + (1 - ((range 128).inf' (by simp) fun z =>
      Listed.atRoot (Listed.cut (checkRow σ) g) z - 2 ^ 16 * Listed.target (checkRow σ) g z) / 2 ^ 48) else Listed.cut (checkRow σ) g t)[t.val]! =
      σ.kappa G t := by
    rw [getElem!_pos _ _ (by simp), List.getElem_map, List.getElem_range, least]
    simp only [atRoot_eq cut, Row.kappa, ← target_eq h, ← Fin.val_eq_zero_iff (a := t)]
    split
    · rename_i c
      obtain rfl : t = 0 := Fin.ext c
      rw [show Listed.cut (checkRow σ) g 0 = _ from cut 0]
      simp only [if_true, add_sub_assoc]
    · rename_i c
      rw [cut, if_neg (mt (congrArg Fin.val) c)]
  refine Vector.ext fun t ht => ?_
  rw [Listed.kappa, KeyCheck.selfAdjoint, Vector.getElem_ofFn, Vector.getElem_ofFn, Glaze.Game.selfAdjoint]
  dsimp only
  split_ifs
  · exact half ⟨t, ‹_›⟩
  · rfl
  · exact congrArg Neg.neg (half ⟨256 - t, by omega⟩)
theorem fourth_iff : Listed.K4 (checkRow σ) g ↔ 0 ≤ 2 * σ.fixedHalf - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - 49 * G 0 ∧
    4476 * (2 * ∑ t with t ≠ 0, G t ^ 2).sqrt ≤ 100 * (2 * σ.fixedHalf - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - 49 * G 0) := by
  simp only [Listed.K4, Listed.room, sum_half, h, show g 0 = _ from h 0, checkRow]
omit h

theorem sq_fn (v : Fin 256 → ℤ) : sq (Vector.ofFn v).toList = ∑ k, v k ^ 2 := by
  rw [sq, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn]; rfl
theorem third_iff (v : Fin 256 → ℤ) : KeyCheck.K3 (checkRow σ).toRow (.ofFn v) ↔ 0 ≤ σ.b ^ 2 - 49 * ∑ t, v t ^ 2 ∧
    4476 ^ 2 * (∑ t, polyMul v v t ^ 2 - (∑ t, v t ^ 2) ^ 2) ≤ (100 * (σ.b ^ 2 - 49 * ∑ t, v t ^ 2)) ^ 2 := by
  have sqr : intProduct (.ofFn v) (.ofFn v) = .ofFn (polyMul v v) := Vector.ext fun k hk => by
    rw [Vector.getElem_ofFn]; exact (product_fn _ _ ⟨k, hk⟩).trans (by simp only [Fin.getElem_fin, Vector.getElem_ofFn])
  simp only [KeyCheck.K3, sqr, sq_fn, checkRow]
theorem first_eq (κ : Fin 128 → ℤ) : (Vector.ofFn (selfAdjoint κ) : R)[0]! = κ 0 := by
  rw [getElem!_pos _ _ (by norm_num), Vector.getElem_ofFn]; rfl
theorem verdict_eq {α β : Type} {P Q P' : Prop} {z : ℤ} {x : α × α} {y : β} {f : β → α} {e₁ e₂ e₃ : key.KeyCheck} {i₁ i₂ i₃ i₄}
    (e : P' ↔ P ∧ z ≤ 29524 ∧ Q) (e' : x.1 = f y) :
    (@ite _ (¬ P) i₁ (.error e₁) (@ite _ (29524 < z) i₂ (.error e₂) (@ite _ (¬ Q) i₃ (.error e₃) (.ok x))) : Except _ _).toOption.map (·.1) =
      (@ite _ P' i₄ (some y) none).map f := by
  by_cases P <;> by_cases Q <;> by_cases c : z ≤ 29524 <;> simp [*, Except.toOption, not_lt.2, not_le.1]
theorem sameCheck : SameCheck := by
  intro r d σ hσ _ D pr x
  have h := gamma_eq σ x
  rw [rowOf_eq pr hσ D]
  unfold Listed.check Row.keyCheck
  generalize Listed.gamma (checkRow σ) (polys x) σ.D = g at h
  generalize σ.gamma x = G at h
  refine verdict_eq ?_ (kappa_eq h)
  rw [kappa_eq h, fourth_iff h, third_iff, first_eq]

end Refine.Glaze.Play
