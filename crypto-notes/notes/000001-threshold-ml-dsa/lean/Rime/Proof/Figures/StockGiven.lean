import Rime.Model.Dealer
import Rime.Proof.EndProblems
import Rime.Proof.Figures.StockRelabel
open Common
noncomputable section
namespace Rime.Constants.Stock
open Classical Finset Function Shared.Games
open scoped ENNReal
theorem given_even {α C P : Type} [Fintype α] [Nonempty α] [Fintype C] [Nonempty C] (f : α → Option P) (d : P) {g : C → P}
    (hg : Injective g) (hf : ∀ x y, f x = some y → ∃ c, y = g c) (h1 : ∃ x, (f x).isSome)
    (hm : ∀ c c', ∃ φ : α → α, Injective φ ∧ ∀ x, f x = some (g c) → f (φ x) = some (g c')) :
    (given ((unif α).map f) (·.isSome)).map (·.getD d) = (unif C).map g := by
  have hl c c' : #{x | f x = some (g c)} ≤ #{x | f x = some (g c')} :=
    let ⟨φ, hi, hφ⟩ := hm c c'
    card_le_card_of_injOn φ (fun x h => by simpa using hφ x (by simpa using h)) hi.injOn
  have he c c' := le_antisymm (hl c c') (hl c' c)
  obtain ⟨x₀, h₀⟩ := h1
  obtain ⟨y₀, hy⟩ := Option.isSome_iff_exists.1 h₀
  obtain ⟨c₀, rfl⟩ := hf _ _ hy
  have hN : (#{x | f x = some (g c₀)} : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero_of_mem (a := x₀) (by simpa using hy))
  have hp o : ((unif α).map f) o = #{x | f x = o} * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, eq_comm (a := o), ← sum_filter, sum_const, nsmul_eq_mul]
  have hz : ∑' o, {o : Option P | o.isSome}.indicator ((unif α).map f) o =
      Fintype.card C * (#{x | f x = some (g c₀)} * (Fintype.card α : ℝ≥0∞)⁻¹) := by
    rw [← (Option.some_injective P |>.comp hg).tsum_eq]
    · simp [hp, he _ c₀, tsum_fintype]
    · intro o ho
      obtain ⟨hs, hm⟩ := Set.indicator_apply_ne_zero.1 ho
      obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨x, -, hx⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
      obtain ⟨c, rfl⟩ := hf _ _ hx
      exact ⟨c, rfl⟩
  rw [given, dif_pos ⟨f x₀, h₀, (PMF.mem_support_map_iff _ _ _).2 ⟨x₀, PMF.mem_support_uniformOfFintype _, rfl⟩⟩]
  ext y
  rw [PMF.map_apply, tsum_eq_single (some y), if_pos (Option.getD_some ..).symm, PMF.filter_apply, hz,
    Set.indicator_of_mem (by simp), hp, PMF.map_apply]
  · by_cases h : ∃ c, y = g c
    · obtain ⟨c, rfl⟩ := h
      rw [tsum_eq_single c fun b hb => if_neg fun e => hb (hg e).symm, if_pos rfl, PMF.uniformOfFintype_apply, he c c₀,
        ENNReal.mul_inv (by simp) (by simp), mul_left_comm, ENNReal.mul_inv_cancel (by simp [hN]) (by finiteness), mul_one]
    · simp only [not_exists] at h
      simp only [h, if_false, tsum_zero]
      rw [filter_eq_empty_iff.2 fun x _ e => (hf _ _ e).elim h]
      simp
  · rintro (_ | z) hz'
    · simp [PMF.filter_apply]
    · exact if_neg fun e => hz' (congrArg some e.symm)
abbrev Code := Vec 5 (Fin 9) × Vec 6 (Fin 9)
def point (c : Code) : Pair := (fun i => -4 + (c.1 i).val, fun i => -4 + (c.2 i).val)
theorem point_injective : Injective point := fun c c' e => by
  ext i
  · have := congrFun (congrArg Prod.fst e) i
    simp only [point] at this; omega
  · have := congrFun (congrArg Prod.snd e) i
    simp only [point] at this; omega
theorem unif_pair (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    unif (A × B) = (unif A).bind fun a => (unif B).map (a, ·) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a, PMF.map_apply, tsum_eq_single b]
  · simp [ENNReal.mul_inv]
  · exact fun b' h => if_neg fun e => h (Prod.mk.inj e).2.symm
  · intro a' h
    simp [PMF.map_apply, Ne.symm h]
theorem stockKey_eq : stockKey = (unif Code).map point := by
  rw [unif_pair, PMF.map_bind]
  simp only [PMF.map_comp]
  show PMF.bind (PMF.map _ _) _ = _
  rw [PMF.bind_map]
  congr 1
  funext a
  show PMF.bind (PMF.map _ _) _ = _
  rw [PMF.bind_map]
  rfl
theorem kept_lt (X : Strings) (m j : ℕ) : (X.kept m).getD j 0 < 9 := by
  by_cases h : j < (X.kept m).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa using (List.mem_filter.1 (List.getElem_mem h)).2
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]; omega
theorem bounded_range (X : Strings) (y : Pair) (h : stockPiece X = some y) : ∃ c, y = point c := by
  rw [stockPiece] at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  refine ⟨(fun k => Fin.rev ⟨_, kept_lt X (k.val / 256) (k.val % 256)⟩, fun k => Fin.rev ⟨_, kept_lt X (5 + k.val / 256) (k.val % 256)⟩), ?_⟩
  ext k
  · have := kept_lt X (k.val / 256) (k.val % 256)
    simp only [point, Fin.val_rev]; omega
  · have := kept_lt X (5 + k.val / 256) (k.val % 256)
    simp only [point, Fin.val_rev]; omega
theorem bounded_some : ∃ X, (stockPiece X).isSome := by
  refine ⟨fun _ _ => 0, ?_⟩
  rw [stockPiece, if_pos]
  · rfl
  intro m _
  have : blocks (fun _ _ => 0) m = fun _ _ => 0 := rfl
  have h : byte 0 = [0, 0] := by decide
  simp only [kept_eq, this, quad, List.ofFn_const, List.length_flatMap, List.map_replicate, List.sum_replicate, h]
  decide
def digit (c : Code) (m j : ℕ) : Fin 9 :=
  Fin.rev (if m < 5 then c.1 ⟨(256 * m + j) % 1280, by omega⟩ else c.2 ⟨(256 * (m - 5) + j) % 1536, by omega⟩)
theorem digit_fst (c : Code) (k : Fin (5 * 256)) : digit c (k.val / 256) (k.val % 256) = (c.1 k).rev := by
  have := k.2
  rw [digit, if_pos (by omega)]
  exact congrArg (fun i => (c.1 i).rev) (Fin.ext (show (256 * (k.val / 256) + k.val % 256) % 1280 = k.val by omega))
theorem digit_snd (c : Code) (k : Fin (6 * 256)) : digit c (5 + k.val / 256) (k.val % 256) = (c.2 k).rev := by
  have := k.2
  rw [digit, if_neg (by omega)]
  exact congrArg (fun i => (c.2 i).rev) (Fin.ext (show (256 * (5 + k.val / 256 - 5) + k.val % 256) % 1536 = k.val by omega))
theorem act_swap (a b : Fin 9) {x : ℕ} (h : (4 : ℤ) - x = -4 + a.val) : (4 : ℤ) - act (Equiv.swap a.rev b.rev) x = -4 + b.val := by
  have ha := a.2
  have hb := b.2
  obtain rfl : x = a.rev.val := by rw [Fin.val_rev]; omega
  rw [act, dif_pos a.rev.2, Equiv.swap_apply_left, Fin.val_rev]; omega
theorem bounded_move (c c' : Code) :
    ∃ f : Strings → Strings, Injective f ∧ ∀ X, stockPiece X = some (point c) → stockPiece (f X) = some (point c') := by
  obtain ⟨f, fi, hf⟩ := even_kept fun m j => Equiv.swap (digit c m j) (digit c' m j)
  refine ⟨f, fi, fun X h => ?_⟩
  rw [stockPiece] at h ⊢
  split_ifs at h with hl
  have h := Option.some.inj h
  rw [if_pos fun m hm => by rw [hf X m hm, relabel_length]; exact hl m hm]
  congr 1
  ext k <;> have := k.2 <;> simp only
  · rw [hf X _ (by omega), relabel_getD _ (lt_of_lt_of_le (by omega) (hl _ (by omega))), digit_fst, digit_fst]
    exact act_swap _ _ (congrFun (congrArg Prod.fst h) k)
  · rw [hf X _ (by omega), relabel_getD _ (lt_of_lt_of_le (by omega) (hl _ (by omega))), digit_snd, digit_snd]
    exact act_swap _ _ (congrFun (congrArg Prod.snd h) k)
theorem given_eq : PieceDist.uniform.given = PieceDist.uniform.exact :=
  (given_even stockPiece 0 point_injective bounded_range bounded_some bounded_move).trans stockKey_eq.symm
end Rime.Constants.Stock
