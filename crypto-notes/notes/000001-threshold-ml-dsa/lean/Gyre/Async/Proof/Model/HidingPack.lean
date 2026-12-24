import Gyre.Async.Statement.Model.Values

set_option linter.unusedSectionVars false

namespace Gyre.Async.Hiding

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] (c : Ctx K A P)

theorem fill_congr {x y : Wire → A} {w : Wire} (h : ∀ v ∈ w.supp, x v = y v) : c.fill x w = c.fill y w := by
  cases w with
  | a b r g => exact h _ (List.mem_singleton_self _)
  | key k => exact h _ (List.mem_singleton_self _)
  | pk k ps =>
    refine congrArg List.sum (List.map_congr_left fun p hp => congrArg _ (h _ ?_))
    exact List.mem_map.2 ⟨p.1, List.fst_mem_of_mem_zipIdx hp, rfl⟩

theorem fill_pk_congr {x y : Wire → A} (h : ∀ b r g, x (.a b r g) = y (.a b r g)) (k : ℕ) (ps : List (ℕ × ℕ × ℕ)) :
    c.fill x (.pk k ps) = c.fill y (.pk k ps) :=
  fill_congr c fun v hv => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hv; exact h ..

def fillL : (Wire → A) →ₗ[K] (Wire → A) where
  toFun := c.fill
  map_add' x y := by
    funext w
    cases w <;> simp only [Ctx.fill, Pi.add_apply, map_add, List.sum_map_add]
  map_smul' a x := by
    funext w
    cases w <;> simp only [Ctx.fill, Pi.smul_apply, RingHom.id_apply, map_smul, List.smul_sum, List.map_map,
      Function.comp_def]

theorem fill_add (x y : Wire → A) : c.fill (x + y) = c.fill x + c.fill y := (fillL c).map_add x y

theorem fill_smul (k : K) (x : Wire → A) : c.fill (k • x) = k • c.fill x := (fillL c).map_smul k x

theorem isPoly_inside {V : Type} [AddCommGroup V] [Module K V] (I : Nodes K) (M : Submodule K V) {d : ℕ}
    (hd : d ≤ I.N) {F : ℕ → V} (hF : IsPoly K d F) (hM : ∀ j, F j ∈ M) : IsPoly K d fun j => (⟨F j, hM j⟩ : M) := by
  have hN : ∀ l ∈ List.range (d + 1), l ≤ I.N := fun l hl => by have := List.mem_range.1 hl; omega
  have h := interp_isPoly I (List.range (d + 1)) fun j => (⟨F j, hM j⟩ : M)
  rw [List.length_range, Nat.add_sub_cancel] at h
  convert h using 2 with x
  refine Subtype.ext ((interp_of_isPoly I List.nodup_range hN hF (by simp) x).symm.trans ?_)
  exact ((map_list_sum M.subtype _).trans (by simp only [List.map_map, Function.comp_def]; rfl)).symm

end Gyre.Async.Hiding
