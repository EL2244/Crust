import Gyre.Async.Statement.Circuit.Chunks
open Common

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace Join
open Gyre.Async.Arith Gyre.Async.Arith.Forms

open Classical in
def maskX (T : Wire → Prop) : (Wire → Vw) →ₗ[Fq] (Wire → Vw) where
  toFun x w := if T w then x w else 0
  map_add' x y := by funext w; by_cases h : T w <;> simp [h]
  map_smul' a x := by funext w; by_cases h : T w <;> simp [h]

def mask (T : Wire → Prop) : Sv →ₗ[Fq] Sv where
  toFun v := (v.1.comp (maskX T), v.2)
  map_add' _ _ := Prod.ext (LinearMap.add_comp _ _ _) rfl
  map_smul' _ _ := Prod.ext (LinearMap.smul_comp _ _ _) rfl

theorem mask_one (T : Wire → Prop) : mask T 1 = 1 := Prod.ext (LinearMap.zero_comp _) rfl

theorem mask_coord {T : Wire → Prop} {w : Wire} (h : T w) (i : Fin 3584) : mask T (Sc.coord w i) = Sc.coord w i := by
  refine Prod.ext (LinearMap.ext fun x => ?_) rfl
  show (maskX T x) w i = x w i
  simp [maskX, h]

theorem lin_eq_of_mask {T : Wire → Prop} {v : Sv} (h : mask T v = v) {x y : Wire → Vw} (hxy : ∀ w, T w → x w = y w) :
    v.1 x = v.1 y := by
  have e : maskX T x = maskX T y := by
    funext w
    by_cases k : T w <;> simp [maskX, k, hxy]
  rw [← h]
  show v.1 (maskX T x) = v.1 (maskX T y)
  rw [e]

end Join
end Gyre.Async
