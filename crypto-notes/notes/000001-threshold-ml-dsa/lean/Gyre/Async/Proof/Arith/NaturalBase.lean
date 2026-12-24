import Gyre.Async.Statement.Circuit.Maps
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith.Natural
open Finset
variable {S S' α α' β β' : Type} [AddCommGroup S] [Module Fq S] [One S] [AddCommGroup S'] [Module Fq S'] [One S']
  {n : ℕ}

section
omit [AddCommGroup S] [Module Fq S] [One S] [AddCommGroup S'] [Module Fq S'] [One S']
variable {φ : S → S'} {ψ : α → α'} {χ : β → β'}

theorem bind {c : Circ S α} {c' : Circ S' α'} {f : α → Circ S β} {f' : α' → Circ S' β'}
    (h : Image φ ψ c c') (hf : ∀ a, Image φ χ (f a) (f' (ψ a))) : Image φ χ (c >>= f) (c' >>= f') := by
  induction h with
  | ret a => exact hf a
  | fresh _ ih => exact .fresh ih
  | hash _ ih => exact .hash ih
  | reveal _ ih => exact .reveal ih
  | multiply _ ih => exact .multiply ih

theorem bind_open {c : Circ S α} {c' : Circ S' α} {f : α → Circ S β} {f' : α → Circ S' β'}
    (h : Image φ id c c') (hf : ∀ a, Image φ χ (f a) (f' a)) : Image φ χ (c >>= f) (c' >>= f') := bind h hf

theorem ret {a : α} {a' : α'} (h : ψ a = a') : Image φ ψ (pure a) (pure a') := h ▸ .ret a

theorem image_fresh (n : ℕ) : Image φ (φ ∘ ·) (fresh n) (fresh n) := .fresh fun v => .ret v

theorem image_hash (x : Bytes) : Image φ id (Coin.call (Op.hash x) : Circ S Out) (Coin.call (Op.hash x) : Circ S' Out) :=
  .hash fun o => .ret o

theorem image_reveal {v : Fin n → S} {v' : Fin n → S'} (h : φ ∘ v = v') : Image φ id (reveal v) (reveal v') :=
  h ▸ .reveal fun o => .ret o

theorem image_multiply {x y l : Fin n → S} {x' y' l' : Fin n → S'} (hx : φ ∘ x = x') (hy : φ ∘ y = y')
    (hl : φ ∘ l = l') : Image φ id (multiply x y l) (multiply x' y' l') :=
  hx ▸ hy ▸ hl ▸ .multiply fun o => .ret o

theorem image_discard {v : Fin n → S} {v' : Fin n → S'} (h : φ ∘ v = v') :
    Image φ id (discard (reveal v)) (discard (reveal v')) :=
  h ▸ .reveal fun _ => .ret ()
end

variable (φ : S →ₗ[Fq] S') {ι : Type}

omit [One S] [One S'] in
theorem map_nth (v : Fin n → S) (i : ℕ) : φ (nth v i) = nth (φ ∘ v) i := by
  unfold nth; split
  · rfl
  · exact map_zero φ
theorem map_const (h : φ 1 = 1) (m : ℤ) : φ (const m) = const m := by
  unfold const; rw [map_zsmul, h]

section
omit [One S] [One S']
theorem map_ringMul (a : Fin 256 → Fq) (v : Vec n S) (j : Fin n) (k : Fin 256) :
    φ (ringMul a v j k) = ringMul a (φ ∘ v) j k := by
  unfold ringMul; simp only [map_sum, map_smul, Function.comp_apply]
theorem comp_app (A : Mat) (v : Vec 5 S) : φ ∘ A.app v = A.app (φ ∘ v) := by
  funext c; unfold Mat.app; simp only [Function.comp_apply, map_sum, map_ringMul]
theorem comp_scale (c : Fin 256 → Fq) (v : Vec n S) : φ ∘ scale c v = scale c (φ ∘ v) :=
  funext fun _ => map_ringMul φ c v _ _
theorem comp_pack (len m base : ℕ) (v : Fin n → S) : φ ∘ pack len m base v = pack len m base (φ ∘ v) := by
  funext g; unfold pack; simp only [Function.comp_apply, map_sum, map_nsmul, map_nth]
theorem comp_zero : φ ∘ (0 : ι → S) = 0 := funext fun _ => map_zero φ
theorem comp_add (u v : ι → S) : φ ∘ (u + v) = φ ∘ u + φ ∘ v := funext fun _ => map_add φ _ _
theorem comp_sub (u v : ι → S) : φ ∘ (u - v) = φ ∘ u - φ ∘ v := funext fun _ => map_sub φ _ _
theorem comp_nsmul (m : ℕ) (v : ι → S) : φ ∘ (m • v) = m • (φ ∘ v) := funext fun _ => map_nsmul φ _ _
end

variable {φ} (h : φ 1 = 1)
include h
theorem comp_one : φ ∘ (1 : ι → S) = 1 := funext fun _ => h
theorem comp_const (m : ℤ) : φ ∘ (const m : ι → S) = const m := funext fun _ => map_const φ h m
theorem comp_two (f : Fin (6 * 256) → ℕ → Prop) (b b' m : Vec 6 S) :
    φ ∘ two f b b' m = two f (φ ∘ b) (φ ∘ b') (φ ∘ m) := by
  funext c; unfold two
  simp only [Function.comp_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · fin_cases i <;> simp [h]
  · exact map_zero φ

theorem image_product {x y : Fin n → S} {x' y' : Fin n → S'} (hx : φ ∘ x = x') (hy : φ ∘ y = y') :
    Image φ (φ ∘ ·) (product x y) (product x' y') :=
  bind (image_fresh n) fun _ => bind (image_multiply hx hy rfl) fun g => ret (funext fun i => by simp [h])

theorem image_differ {u b : Vec 6 S} {u' b' : Vec 6 S'} (hu : φ ∘ u = u') (hb : φ ∘ b = b') :
    Image φ (φ ∘ ·) (differ u b) (differ u' b') :=
  bind (image_product h hu hb) fun _ => ret (by simp only [comp_sub, comp_add, comp_nsmul, hu, hb])

end Gyre.Async.Arith.Natural
