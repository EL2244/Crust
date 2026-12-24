import MoulinUnaided.Proof.Box.FrameTape
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games
open MoulinUnaided.Box.Program (Image)
variable {S S' ι κ α α' β β' : Type} {n g : ℕ} [Fintype ι] [Fintype κ]

section
variable {φ : S → S'} {ψ : α → α'} {χ : β → β'}
theorem image_bind {c : Program S α} {c' : Program S' α'} {f : α → Program S β} {f' : α' → Program S' β'}
    (h : Program.Image φ ψ c c') (hf : ∀ a, Program.Image φ χ (f a) (f' (ψ a))) : Program.Image φ χ (c >>= f) (c' >>= f') :=
  Program.Maps.bind h fun a _ e => e ▸ hf a
theorem image_open {c : Program S α} {c' : Program S' α} {f : α → Program S β} {f' : α → Program S' β'}
    (h : Program.Image φ id c c') (hf : ∀ a, Program.Image φ χ (f a) (f' a)) : Program.Image φ χ (c >>= f) (c' >>= f') := image_bind h hf
theorem image_pure {a : α} {a' : α'} (h : ψ a = a') : Program.Image φ ψ (pure a) (pure a') := .ret h
theorem image_map {c : Program S α} {c' : Program S' α'} {f : α → β} {f' : α' → β'} (h : Program.Image φ ψ c c')
    (hf : ∀ a, χ (f a) = f' (ψ a)) : Program.Image φ χ (f <$> c) (f' <$> c') := image_bind h fun a => .ret (hf a)
theorem image_fresh (ι : Type) [Fintype ι] : Program.Image φ (φ ∘ ·) (fresh ι) (fresh ι) := .fresh fun _ => .ret rfl
theorem image_mul {x y : ι → S} {x' y' : ι → S'} (hx : φ ∘ x = x') (hy : φ ∘ y = y') :
    Program.Image φ (φ ∘ ·) (mul x y) (mul x' y') := hx ▸ hy ▸ .mul fun _ => .ret rfl
theorem image_tell {v : ι → S} {v' : ι → S'} (hv : φ ∘ v = v') : Program.Image φ id (open' v) (open' v') :=
  hv ▸ .tell fun _ => .ret rfl
theorem image_need (p : Prop) : Program.Image φ id (need p) (need p) := .need (.ret rfl)
theorem image_mulOne {x y : S} {x' y' : S'} (hx : φ x = x') (hy : φ y = y') : Program.Image φ φ (mulOne x y) (mulOne x' y') :=
  hx ▸ hy ▸ image_map (image_mul rfl rfl) fun _ => rfl
theorem image_tellOne {x : S} {x' : S'} (hx : φ x = x') : Program.Image φ id (tellOne x) (tellOne x') :=
  hx ▸ image_map (image_tell rfl) fun _ => rfl
theorem image_each : ∀ {n} {c : Fin n → Program S α} {c' : Fin n → Program S' α'}, (∀ i, Program.Image φ ψ (c i) (c' i)) →
    Program.Image φ (ψ ∘ ·) (each n c) (each n c')
  | 0, _, _, _ => image_pure (funext fun i => i.elim0)
  | _ + 1, _, _, h => image_bind (h 0) fun _ => image_bind (image_each fun i => h i.succ) fun _ =>
    image_pure (funext fun i => by cases i using Fin.cases <;> rfl)
end

def Num.map (φ : S → S') (x : Num g S) : Num g S' := ⟨φ ∘ x.bit, φ ∘ x.pair⟩
variable [AddCommGroup S] [Module Fp S] [AddCommGroup S'] [Module Fp S'] (φ : S →ₗ[Fp] S')
section
omit [Fintype ι]
theorem map_nth (v : Fin n → S) (i : ℕ) : φ (nth v i) = nth (φ ∘ v) i := by
  unfold nth; split
  · rfl
  · exact map_zero φ
theorem comp_sub (u v : ι → S) : φ ∘ (u - v) = φ ∘ u - φ ∘ v := funext fun _ => map_sub φ _ _
theorem comp_ntt (a : Fin 256 → S) : φ ∘ ntt a = ntt (φ ∘ a) := funext fun k => by
  simp only [ntt, comp_apply, map_sum, map_smul]
theorem comp_intt (a : Fin 256 → S) : φ ∘ intt a = intt (φ ∘ a) := funext fun k => by
  simp only [intt, comp_apply, map_sum, map_smul]
theorem comp_ntts (v : Vec n S) : φ ∘ ntts v = ntts (φ ∘ v) := funext fun _ => congrFun (comp_ntt φ _) _
theorem map_val (x : Num g S) : φ x.val = (x.map φ).val := by
  simp only [Num.val, Num.map, comp_apply, map_sum, map_smul]
end
theorem image_joined : ∀ l : List (S × S), Program.Image φ (List.map (Prod.map φ φ)) (joined l) (joined (l.map (Prod.map φ φ)))
  | [] => image_pure rfl
  | [_] => image_pure rfl
  | x :: y :: l => by
    rw [List.map_cons, List.map_cons, joined, joined]
    refine image_bind (image_mulOne rfl rfl) fun a => ?_
    have tail (e : S) : Program.Image φ (List.map (Prod.map φ φ)) (((x.1 + a, e) :: ·) <$> joined l)
        ((((Prod.map φ φ x).1 + φ a, φ e) :: ·) <$> joined (l.map (Prod.map φ φ))) :=
      image_map (image_joined l) fun _ => by simp
    by_cases hl : l = []
    · rw [if_pos hl, if_pos (List.map_eq_nil_iff.2 hl)]
      exact image_bind (image_pure (map_zero φ)) tail
    · rw [if_neg hl, if_neg (List.map_eq_nil_iff.not.2 hl)]
      exact image_bind (image_mulOne rfl rfl) tail
theorem image_rounds : ∀ (n : ℕ) (l : List (S × S)), Program.Image φ φ (rounds n l) (rounds n (l.map (Prod.map φ φ)))
  | 0, [] => image_pure (map_zero φ)
  | 0, _ :: _ => image_pure rfl
  | n + 1, l => image_bind (image_joined φ l) (image_rounds n)
theorem image_join (A B : Finset (Fin 7)) {p : Finset (Fin 7) → S} {p' : Finset (Fin 7) → S'} (hp : φ ∘ p = p') :
    Program.Image φ (φ ∘ ·) (join A B p) (join A B p') :=
  hp ▸ image_bind (image_mul rfl rfl) fun _ => image_pure (funext fun T => by simp only [comp_apply, apply_dite φ])
theorem image_signs (ι : Type) [Fintype ι] : Program.Image φ (φ ∘ ·) (signs ι) (signs ι) :=
  image_bind (image_fresh ι) fun _ => image_bind (image_mul rfl rfl) fun _ => image_open (image_tell rfl) fun _ =>
    image_open (image_need _) fun _ => image_pure (funext fun _ => map_smul φ _ _)
theorem image_trits (ι : Type) [Fintype ι] : Program.Image φ (φ ∘ ·) (trits ι) (trits ι) :=
  image_bind (image_fresh ι) fun _ => image_bind (image_mul rfl rfl) fun _ => image_bind (image_mul rfl rfl) fun _ =>
    image_open (image_tell rfl) fun _ => image_open (image_need _) fun _ =>
      image_pure (funext fun _ => by simp only [comp_apply, map_smul, map_sub])

variable [One S] [One S'] {φ} (h : φ 1 = 1)
include h
theorem image_bits (ι : Type) [Fintype ι] : Program.Image φ (φ ∘ ·) (bits ι) (bits ι) :=
  image_map (image_signs φ ι) fun _ => funext fun _ => by simp only [comp_apply, map_smul, map_add, h]
theorem image_num (g : ℕ) : Program.Image φ (Num.map φ) (num g) (num g) :=
  image_bind (image_bits h _) fun _ => image_bind (image_mul rfl rfl) fun _ => image_pure rfl
theorem map_segment (x : Num g S) (k : ℕ) (i : Fin g) : Prod.map φ φ (x.segment k i) = (x.map φ).segment k i := by
  have e (d : Fin 4) : φ (![1 - x.bit (i, 1) - x.bit (i, 0) + x.pair i, x.bit (i, 0) - x.pair i, x.bit (i, 1) - x.pair i,
      x.pair i] d) = ![1 - φ (x.bit (i, 1)) - φ (x.bit (i, 0)) + φ (x.pair i), φ (x.bit (i, 0)) - φ (x.pair i),
      φ (x.bit (i, 1)) - φ (x.pair i), φ (x.pair i)] d := by
    fin_cases d <;> simp [h]
  simp only [Num.segment, Prod.map, map_sum, e]
  rfl
theorem image_less (x : Num g S) (k : ℕ) : Program.Image φ φ (x.less k) ((x.map φ).less k) := by
  have := image_rounds φ 5 ((List.finRange g).reverse.map (x.segment k))
  rwa [List.map_map, show Prod.map φ φ ∘ x.segment k = _ from funext (map_segment h x k)] at this
theorem image_candidate : Program.Image φ (Option.map (Num.map φ)) candidate candidate :=
  image_bind (image_num h 22) fun x => image_bind (image_less h x _) fun _ => image_open (image_tellOne rfl) fun _ =>
    image_pure (by split_ifs <;> rfl)
theorem image_hot (x : Num 22 S) : Program.Image φ (φ ∘ ·) x.hot (x.map φ).hot := by
  unfold Num.hot
  refine image_bind (image_bind (image_bind (image_join φ _ _ ?_) fun _ => image_join φ _ _ rfl)
    fun _ => image_join φ _ _ rfl) fun _ => image_pure (funext fun j => by simp only [comp_apply, map_sum, map_smul])
  funext T
  simp only [comp_apply, apply_ite φ, h, map_sum]
  rfl
theorem image_atMost (x : Num 22 S) {v : S} {v' : S'} (hv : φ v = v') (cap : ℕ) :
    Program.Image φ φ (x.atMost v cap) ((x.map φ).atMost v' cap) :=
  image_open (image_tellOne (by rw [map_add, hv, map_val])) fun _ => image_bind (image_less h x _) fun _ =>
    image_bind (image_less h x _) fun _ => image_pure (by rw [map_add, map_sub, apply_ite φ, h, map_zero])
end MoulinUnaided.Box
