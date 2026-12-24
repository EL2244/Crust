import Gyre.Circuit.Statement
/-! # The circuits commute with linear maps that keep 1 -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Gyre.Circuit.Nat
open Common Classical Finset
variable {S S' α β γ δ : Type} [AddCommGroup S] [Module Fq S] [One S] [AddCommGroup S'] [Module Fq S'] [One S']

theorem image_bind (φ : S → S') {ψ : α → β} {χ : γ → δ} {p : Circ S α} {p' : Circ S' β} {f : α → Circ S γ}
    {f' : β → Circ S' δ} (hp : p' = p.image φ ψ) (h : ∀ a, f' (ψ a) = (f a).image φ χ) :
    p' >>= f' = (p >>= f).image φ χ := by
  subst hp
  show (p.image φ ψ).bind f' = (p.bind f).image φ χ
  induction p with
  | ret a => exact h a
  | ask r k ih => exact congrArg _ (funext ih)
theorem image_pure (φ : S → S') (ψ : α → β) (a : α) : (pure a : Circ S α).image φ ψ = pure (ψ a) := rfl
theorem ite_nat (φ : S → S') {ψ : α → β} {c : Prop} [Decidable c] {a b : Circ S α} {a' b' : Circ S' β}
    (ha : a' = a.image φ ψ) (hb : b' = b.image φ ψ) : ite c a' b' = (ite c a b).image φ ψ := by
  split_ifs <;> assumption

variable (φ : S →ₗ[Fq] S')
theorem opens_nat {n k : ℕ} {g : ℕ → S × S × S} {v : ℕ → S} {g' : ℕ → S' × S' × S'} {v' : ℕ → S'}
    (hg : ∀ i < n, g' i = (φ (g i).1, φ (g i).2.1, φ (g i).2.2)) (hv : ∀ i < k, v' i = φ (v i)) :
    opens n g' k v' = (opens n g k v).image φ id := by
  simp only [opens, Circ.image, List.map_map, id]
  congr 2
  · exact List.map_congr_left fun i hi => hg i (List.mem_range.1 hi)
  · exact List.map_congr_left fun i hi => hv i (List.mem_range.1 hi)
theorem nth_nat {n : ℕ} (v : Fin n → S) (i : ℕ) : nth (φ ∘ v) i = φ (nth v i) := by
  unfold nth; split_ifs <;> simp
theorem nth_nat' {n : ℕ} (v : Fin n → S) : nth (φ ∘ v) = φ ∘ nth v := funext (nth_nat φ v)
theorem number_nat (b : ℕ → S) (i len : ℕ) : number (φ ∘ b) i len = φ (number b i len) := by
  simp only [number, map_sum, map_nsmul, Function.comp]
theorem number_nat' (b : ℕ → S) (i len : ℕ) : number (fun j => φ (b j)) i len = φ (number b i len) := number_nat φ b i len
theorem ones_nat (b : ℕ → S) (i len : ℕ) : ones (φ ∘ b) i len = φ (ones b i len) := by
  simp only [ones, map_sum, Function.comp]
theorem small_nat (t : ℕ → S) (c : ℕ) : small (φ ∘ t) c = φ (small t c) := by
  simp only [small, map_add, map_nsmul, Function.comp]
theorem pack_nat {n : ℕ} (m base : ℕ) (v : Fin n → S) (g : ℕ) : pack m base (φ ∘ v) g = φ (pack m base v g) := by
  simp only [pack, map_sum, map_nsmul, nth_nat]
theorem ringAct_nat {n : ℕ} (a : Fin 256 → Fq) (v : Vec n S) (j : Fin n) (k : Fin 256) :
    ringAct a (φ ∘ v) j k = φ (ringAct a v j k) := by
  simp only [ringAct, map_sum, map_smul, Function.comp]
theorem matAct_nat (A : Mat) (v : Vec 5 S) : matAct A (φ ∘ v) = φ ∘ matAct A v := by
  funext c; simp only [matAct, ringAct_nat, map_sum, Function.comp]
theorem scaleAct_nat {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n S) : scaleAct c (φ ∘ v) = φ ∘ scaleAct c v := by
  funext i; simp only [scaleAct, ringAct_nat, Function.comp]

variable {φ} (h1 : φ 1 = 1)
include h1
theorem held_nat (g : Fq) (l : S) : held g (φ l) = φ (held g l) := by simp only [held, map_add, map_smul, h1]
theorem const_nat (m : ℤ) : (const m : S') = φ (const m) := by simp only [const, map_zsmul, h1]
theorem factor_nat (b : ℕ → S) (i : ℕ) : factor (φ ∘ b) i = φ (factor b i) := by
  unfold factor
  split_ifs <;> simp only [ones_nat, map_add, map_sub, ← const_nat h1]
theorem bitsOf_nat (n m : ℕ) (a : ℕ → S) (o : ℕ → Fq) : bitsOf n m (φ ∘ a) o = (bitsOf n m a o).map (φ ∘ ·) := by
  unfold bitsOf
  split_ifs
  · rw [Option.map_map]
    congr 1
    funext p i
    simp only [Function.comp, map_smul, map_add, h1]
  · rfl
omit h1 in
theorem tritsOf_nat (n m : ℕ) (t sq : ℕ → S) (o : ℕ → Fq) :
    tritsOf n m (φ ∘ t) (φ ∘ sq) o = (tritsOf n m t sq o).map (φ ∘ ·) := by
  unfold tritsOf
  split_ifs
  · rw [Option.map_map]
    congr 1
    funext p i
    simp only [Function.comp, map_smul, map_sub]
  · rfl
theorem twoBits_nat (f : ℕ → Prop) (b b' p : S) : twoBits f (φ b) (φ b') (φ p) = φ (twoBits f b b' p) := by
  simp only [twoBits, Fin.sum_univ_four]
  simp only [map_add, apply_ite φ, map_zero]
  simp [h1]
theorem products_nat {l : ℕ → S} {g₀ n k : ℕ} {xy : ℕ → ℕ → S × S} {v : ℕ → S} {xy' : ℕ → ℕ → S' × S'} {v' : ℕ → S'}
    (hxy : ∀ g c, xy' g c = (φ (xy g c).1, φ (xy g c).2)) (hv : ∀ i, v' i = φ (v i)) :
    products (φ ∘ l) g₀ n xy' k v' = (products l g₀ n xy k v).image φ fun r => (fun g c => φ (r.1 g c), r.2) := by
  unfold products
  refine image_bind φ (opens_nat φ (fun i _ => by simp only [hxy, Function.comp]) fun i _ => hv i) fun o => ?_
  simp only [id, image_pure, Function.comp, held_nat h1]
attribute [local irreducible] opens products bitsOf tritsOf places pack Online.Passes Online.signature unpack nth matAct scaleAct twoBits number
omit h1 in
theorem match_nat {ψ : γ → δ} {χ : α → β} {o : Option α} {o' : Option β} {f : α → Circ S (Option γ)}
    {f' : β → Circ S' (Option δ)} (h : o' = o.map χ) (hf : ∀ x, f' (χ x) = (f x).image φ (Option.map ψ)) :
    orVoid o' f' = Circ.image φ (Option.map ψ) (orVoid o f) := by
  subst h
  cases o with
  | none => rfl
  | some x => exact hf x
omit h1 in
theorem match_same {ψ : γ → δ} {o : Option α} {f : α → Circ S (Option γ)} {f' : α → Circ S' (Option δ)}
    (hf : ∀ x, f' x = (f x).image φ (Option.map ψ)) : orVoid o f' = Circ.image φ (Option.map ψ) (orVoid o f) := by
  cases o with
  | none => rfl
  | some x => exact hf x

theorem rounding_nat (l x : ℕ → S) (u b : ℕ → ℕ → S) :
    rounding (φ ∘ l) (φ ∘ x) (fun i c => φ (u i c)) (fun i c => φ (b i c)) =
      (rounding l x u b).image φ fun r => (φ ∘ r.1, r.2) := by
  unfold rounding
  refine image_bind φ (products_nat h1 (fun g c => ?_) fun i => ?_) fun ⟨p, d⟩ => ?_
  · split_ifs <;> rfl
  · simp only [Function.comp, map_sub, number_nat']
  refine image_bind φ (products_nat h1 (fun g c => ?_) fun i => (map_zero φ).symm) fun ⟨r₅, _⟩ => ?_
  · split <;> simp only [twoBits_nat h1, apply_ite φ, map_add, map_sub, map_nsmul, h1]
  refine image_bind φ (products_nat h1 (fun g c => ?_) fun i => (map_zero φ).symm) fun ⟨r₆, _⟩ => ?_
  · split_ifs <;> simp only [twoBits_nat h1, map_add, map_sub, map_nsmul, h1]
  refine image_bind φ (products_nat h1 (fun g c => ?_) fun i => (map_zero φ).symm) fun ⟨r₇, _⟩ => ?_
  · split_ifs <;> simp only [twoBits_nat h1, map_add, map_sub, map_nsmul, h1]
  refine image_bind φ (products_nat h1 (fun g c => ?_) fun i => (map_zero φ).symm) fun ⟨r₈, _⟩ => ?_
  · split_ifs <;> simp only [twoBits_nat h1, map_add, map_sub]
  refine image_bind φ (products_nat h1 (fun g c => ?_) fun i => (map_zero φ).symm) fun ⟨r₉, _⟩ => ?_
  · simp only [twoBits_nat h1, map_add]
  refine image_bind φ (products_nat h1 (fun g c => ?_) fun i => (map_zero φ).symm) fun ⟨r₁₀, _⟩ => ?_
  · simp only [twoBits_nat h1, map_add, map_sub, h1]
  simp only [image_pure]
  congr 2
  funext c
  simp only [Function.comp, twoBits_nat h1, map_add, map_sub, map_nsmul, number_nat']

theorem keyPrepare_nat (κ : KeyTape S) :
    keyPrepare (φ ∘ κ) = (keyPrepare κ).image φ (Option.map (Material.map φ)) := by
  unfold keyPrepare
  refine image_bind φ (opens_nat φ (fun i _ => ?_) fun i _ => (map_zero φ).symm) fun o₁ => ?_
  · split_ifs <;> simp only [nth_nat, map_zero]
  refine match_nat (φ := φ) (χ := (φ ∘ ·)) ?_ fun bit => ?_
  · rw [nth_nat']; exact bitsOf_nat h1 ..
  refine image_bind φ (opens_nat φ (fun i _ => ?_) fun i _ => (map_zero φ).symm) fun o₂ => ?_
  · simp only [id, nth_nat, held_nat h1, map_zero]
  refine match_nat (φ := φ) (χ := (φ ∘ ·)) ?_ fun trit => ?_
  · rw [← tritsOf_nat]
    congr 1 <;> funext i <;> simp only [Function.comp, nth_nat, held_nat h1, id]
  refine congrArg (fun m => Circ.ret (some m)) ?_
  simp only [Material.map, small_nat, number_nat]
  rfl

omit h1 in
theorem keyFinish_nat (E : Rho → Mat) (k : Material S) :
    keyFinish E (Material.map φ k) = (keyFinish E k).image φ id := by
  unfold keyFinish
  refine image_bind φ (opens_nat φ (fun i h => absurd h (Nat.not_lt_zero i)) fun i _ => nth_nat φ _ i) fun o => ?_
  refine image_bind φ (opens_nat φ (fun i h => absurd h (Nat.not_lt_zero i)) fun i _ => ?_) fun t => rfl
  rw [← nth_nat]
  congr 1
  simp only [Material.map, matAct_nat, id]
  funext c
  simp only [Pi.add_apply, Function.comp, map_add]

theorem prepare_nat (A : Mat) (τ : Tape S) :
    prepare A (φ ∘ τ) = (prepare A τ).image φ (Option.map (Ready.map φ)) := by
  unfold prepare
  refine image_bind φ (opens_nat φ (fun i _ => ?_) fun i _ => (map_zero φ).symm) fun o₁ => ?_
  · split_ifs <;> simp only [nth_nat, map_zero]
  refine match_nat (φ := φ) (χ := (φ ∘ ·)) ?_ fun bit => ?_
  · rw [nth_nat']; exact bitsOf_nat h1 ..
  refine image_bind φ (opens_nat φ (fun i _ => ?_) fun i _ => (map_zero φ).symm) fun o₂ => ?_
  · split_ifs <;> simp only [id, nth_nat, held_nat h1, factor_nat h1, map_zero]
  refine match_nat (φ := φ) (χ := (φ ∘ ·)) ?_ fun trit => ?_
  · rw [← tritsOf_nat]
    congr 1 <;> funext i <;> simp only [Function.comp, nth_nat, held_nat h1, id]
  refine image_bind φ (opens_nat φ (fun i _ => ?_) fun i _ => (map_zero φ).symm) fun o₃ => ?_
  · simp only [id, nth_nat, held_nat h1, map_zero]
  refine match_same (φ := φ) fun slot => ?_
  have em : (fun c : Fin (5 * 256) => small (φ ∘ trit) c + 9 • number (φ ∘ bit) (65090 + 6 * c) 6 - const 284) =
      φ ∘ fun c : Fin (5 * 256) => small trit c + 9 • number bit (65090 + 6 * c) 6 - const 284 := by
    funext c; simp only [Function.comp_apply, small_nat, number_nat, map_add, map_sub, map_nsmul, ← const_nat h1]
  have ey : ((fun c : Fin (5 * 256) => number (φ ∘ bit) (23 * slot c + 3) 20 - const 523776) -
        fun c : Fin (5 * 256) => small (φ ∘ trit) c + 9 • number (φ ∘ bit) (65090 + 6 * c) 6 - const 284) =
      φ ∘ ((fun c : Fin (5 * 256) => number bit (23 * slot c + 3) 20 - const 523776) -
        fun c : Fin (5 * 256) => small trit c + 9 • number bit (65090 + 6 * c) 6 - const 284) := by
    funext c
    simp only [Pi.sub_apply, Function.comp_apply, small_nat, number_nat, map_add, map_sub, map_nsmul, ← const_nat h1]
  have ex : (fun c : Fin (6 * 256) => 16 • (matAct A ((fun c : Fin (5 * 256) => number (φ ∘ bit) (23 * slot c + 3) 20 - const 523776) -
        fun c : Fin (5 * 256) => small (φ ∘ trit) c + 9 • number (φ ∘ bit) (65090 + 6 * c) 6 - const 284) c +
        (small (φ ∘ trit) (1280 + c) + 9 • (φ ∘ bit) (72770 + c) - const 5) + const 261880) +
        number (φ ∘ bit) (74306 + 4 * c) 4) =
      φ ∘ fun c : Fin (6 * 256) => 16 • (matAct A ((fun c : Fin (5 * 256) => number bit (23 * slot c + 3) 20 - const 523776) -
        fun c : Fin (5 * 256) => small trit c + 9 • number bit (65090 + 6 * c) 6 - const 284) c +
        (small trit (1280 + c) + 9 • bit (72770 + c) - const 5) + const 261880) + number bit (74306 + 4 * c) 4 := by
    rw [ey, matAct_nat]
    funext c
    simp only [Function.comp_apply, small_nat, number_nat, map_add, map_sub, map_nsmul, ← const_nat h1]
  refine image_bind φ (ψ := fun r => (φ ∘ r.1, r.2)) ?_ fun ⟨e, d⟩ => ?_
  · rw [← rounding_nat h1]
    congr 1
    · funext i; exact nth_nat φ τ _
    · rw [← nth_nat']; exact congrArg nth ex
  · refine congrArg (fun m => Circ.ret (some m)) ?_
    simp only [Ready.map]
    congr 1
    funext c; exact number_nat φ bit _ _

theorem finish_nat (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 S) (r : Ready S) (mu : Bytes) :
    finish H A t (φ ∘ s1) (Ready.map φ r) mu = (finish H A t s1 r mu).image φ id := by
  unfold finish
  refine image_bind φ (opens_nat φ (fun i h => absurd h (Nat.not_lt_zero i)) fun i _ => ?_) fun o => ?_
  · rw [← pack_nat]
    congr 1
    funext c
    simp only [Ready.map, Pi.sub_apply, Pi.one_apply, Function.comp, map_sub, h1]
  refine image_bind φ (opens_nat φ (fun i h => absurd h (Nat.not_lt_zero i)) fun i _ => ?_) fun o' => ?_
  · rw [apply_ite φ, ← nth_nat, ← nth_nat]
    have e : ((fun k => t k • (1 : S')) - matAct A (φ ∘ s1)) = φ ∘ ((fun k => t k • (1 : S)) - matAct A s1) := by
      funext k; simp only [matAct_nat, Pi.sub_apply, Function.comp, map_sub, map_smul, h1]
    simp only [e, scaleAct_nat, Ready.map, id]
    congr 2 <;> funext k <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp, map_add, map_sub, map_nsmul]
  refine ite_nat φ ?_ rfl
  · refine image_bind φ (opens_nat φ (fun i h => absurd h (Nat.not_lt_zero i)) fun i _ => ?_) fun o => rfl
    rw [← pack_nat]
    congr 1
    funext c
    have e : ∀ (T : Type) [AddCommGroup T] [Module Fq T] [One T], (const 288 : Vec 5 T) c = const 288 := fun _ _ _ _ => rfl
    simp only [Ready.map, Pi.add_apply, Function.comp, map_add, e, ← const_nat h1]
end Gyre.Circuit.Nat

namespace Gyre.Circuit
theorem natural : Natural := fun _ _ _ _ _ _ _ _ _ h1 =>
  ⟨Nat.keyPrepare_nat h1, Nat.keyFinish_nat, Nat.prepare_nat h1, Nat.finish_nat h1⟩
end Gyre.Circuit
