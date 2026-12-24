import Nunatak.Engine.Keygen.Proof.Coupling.World
import Nunatak.Engine.Keygen.Proof.Completes.Values
/-! # The law of the key, and a coupling along fibres

Uniform digits give a key of the stock distribution (`keyOf_law`), so a uniform seed and uniform digits, each shifted by
fixed values, give the ideal key (`keyLaw_eq`). A uniform value is coupled with an independent copy and a fresh first part,
so that a map that is one to one on each fibre takes the same value at both (`joint_fibres`). -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

/-! ## The key of uniform digits -/

/-- Two digits as one value below nine. -/
def nine (x x' : ZMod 3) : Fin 9 := ⟨3 * x.val + x'.val, by have := x.val_lt; have := x'.val_lt; omega⟩

theorem nine_inj {x x' y y' : ZMod 3} (h : nine x x' = nine y y') : x = y ∧ x' = y' := by
  revert x x' y y'; decide

/-- The digits as values below nine, one for each coefficient of the key. -/
def nines (x : Digits) : Vec 5 (Fin 9) × Vec 6 (Fin 9) :=
  (fun i => nine (digitAt x (2 * i)) (digitAt x (2 * i + 1)),
    fun i => nine (digitAt x (2 * (5 * 256 + i))) (digitAt x (2 * (5 * 256 + i) + 1)))

theorem nines_injective : Injective nines := by
  intro x y h
  have hc : ∀ c < 2816, digitAt x (2 * c) = digitAt y (2 * c) ∧ digitAt x (2 * c + 1) = digitAt y (2 * c + 1) := by
    intro c hc
    by_cases h1 : c < 5 * 256
    · exact nine_inj (congrFun (congrArg Prod.fst h) ⟨c, h1⟩)
    · obtain ⟨i, rfl⟩ : ∃ i, c = 5 * 256 + i := ⟨c - 5 * 256, by omega⟩
      exact nine_inj (congrFun (congrArg Prod.snd h) ⟨i, by omega⟩)
  funext e
  have he := e.isLt
  have h2 : digitAt x e = digitAt y e := by
    rcases Nat.mod_two_eq_zero_or_one e with h0 | h0
    · rw [show (e : ℕ) = 2 * (e / 2) by omega]; exact (hc _ (by omega)).1
    · rw [show (e : ℕ) = 2 * (e / 2) + 1 by omega]; exact (hc _ (by omega)).2
  simpa only [digitAt, dif_pos he] using h2

theorem card_nines {n a b : ℕ} (h : n = 2 * (a + b)) :
    Nat.card (Fin n → ZMod 3) = Nat.card ((Fin a → Fin 9) × (Fin b → Fin 9)) := by
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, h]
  rw [← pow_add, pow_mul]; rfl

theorem nines_bijective : Bijective nines :=
  (Nat.bijective_iff_injective_and_card _).2 ⟨nines_injective, card_nines (by norm_num)⟩

/-- Uniform digits give a key of the stock distribution. -/
theorem keyOf_law : (unif Digits).map keyOf = Stock.key := by
  let f : Vec 5 (Fin 9) × Vec 6 (Fin 9) → Pair := fun b => (fun i => -4 + (b.1 i).val, fun i => -4 + (b.2 i).val)
  have e : keyOf = f ∘ Equiv.ofBijective nines nines_bijective := by
    funext x
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    all_goals simp only [keyOf, f, comp_apply, Equiv.ofBijective_apply, nines, nine]; push_cast; ring
  rw [e, ← PMF.map_comp, unif_map_equiv]
  refine ext_mean fun g => ?_
  rw [mean_map, mean_unif_prod]
  simp only [Stock.key, boxInt, mean_bind', mean_map', mean_pure']
  rfl

theorem xor_xor (x y : Rho) : xor (xor x y) y = x :=
  funext fun i => Fin.ext (by simp only [Keygen.xor, Honest.byte_xor_val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])

/-- A uniform seed and uniform digits, each shifted by fixed values, give the ideal key. -/
theorem keyLaw_eq (ρ₁ ρ₂ : Rho) (y : Digits) :
    (unif (Digits × Rho)).map (fun a => (xor (xor a.2 ρ₂) ρ₁, keyOf (a.1 + y))) = keyLaw := by
  let e : Rho ≃ Rho := ⟨fun ρ => xor (xor ρ ρ₂) ρ₁, fun ρ => xor (xor ρ ρ₁) ρ₂, fun ρ => by simp only [xor_xor],
    fun ρ => by simp only [xor_xor]⟩
  refine ext_mean fun g => ?_
  rw [mean_map, mean_unif_prod, mean_comm, keyLaw, mean_bind]
  refine Eq.trans (congrArg _ (funext fun ρ => ?_)) (mean_unif_equiv e _)
  rw [← keyOf_law, mean_map, mean_map]
  exact mean_unif_equiv (Equiv.addRight y) fun d => g (e ρ, keyOf d)

/-! ## A coupling along fibres -/

/-- Let `τ` be one to one on each fibre of the first part under `e`. A uniform value is then coupled with an independent
uniform value and the image under `k` of a fresh first part, so that `τ` agrees at the two values and the fresh part is the
first value's. -/
theorem joint_fibres {P A R B : Type} [Fintype P] [Nonempty P] [Fintype A] [Nonempty A] [Finite R] (e : P ≃ A × R)
    (τ : P → R) (hτ : ∀ p p', (e p).1 = (e p').1 → τ p = τ p' → p = p') (k : A → B) :
    Joint (fun p (b : P × B) => τ p = τ b.1 ∧ b.2 = k (e p).1) (unif P)
      ((unif P).bind fun p' => ((unif A).map k).map (p', ·)) := by
  have hi : ∀ a, Injective fun r => τ (e.symm (a, r)) := fun a r r' h => by
    have := hτ _ _ (by simp) h
    simpa using this
  let T : A → R ≃ R := fun a => Equiv.ofBijective _ (hi a).bijective_of_finite
  let s : A → P → P := fun a p => e.symm (a, (T a).symm (τ p))
  have s1 : ∀ a p, (e (s a p)).1 = a := fun a p => by simp [s]
  have s2 : ∀ a p, τ (s a p) = τ p := fun a p => (T a).apply_symm_apply (τ p)
  have s3 : ∀ a p, s (e p).1 (s a p) = p := fun a p => hτ _ _ (s1 _ _) (by rw [s2, s2])
  let E : P × A ≃ A × P := ⟨fun z => ((e z.1).1, s z.2 z.1), fun z => (s z.1 z.2, (e z.2).1),
    fun z => by simp only [s1, s3], fun z => by simp only [s1, s3]⟩
  have j := Joint.of_map (Rel := fun p (b : P × B) => τ p = τ b.1 ∧ b.2 = k (e p).1) (unif (P × A))
    (fun z => s z.2 z.1) (fun z => (z.1, k z.2)) fun z _ => ⟨s2 _ _, by rw [s1]⟩
  have e1 : (unif (P × A)).map (fun z => s z.2 z.1) = unif P := ext_mean fun g => by
    rw [mean_map]
    refine (mean_unif_congr E fun z => g z.2).trans ?_
    rw [mean_unif_prod]; exact mean_const (unif A) (mean (unif P) g)
  have e2 : (unif (P × A)).map (fun z => (z.1, k z.2)) = (unif P).bind fun p' => ((unif A).map k).map (p', ·) :=
    ext_mean fun g => by simp only [mean_map, mean_bind, mean_unif_prod]
  rwa [e1, e2] at j

end Nunatak.Engine.Keygen.Couple
