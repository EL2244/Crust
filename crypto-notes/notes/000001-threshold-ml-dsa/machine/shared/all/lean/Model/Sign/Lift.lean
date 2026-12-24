import Model.Sign.SBase
namespace Sig.Lift
open Lean.Grind Sig

/-- ⌊N/P⌉, written as ⌊N/P + 1/2⌋ = ⌊(2N + P)/2P⌋. -/
def roundP (N : Int) : Int := (2 * N + 𝐏) / (2 * 𝐏)

theorem roundP_exact (N : Int) : 𝐏 * roundP N = N + cmod (-N) 𝐏 := by
  unfold roundP cmod; split <;> omega

/-- The integer before the reduction modulo q: ⌊(q[ΛX]_P + e)/P⌉. -/
def lifted (Λ X e : Int) : Int := roundP (𝐪 * ((Λ * X) % 𝐏) + e)

/-- Step 2 of Lift (specs/moulin-signing.md, section 4.2): put ȳ^(i) = ⌊(q[Λx^(i)]_P + e^(i))/P⌉ mod q; specs/moulin-majority.md,
section 7.2, writes Round(X, dt) for step 2 of Lift. -/
def Round (Λ X e : Int) : Int := lifted Λ X e % 𝐪

/-- specs/moulin-majority.md, section 7.2: call (−q[ΛX]_P − dt) mod± P its residue. -/
def residue (Λ X e : Int) : Int := cmod (-(𝐪 * ((Λ * X) % 𝐏)) - e) 𝐏

theorem residue_bound (Λ X e : Int) :
    -8238285127680 ≤ residue Λ X e ∧ residue Λ X e ≤ 8238285127680 :=
  ⟨(cmod_P _).1, (cmod_P _).2.1⟩

theorem lifted_exact (Λ X e : Int) :
    𝐏 * lifted Λ X e = 𝐪 * ((Λ * X) % 𝐏) + e + residue Λ X e := by
  unfold lifted residue
  rw [roundP_exact]; congr 2; omega

theorem Round_division_free (Λ X e : Int) : Round Λ X e = (e + residue Λ X e) % 𝐪 := by
  have h := lifted_exact Λ X e
  unfold Round
  generalize lifted Λ X e = y at *
  generalize (Λ * X) % 𝐏 = a at *
  generalize residue Λ X e = r at *
  omega

theorem mul_emod_congr (Λ : Int) {X X' : Int} (h : X % 𝐏 = X' % 𝐏) : (Λ * X) % 𝐏 = (Λ * X') % 𝐏 := by
  rw [Int.mul_emod, h, ← Int.mul_emod]

theorem residue_congr (Λ e : Int) {X X' : Int} (h : X % 𝐏 = X' % 𝐏) :
    residue Λ X e = residue Λ X' e := by
  unfold residue; rw [mul_emod_congr Λ h]

def Scale (g Λ : Int) : Prop := 2 * g * 𝐪 * Λ + 1 = 𝐏

theorem sum_lifted (n : Nat) (Λ x : Int) (X e : Nat → Int) (h : sumTo n X % 𝐏 = x % 𝐏) :
    ∃ k : Int, 𝐏 * (sumTo n (fun i => lifted Λ (X i) (e i)) - 𝐪 * k)
      = 𝐪 * Λ * x + sumTo n e + sumTo n (fun i => residue Λ (X i) (e i)) := by
  have h1 : 𝐏 * sumTo n (fun i => lifted Λ (X i) (e i))
      = 𝐪 * sumTo n (fun i => (Λ * X i) % 𝐏) + sumTo n e + sumTo n (fun i => residue Λ (X i) (e i)) := by
    rw [← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add, ← sumTo_add]
    exact sumTo_congr (fun i _ => lifted_exact Λ (X i) (e i))
  have h2 : sumTo n (fun i => (Λ * X i) % 𝐏) % 𝐏 = (Λ * x) % 𝐏 := by
    rw [sumTo_emod (g := fun i => Λ * X i) (fun i _ => Int.emod_emod_of_dvd _ (Int.dvd_refl _)),
      sumTo_mul_left]
    exact mul_emod_congr Λ h
  refine ⟨(sumTo n (fun i => (Λ * X i) % 𝐏) - Λ * x) / 𝐏, ?_⟩
  rw [Int.mul_assoc 𝐪 Λ x]
  generalize sumTo n (fun i => lifted Λ (X i) (e i)) = Y at *
  generalize sumTo n (fun i => (Λ * X i) % 𝐏) = S at *
  generalize Λ * x = L at *
  omega

theorem sum_Round_emod (n : Nat) (Λ : Int) (X e : Nat → Int) :
    sumTo n (fun i => Round Λ (X i) (e i)) % 𝐪 = sumTo n (fun i => lifted Λ (X i) (e i)) % 𝐪 :=
  sumTo_emod (fun _ _ => Int.emod_emod_of_dvd _ (Int.dvd_refl _))

theorem sumTo_bij {R : Type _} [CommRing R] (n : Nat) (π τ : Nat → Nat)
    (hπ : ∀ i, i < n → π i < n) (hτ : ∀ j, j < n → τ j < n)
    (h1 : ∀ i, i < n → τ (π i) = i) (h2 : ∀ j, j < n → π (τ j) = j) (F : Nat → R) :
    sumTo n (fun i => F (π i)) = sumTo n F := by
  have a : sumTo n (fun i => F (π i))
      = sumTo n (fun i => sumTo n (fun j => if j = π i then F j else 0)) :=
    sumTo_congr (fun i hi => by
      rw [sumTo_single n (π i) _ (hπ i hi) (fun j _ hj => by simp [hj])]; simp)
  rw [a, sumTo_comm]
  refine sumTo_congr (fun j hj => ?_)
  rw [sumTo_single n (τ j) _ (hτ j hj) (fun i hi hne => ?_)]
  · simp [h2 j hj]
  · have : j ≠ π i := fun e => hne (by rw [e, h1 i hi])
    simp [this]

theorem residue_eq (Λ X e : Int) : residue Λ X e = cmod ((-(𝐪 * Λ * X) - e) % 𝐏) 𝐏 := by
  have h : (-(𝐪 * ((Λ * X) % 𝐏)) - e) % 𝐏 = (-(𝐪 * Λ * X) - e) % 𝐏 % 𝐏 := by
    rw [Int.mul_assoc]; generalize Λ * X = L; omega
  unfold residue cmod; rw [h]

theorem residue_onto (g Λ e h : Int) (hg : Scale g Λ) : residue Λ (2 * g * (e + h)) e = cmod h 𝐏 := by
  have e1 : 𝐪 * Λ * (2 * g * (e + h)) = (𝐏 - 1) * (e + h) := by
    unfold Scale at hg; rw [← hg]; grind
  rw [residue_eq, e1]
  have : (-((𝐏 - 1) * (e + h)) - e) % 𝐏 % 𝐏 = h % 𝐏 := by omega
  unfold cmod; rw [this]

end Sig.Lift
