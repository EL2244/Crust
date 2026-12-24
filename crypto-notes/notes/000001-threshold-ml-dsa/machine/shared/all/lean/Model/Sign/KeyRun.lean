import Model.Sign.Bounds
import Model.Sign.Slots
import Model.Sign.Trit
import Model.Sign.OpenKey
import Model.Sign.CircKeygen
import Model.Sign.Assemble
namespace Sig
open Lean.Grind NP Circ Assemble
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

structure KeyRun where
  a : Nat → FP
  a2 : Nat → FP
  cube : Nat → FP
  src : Nat → FP
  sq : Nat → FP
  root : Nat → FP
  good : Nat → Bool
  c0 : Nat
  c1 : Nat
  o0 : Int
  o1 : Int
  junk : Nat → Nat → FP
  A : Nat → Nat → Rq

namespace KeyRun
variable (k : KeyRun)

def trit (j : Nat) : FP := tritOf (k.a j) (k.a2 j) (k.cube j)
def sP (b : Nat) : NP FP := ofCoeffs (fun n => 3 * k.trit (2 * (256 * b + n)) + k.trit (2 * (256 * b + n) + 1))
def β (n : Nat) : FP := (1 + k.src n / k.root n) / 2
def κ (i : Nat) : FP := numR (drop (20 * i) k.β) 20
def Γ : NP FP := interp ψ (symSlots (fun n => sumTo 11 (fun b =>
  (part 5 20 b * part 5 20 b * slot ψ n (k.sP b)) * slot ψ (255 - n) (k.sP b))))
def x0 : FP := k.Γ.coeff 0 / 25
def x1 : FP := sumTo 127 (fun j => k.Γ.coeff (j + 1) / 25 * (k.Γ.coeff (j + 1) / 25))
def bit0 : FP := round16 (k.junk 6) (k.junk 7) (kgCand k.β k.c0) k.o0 181888
def bit1 : FP := round16 (k.junk 8) (k.junk 9) (kgCand k.β k.c1) k.o1 3184000000
structure True : Prop where
  square : ∀ j, j < 5632 → k.a j * k.a j = k.a2 j
  cube : ∀ j, j < 5632 → k.a j * k.a2 j = k.cube j
  cube_ne : ∀ j, j < 5632 → k.cube j ≠ 0
  sq : ∀ n, n < 30984 → k.src n * k.src n = k.sq n
  sq_ne : ∀ n, n < 30984 → k.sq n ≠ 0
  root : ∀ n, n < 30984 → IsRoot (k.sq n) (k.root n)
  good : ∀ c, c < 6 → bit (k.good c) = kgGoodBit (k.junk c) k.β c
  first : firstTwo k.good = some (k.c0, k.c1)
  r0 : 0 ≤ k.o0 ∧ k.o0 < 𝐏
  r1 : 0 ≤ k.o1 ∧ k.o1 < 𝐏
  e0 : (k.o0 : FP) = k.x0 + numR (kgCand k.β k.c0) 44
  e1 : (k.o1 : FP) = k.x1 + numR (kgCand k.β k.c1) 44

def tritInt (x : FP) : Int := if x = 1 then 1 else if x = -1 then -1 else 0
def s (b : Nat) : NP Int :=
  ofCoeffs (fun n => 3 * tritInt (k.trit (2 * (256 * b + n))) + tritInt (k.trit (2 * (256 * b + n) + 1)))

theorem tritInt_range (x : FP) : -1 ≤ tritInt x ∧ tritInt x ≤ 1 := by
  unfold tritInt; split
  · omega
  · split <;> omega

theorem tritInt_cast {x : FP} (h : x = 0 ∨ x = 1 ∨ x = -1) : ((tritInt x : Int) : FP) = x := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

theorem s_range : InRange 4 4 k.s := by
  intro i _ j hj
  have := tritInt_range (k.trit (2 * (256 * i + j)))
  have := tritInt_range (k.trit (2 * (256 * i + j) + 1))
  rw [s, coeff_ofCoeffs _ hj, part]; split <;> omega

variable {k}

theorem True.sP_eq (h : k.True) {b : Nat} (hb : b < 11) : k.sP b = toP (k.s b) := by
  have tr : ∀ j, j < 5632 → ((tritInt (k.trit j) : Int) : FP) = k.trit j := fun j hj =>
    tritInt_cast (trit_sound (h.square j hj) (h.cube j hj) (h.cube_ne j hj)).2.2.2
  apply ext_coeff; intro n hn
  rw [toP, map_coeff, sP, s, coeff_ofCoeffs _ hn, coeff_ofCoeffs _ hn, Ring.intCast_add, Ring.intCast_mul,
    tr _ (by omega), tr _ (by omega)]
  rfl

theorem True.Γ_eq (h : k.True) : k.Γ = Gamma (part 5 20) (fun b => toP (k.s b)) := by
  rw [Γ, (keygen_round6_gamma (part 5 20) k.sP).2.2, Gamma]
  exact sumTo_congr (fun b hb => by rw [h.sP_eq hb])

theorem True.x_eq (h : k.True) : k.x0 = keyX0 small k.s ∧ k.x1 = keyX1 small k.s := by
  unfold x0 x1
  rw [h.Γ_eq]
  exact ⟨rfl, rfl⟩

theorem True.bits (h : k.True) : ∃ b : Nat → Bool, ∀ n, n < 30984 → k.β n = bit (b n) :=
  exists_bits k.β 30984 (fun n hn => bit_sound (h.sq n hn) (h.root n hn) (h.sq_ne n hn))

theorem True.bits_exact (h : k.True) :
    k.bit0 = iv ((GammaP 16 k.s).coeff 0 ≤ 181888) ∧
    k.bit1 = iv (sum127 (GammaP 16 k.s) (GammaP 16 k.s) ≤ 3184000000) := by
  obtain ⟨b, hb⟩ := h.bits
  have e0 := h.e0
  have e1 := h.e1
  rw [← ZP.intCast_val k.x0] at e0
  rw [← ZP.intCast_val k.x1] at e1
  obtain ⟨-, -, -, q0, q1⟩ := keyTest_correct small (Or.inl rfl) k.junk hb k.good h.good h.first _ _ _ _ h.r0 h.r1 e0 e1
  have v0 := (key_bits small 16 4 4 (by decide) (by decide) (by decide +kernel) (by decide) (by decide) k.s k.s_range).1
  have v1 : ((keyX1 small k.s).val : Int) = sum127 (GammaP 16 k.s) (GammaP 16 k.s) := by
    have m := map_sum127 (S := FP) isHom_intCast (GammaP 16 k.s) (GammaP 16 k.s)
    have lt := key_values_exact_standard k.s k.s_range
    have ge : 0 ≤ sum127 (GammaP 16 k.s) (GammaP 16 k.s) := sumSq_nonneg _ _
    rw [keyX1, sumTo_congr (fun j _ => by rw [gammaPrimeP_eq small 16 (by decide) (by decide +kernel)])]
    refine ((congrArg (fun x : FP => (x.val : Int)) m).symm.trans (ZP.val_intCast _)).trans ?_
    exact Int.emod_eq_of_lt ge lt
  have l0 := k.x0.val_lt
  have l1 := k.x1.val_lt
  rw [← h.x_eq.1] at v0
  rw [← h.x_eq.2] at v1
  refine ⟨q0.trans (iv_congr ?_), q1.trans (iv_congr ?_)⟩
  · rw [← v0]; show _ ≤ (181888 : Int) ↔ _; omega
  · rw [← v1]; show _ ≤ (3184000000 : Int) ↔ _; omega

end KeyRun

end Sig
