import Sponge.ShortBadB
/-! The coins of a new answer. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)

attribute [local irreducible] front mid wide inner
theorem add_le_add' {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind
theorem states_length (s : Sim) : s.states.length = 2 * s.pairs.length := by
  unfold Sim.states
  induction s.pairs with
  | nil => rfl
  | cons e l ih => simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_nil] at ih ⊢; omega
theorem E_le_add {F G : St → Rat} {c : Rat} (h : ∀ u, F u ≤ c + G u) : (unifT St).E F ≤ c + (unifT St).E G := by
  have e : (unifT St).mass = 1 := mass_unif E2E.PF.univ_ne
  have := E_mono (unifT St) h
  rwa [E_add, E_const, e, Rat.one_mul] at this
theorem num_wide {e m k N f w x y z : Rat} (he : 0 ≤ e) (hx : x ≤ e + (2 * k + 1) * (e * e)) (hy : y ≤ f + 2 + w + 2 * N * e) :
    x + ((3 * m + y) * e + (m * (m + 1 + 2 * (k + 1)) + 2 * N * m) * (e * e) + z) ≤
      (3 * (m + 1) + f + w) * e + ((m + 1) * (m + 1 + 1 + 2 * k) + 2 * N * (m + 1)) * (e * e) + z := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hy he
  have h2 := Rat.mul_nonneg he he
  grind
theorem num_block {e m k N f w x y z a b : Rat} (he : 0 ≤ e) (hk : 0 ≤ k) (hN : 0 ≤ N) (hx : x ≤ e + (a * e + b * e))
    (hy : y ≤ f + 1 + w - a - b) :
    x + ((3 * m + y) * e + (m * (m + 1 + 2 * (k + 1)) + 2 * N * m) * (e * e) + z) ≤
      (3 * (m + 1) + f + w) * e + ((m + 1) * (m + 1 + 1 + 2 * k) + 2 * N * (m + 1)) * (e * e) + z := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hy he
  have h2 := Rat.mul_nonneg he he
  have h3 := Rat.mul_nonneg hk h2
  have h4 := Rat.mul_nonneg hN h2
  grind
theorem cast_succ (m : Nat) : ((m + 1 : Nat) : Rat) = m + 1 := Rat.natCast_add ..

end Threshold.Sponge
