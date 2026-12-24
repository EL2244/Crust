import MoulinTracked.Proof.Lines18.KernAlg

open Finset

namespace MoulinTracked.Proof.Lines18.Kern

def off (c : ℤ) (e : Bool × Bool) (b : Bool) : ℤ := if (e.1 == e.2) = b then (if e.1 then c else -c) else 0

abbrev Low := (Fin 4 → Bool) × Bool × Bool

def lA (ζ : Fin 4 → Bool) (ω : Low) (b : Bool) : ℤ := off 40 ω.2 b + ssum (fun _ => 1) ζ ω.1 b

def k0 (ζ : Fin 4 → Bool) : ℕ := (univ.filter fun x => ζ x = true).card

def expand (k : ℕ) (s : ℤ) : List (ℤ × ℤ) :=
  (pairs k).flatMap fun x => List.replicate x.1 ((x.2.1 : ℤ), s * ((x.2.2 : ℤ) - 4))

lemma low_ms : ∀ ζ : Fin 4 → Bool, ∀ s ∈ [(1 : ℤ), -1], (univ : Finset Low).val.map (fun ω => (lA ζ ω true, lA ζ ω false)) =
    ↑(expand (k0 ζ) s ++ (expand (k0 ζ) s).map (fun x => (-x.1, -x.2)) ++ (expand (4 - k0 ζ) s).map Prod.swap ++
      (expand (4 - k0 ζ) s).map fun x => (-x.2, -x.1)) := by decide +kernel

lemma low_mom : ∀ ζ : Fin 4 → Bool,
    ∑ ω : Low, (lA ζ ω true + lA ζ ω false) * (lA ζ ω true - lA ζ ω false) = 64 * rl (k0 ζ) ∧
    ∑ ω : Low, (lA ζ ω true + lA ζ ω false) ^ 2 * (lA ζ ω true - lA ζ ω false) ^ 2 = 64 * m22 1604 4 (rl (k0 ζ)) ∧
    ∑ ω : Low, (lA ζ ω true + lA ζ ω false) ^ 2 = 64 * 1604 ∧ ∑ ω : Low, (lA ζ ω true - lA ζ ω false) ^ 2 = 64 * 1604 ∧
    ∑ ω : Low, (lA ζ ω true + lA ζ ω false) ^ 3 * (lA ζ ω true - lA ζ ω false) ^ 3 =
      64 * m33 1604 4 (rl (k0 ζ)) (rl (k0 ζ)) (rl (k0 ζ)) ∧
    ∑ ω : Low, (lA ζ ω true + lA ζ ω false) ^ 3 * (lA ζ ω true - lA ζ ω false) = 64 * m31 1604 (rl (k0 ζ)) (rl (k0 ζ)) ∧
    ∑ ω : Low, (lA ζ ω true + lA ζ ω false) * (lA ζ ω true - lA ζ ω false) ^ 3 = 64 * m31 1604 (rl (k0 ζ)) (rl (k0 ζ)) := by
  decide +kernel

end MoulinTracked.Proof.Lines18.Kern
