import Gyre.Reshare.Witness.Move
import Gyre.Reshare.Proof.Carry
/-! # Witness: honest parties make a key, move it to a committee with other points and bounds, and hold it there -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows View Members Coins Suite)
variable {p : Setup} {Γ : Suite}

/-- Witness, for any good circuit and each key. Honest members of a fit committee make that key and move it to another fit committee.
Then all conditions of a win but the signature hold: the honest newcomers store shares of the key's secret under a fit name, the key
is protected, and no message has an excuse. -/
theorem reshares (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) (c₁ c₂ : Committee p) (r₁ r₂ : ℕ) (hp₁ : Roomy c₁ r₁ 14488)
    (hp₂ : Roomy c₁ r₂ (1280 * c₂.f)) (ok₂ : c₂.Ok) (f₁ : c₁.Fit) (f₂ : c₂.Fit) (hl : 2 * #(honest c₁) ≤ p.procs)
    (k : KeyDraw) : ∃ (ω : Coins p) (s : State p) (name : Name p) (P : Vec 5 Fq[X]), Reached Γ H E ω s ∧ name.root.com = c₁ ∧
      name.com = c₂ ∧ name.Fit ∧ s.Protects name.root ∧ (∀ m, ¬ s.Excused name.root m) ∧
      name.key = (k.2.2, image (E k.2.2) k.key) ∧ (∀ i, (P i).natDegree ≤ c₂.f ∧ (P i).eval 0 = modq k.key.1 i) ∧
      ∀ j ∈ honest c₂, s.stored j name = some fun i => (P i).eval (c₂.point j) := by
  obtain ⟨d, -, -, hd⟩ := key_coins (H := H) (E := E) G c₁ r₁ hp₁ (by omega) k
  obtain ⟨ω, hω⟩ := first_batch c₁ (by omega) d
  obtain ⟨s₀, root, h₀, n₀, e, rfl, hr, fit, z, -⟩ := hd ω hω
  obtain ⟨s, M, V, h, -, z'⟩ := h₀.moves G c₂ r₂ hp₂ ok₂ (by omega)
  refine ⟨ω, s, .moved root c₂ r₂ M V, _, h.reached, congrArg Name.com hr, rfl, ⟨fit f₁, f₂⟩,
    h.runs.protects G h.reached (Name.Fit.root (n := root) (fit f₁)) ?_, h.runs.not_excused G h.reached (by simp) _,
    e, fun i => ⟨h.low i, (z' i).trans (congrFun z i)⟩, h.stored⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl) _ _ ⟨⟩
  exact f₂

/-- Nine parties, with dealings of up to `rows` rows. The first committee has four members at the points 1 to 4, threshold 3 and bound 1,
and one of them is corrupt. The second has the other five at the odd points 9 to 17, threshold 5 and bound 2. -/
abbrev nine (rows : ℕ) : Setup := ⟨9, 5, 2, rows, 11, {3}, fun r _ => r.getD 0⟩
variable {n : ℕ}
def first : Committee (nine n) := ⟨{0, 1, 2, 3}, fun j => ((j.val + 1 : ℕ) : Fq), 3, 1⟩
def second : Committee (nine n) := ⟨{4, 5, 6, 7, 8}, fun j => ((2 * j.val + 1 : ℕ) : Fq), 5, 2⟩
theorem lt9 (j : Party (nine n)) : j.val < 9 := j.isLt
theorem cast_inj {a b : ℕ} (ha : a < 100) (hb : b < 100) (h : (a : Fq) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by unfold q; omega), Nat.mod_eq_of_lt (by unfold q; omega)] at h
  exact h
theorem cast_ne {a : ℕ} (ha : 0 < a) (ha' : a < 100) : (a : Fq) ≠ 0 := fun h => by
  rw [ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd ha h
  unfold q at this; omega
theorem first_ok : (first (n := n)).Ok := by
  refine ⟨show #({0, 1, 2, 3} : Finset (Fin 9)) ≤ 5 by decide, le_rfl, show 3 ≤ #({0, 1, 2, 3} : Finset (Fin 9)) by decide,
    show 1 ≤ 2 by decide, fun i _ j _ h => Fin.ext ?_, fun j _ => cast_ne (by omega) (by have := lt9 j; omega)⟩
  have := cast_inj (by have := lt9 i; omega) (by have := lt9 j; omega) h
  omega
theorem second_ok : (second (n := n)).Ok := by
  refine ⟨show #({4, 5, 6, 7, 8} : Finset (Fin 9)) ≤ 5 by decide, le_rfl, show 5 ≤ #({4, 5, 6, 7, 8} : Finset (Fin 9)) by decide,
    le_rfl, fun i _ j _ h => Fin.ext ?_, fun j _ => cast_ne (by omega) (by have := lt9 j; omega)⟩
  have := cast_inj (by have := lt9 i; omega) (by have := lt9 j; omega) h
  omega
theorem first_fit : (first (n := n)).Fit := show #(({3} : Finset (Fin 9)) ∩ {0, 1, 2, 3}) ≤ 1 by decide
theorem second_fit : (second (n := n)).Fit := show #(({3} : Finset (Fin 9)) ∩ {4, 5, 6, 7, 8}) ≤ 2 by decide
theorem honest_first : #(honest (first (n := n))) = 3 := show #(({0, 1, 2, 3} : Finset (Fin 9)) \ {3}) = 3 by decide
theorem honest_second : #(honest (second (n := n))) = 5 := show #(({4, 5, 6, 7, 8} : Finset (Fin 9)) \ {3}) = 5 by decide
theorem roomy_first {r v : ℕ} (h : r ≤ n) (hv : v ≤ r * 2) : Roomy (first (n := n)) r v :=
  ⟨first_ok, honest_first.ge, honest_first.le.trans (show 3 ≤ 3 + 1 by decide), fun _ _ => by
    rw [honest_first]; exact hv.trans_eq (congrArg (· * 2) (min_eq_right h).symm)⟩
theorem roomy_second {r v : ℕ} (h : r ≤ n) (hv : v ≤ r * 3) : Roomy (second (n := n)) r v :=
  ⟨second_ok, honest_second.ge, honest_second.le.trans (show 5 ≤ 5 + 2 by decide), fun _ _ => by
    rw [honest_second]; exact hv.trans_eq (congrArg (· * 3) (min_eq_right h).symm)⟩
/-- The premises of the witnesses hold at these committees, for an attempt of `v` values. -/
theorem roomy_nine {v : ℕ} (h : 7244 ≤ n) (hv : v ≤ n * 3) : Roomy (first (n := n)) 7244 14488 ∧
    Roomy (first (n := n)) 1280 (1280 * (second (n := n)).f) ∧ Roomy (second (n := n)) n v ∧ (first (n := n)).Fit ∧
    (second (n := n)).Fit ∧ 2 * #(honest (first (n := n))) + #(honest (second (n := n))) ≤ (nine n).procs :=
  ⟨roomy_first h (by omega), roomy_first (by omega) le_rfl, roomy_second le_rfl hv, first_fit, second_fit,
    by rw [honest_first, honest_second]⟩
end Gyre.Reshare.Witness
