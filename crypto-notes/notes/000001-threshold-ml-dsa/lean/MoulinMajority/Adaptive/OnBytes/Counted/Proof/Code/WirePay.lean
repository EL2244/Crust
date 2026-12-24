-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.WirePay`.
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.WireCredit
import MoulinMajority.Counted.Proof.Programs.WirePay
namespace MoulinMajority.Adaptive.OnBytes.Code
export MoulinMajority.Counted.Programs (Pay PayShow Poly steps)
namespace Poly
export MoulinMajority.Counted.Programs.Poly (add «at» le mono pure sup)
end Poly
end MoulinMajority.Adaptive.OnBytes.Code
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option exponentiation.threshold 600
namespace MoulinMajority.Adaptive.OnBytes.Code
attribute [local instance] Bad.none
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
variable {β π e e' : ℕ} {φ : Fees} {P Q : Poly}
variable {G : Setup} {k : Kit G} {E : Library} [L : Lends E G k β π]
variable (E)
include L
theorem paid [h : Pay β π φ e P] (g : P.le Q) : e ≤ Q.at β π φ :=
  (h.out L.large.2.2 (by simp only [Poly.le, decide_eq_true_eq] at g; exact g.1)).trans (Poly.mono g)
theorem paid₀ [h : Pay β π ⟨0, 0, 0, 0⟩ e P] (g : P.le Q) : e ≤ Q.pure β π := by simpa [Poly.at] using paid E (φ := ⟨0, 0, 0, 0⟩) g
theorem bits {a b : ℕ} [h : Pay β π ⟨0, 0, 0, 0⟩ e P] (g : P.le ⟨a, b, 0, 0, 0, 0, 0, 0⟩) : e ≤ a + b * β := by
  simpa [Poly.pure] using paid₀ E g
theorem bits₀ {a : ℕ} [h : Pay β π ⟨0, 0, 0, 0⟩ e P] (g : P.le ⟨a, 0, 0, 0, 0, 0, 0, 0⟩) : e ≤ a := by simpa using bits E g
theorem bitsBig [h : Pay β π ⟨0, 0, 0, 0⟩ e P] (g : P.le ⟨2 ^ 28, 8, 0, 0, 0, 0, 0, 0⟩) : e ≤ big β := bits E g
theorem bitsWide [h : Pay β π ⟨0, 0, 0, 0⟩ e P] (g : P.le ⟨2 ^ 28 + 2 ^ 22, 4, 0, 0, 0, 0, 0, 0⟩) : e ≤ big β := by
  have := bits (e := e) E g; have := L.large.1; unfold big; omega
theorem bitsLow [h : Pay β π ⟨0, 0, 0, 0⟩ e P] (g : P.le ⟨2 ^ 20, 0, 0, 0, 0, 0, 0, 0⟩) : e ≤ β := (bits₀ E g).trans L.large.1
theorem paidShow {n : ℕ} [h : PayShow β π φ e P n] (g : P.le Q) (g' : n ≤ 1 := by decide) : e ≤ Q.at β π φ + φ.show :=
  (h.out L.large.2.2 (by simp only [Poly.le, decide_eq_true_eq] at g; exact g.1)).trans
    (Nat.add_le_add (Poly.mono g) (by simpa using Nat.mul_le_mul_right φ.show g'))

omit L in
/-- Beside the fee of one disclosure, the steps pay ahead for a new link. -/
class PayAhead (β π : ℕ) (φ : Wire.Dues G) (e : ℕ) (P : outParam Poly) (n a : outParam ℕ) : Prop where
  out : β < 2 ^ 257 → P.z = 0 → e ≤ P.at β π φ + n * φ.show + a * φ.ahead
section
omit L
variable {φ : Wire.Dues G} {n n' a a' : ℕ}
instance (priority := 10) [h : PayShow β π φ e P n] : PayAhead β π φ e P n 0 := ⟨fun u z => by simpa using h.out u z⟩
instance : PayAhead β π φ φ.ahead ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ 0 1 := ⟨fun _ _ => by simp⟩
instance [h : PayAhead β π φ e P n a] [h' : PayAhead β π φ e' Q n' a'] : PayAhead β π φ (e + e') (P.add Q) (n + n') (a + a') := ⟨fun u z => by
  simp only [Poly.add] at z
  have := h.out u (by omega); have := h'.out u (by omega)
  simp only [Poly.at, Poly.pure, Poly.add, Nat.add_mul] at *; omega⟩
instance [h : PayAhead β π φ e P n a] [h' : PayAhead β π φ e' Q n' a'] : PayAhead β π φ (max e e') (P.sup Q) (max n n') (max a a') := ⟨fun u z => by
  simp only [Poly.sup] at z
  exact max_le ((h.out u (by omega)).trans (by unfold Poly.at Poly.pure Poly.sup; gcongr <;> exact le_max_left _ _))
    ((h'.out u (by omega)).trans (by unfold Poly.at Poly.pure Poly.sup; gcongr <;> exact le_max_right _ _))⟩
end
theorem paidAhead {φ : Wire.Dues G} {n a : ℕ} [h : PayAhead β π φ e P n a] (g : P.le Q) (g' : n ≤ 1 ∧ a ≤ 1 := by decide) :
    e ≤ Q.at β π φ + φ.show + φ.ahead :=
  (h.out L.large.2.2 (by simp only [Poly.le, decide_eq_true_eq] at g; exact g.1)).trans (Nat.add_le_add
    (Nat.add_le_add (Poly.mono g) (by simpa using Nat.mul_le_mul_right φ.show g'.1)) (by simpa using Nat.mul_le_mul_right φ.ahead g'.2))

variable (k) {X Y : Type}
omit L
abbrev Does (s : ℕ) (r : ℕ → Cost.Rep X) (f : X → W G Y) (r' : ℕ → X → Cost.Rep Y) (P : Poly) : Prop := Made s fun c =>
  ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ (φ : Wire.Dues G) (S : Cost.Rep (Wires G)) x w, r β x w →
    St E δ (vaultPort β φ φ.b) φ.pot any w S (steps (f x)) (r' β x) S c (P.at β π φ)
abbrev DoesShow (s : ℕ) (r : ℕ → Cost.Rep X) (f : X → W G Y) (r' : ℕ → X → Cost.Rep Y) (P : Poly) : Prop := Made s fun c =>
  ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ (φ : Wire.Dues G) (S : Cost.Rep (Wires G)) x w, r β x w →
    St E δ (vaultPort β φ φ.b) φ.pot any w S (steps (f x)) (r' β x) S c (P.at β π φ + φ.show)
abbrev Makes (s : ℕ) (r : ℕ → Cost.Rep X) (f : X → Y) (r' : ℕ → X → Cost.Rep Y) (P : Poly) : Prop := Made s fun c =>
  ∀ (E : Library) (β π : ℕ) [Lends E G k β π] x w, r β x w → Ev E w (f x) (r' β x) c (P.pure β π)
variable {k E} {s m : ℕ} {r : ℕ → Cost.Rep X} {r' : ℕ → X → Cost.Rep Y} {v : Val} {c : Code} {x : X} [L : Lends E G k β π] {φ : Wire.Dues G}
theorem Does.call {f : X → W G Y} (H : Does k s r f r' P) {δ S} (h : Ev E v x (r β) c m) :
    St E δ (vaultPort β φ φ.b) φ.pot any v S (steps (f x)) (r' β x) S (.comp (Made.code H) (.pair (.comp c .fst) .snd))
      (m + P.at β π φ + 5) := St.call h fun w e => Made.spec H E β π δ φ S x w e
theorem DoesShow.call {f : X → W G Y} (H : DoesShow k s r f r' P) {δ S} (h : Ev E v x (r β) c m) :
    St E δ (vaultPort β φ φ.b) φ.pot any v S (steps (f x)) (r' β x) S (.comp (Made.code H) (.pair (.comp c .fst) .snd))
      (m + (P.at β π φ + φ.show) + 5) := St.call h fun w e => Made.spec H E β π δ φ S x w e
theorem Makes.call {f : X → Y} (H : Makes k s r f r' P) (h : Ev E v x (r β) c m) :
    Ev E v (f x) (r' β x) (.comp (Made.code H) c) (m + P.pure β π + 1) := h.comp fun w e => Made.spec H E β π x w e
end MoulinMajority.Adaptive.OnBytes.Code
