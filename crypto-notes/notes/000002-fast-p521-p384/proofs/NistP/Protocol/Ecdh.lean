import NistP.Protocol.Encoding
import NistP.Protocol.EcdsaExec
import NistP.Formulas.PublicInput.XOnly

/-!
# ECDH (SP 800-56A rev. 3, section 5.7.1.2, cofactor one)
-/
namespace NistP.Curve
variable (C : Curve)

/-- `z` is the shared secret for the private key `k` and the public key `P`: the x-coordinate of `k P`. -/
def EcdhSecret (k : C.S) (P : C.Point) (z : C.F) : Prop := ∃ y, IsAff (k • P) z y

variable {C}

theorem EcdhSecret.unique {k : C.S} {P : C.Point} {z z' : C.F} (h : C.EcdhSecret k P z)
    (h' : C.EcdhSecret k P z') : z = z' :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'; (h.unique h').1

/-- STATUS: A shared secret exists exactly if the private key is not zero modulo `n` and the public key
is a finite point. -/
theorem exists_ecdhSecret_iff {k : C.S} {P : C.Point} :
    (∃ z, C.EcdhSecret k P z) ↔ k ≠ 0 ∧ P ≠ 0 := by
  rw [← not_or, ← smul_eq_zero]
  exact ⟨fun ⟨_, _, h⟩ => h.ne_zero, fun h => exists_isAff h⟩

/-- STATUS: Both parties of ECDH compute the same secret. -/
theorem ecdh_agree (a b : C.S) (z : C.F) :
    C.EcdhSecret a (b • C.G) z ↔ C.EcdhSecret b (a • C.G) z := by
  rw [EcdhSecret, EcdhSecret, smul_comm]

/-- STATUS: The secret depends on the x-coordinate of the public key only. -/
theorem ecdh_of_x_eq {k : C.S} {P Q : C.Point} {x y y' z : C.F} (hP : IsAff P x y)
    (hQ : IsAff Q x y') (h : C.EcdhSecret k P z) : C.EcdhSecret k Q z := by
  rcases (hQ.x_eq_iff hP).1 rfl with e | e
  · rwa [e]
  · obtain ⟨w, h⟩ := h
    exact ⟨-w, by rw [e, smul_neg]; exact h.neg⟩

/-- The keys `k` and `-k` give the same secret. -/
theorem ecdh_neg {k : C.S} {P : C.Point} {z : C.F} (h : C.EcdhSecret k P z) :
    C.EcdhSecret (-k) P z :=
  let ⟨w, h⟩ := h; ⟨-w, by rw [neg_smul]; exact h.neg⟩

/-- STATUS: On the coordinates of a finite point of the curve, the executable function returns the reduced shared
secret, and nothing if there is none. -/
theorem exec_ecdh_iff {P : C.Point} {A : ℕ × ℕ} (hP : C.toExec P = some A) {k z : ℕ} :
    Exec.ecdh C.toParams k A = some z ↔ z < C.p ∧ C.EcdhSecret k P z := by
  rw [Exec.ecdh, ← hP, toExec_mul, EcdhSecret, natCast_smul, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨x, y⟩, h, rfl⟩
    obtain ⟨hx, -, h⟩ := toExec_eq_some_iff.1 h
    exact ⟨hx, _, h⟩
  · rintro ⟨hz, y, h⟩
    exact ⟨_, toExec_of_isAff h, ZMod.val_cast_of_lt hz⟩

open PublicInput in
/-- STATUS: ECDH from the x-coordinate alone, as a decision procedure. Let `f = x^3 - 3x + b` and let
`(X, _, Z)` be Jacobian coordinates of `k (f x, f^2)` on the curve scaled by `f`, right whenever `x`
belongs to a point, and arbitrary otherwise. For `k ≠ 0` the test "`f Z^2` is a non-zero square"
accepts exactly the x-coordinates of points, and then `X / (f Z^2)` is the shared secret. -/
theorem ecdh_xonly {x f : C.F} (hf : f = PublicInput.rhs (-3 : C.F) C.b x)
    {Q : PtF (-3 : C.F) C.b f} (hQ : IsAff Q (f * x) (f ^ 2)) {k : ℕ} (hk : (k : C.S) ≠ 0) {X Z : C.F}
    (hrun : (∃ (P : C.Point) (y : C.F), IsAff P x y) → k • Q ≠ 0 →
      Z ≠ 0 ∧ ∃ v, IsAff (k • Q) (X / Z ^ 2) v) :
    ((f * Z ^ 2 ≠ 0 ∧ IsSquare (f * Z ^ 2)) ↔ ∃ (P : C.Point) (y : C.F), IsAff P x y) ∧
      ∀ (P : C.Point) (y : C.F), IsAff P x y → C.EcdhSecret k P (X / (f * Z ^ 2)) := by
  obtain ⟨h1, h2⟩ := xonly_ecdh C hf hQ X Z k
  have key (P : C.Point) (y : C.F) (hP : IsAff P x y) : f * Z ^ 2 ≠ 0 ∧ IsSquare (f * Z ^ 2) ∧
      ∃ y', IsAff ((k : ℤ) • P) (X / (f * Z ^ 2)) y' := by
    obtain ⟨⟨e, he⟩, h3⟩ := h2 P y hP
    have hne : k • Q ≠ 0 := by
      rw [← he, ← map_nsmul, Ne, map_eq_zero_iff _ e.injective, ← natCast_smul, smul_eq_zero]
      exact fun h => h.elim hk hP.ne_zero
    obtain ⟨hZ, hv⟩ := hrun ⟨P, y, hP⟩ hne
    exact h3 hZ (by simpa using hv)
  refine ⟨⟨fun h => h1 h.1 h.2, fun ⟨P, y, hP⟩ => ⟨(key P y hP).1, (key P y hP).2.1⟩⟩, fun P y hP => ?_⟩
  obtain ⟨y', h⟩ := (key P y hP).2.2
  exact ⟨y', by rw [natCast_smul]; simpa using h⟩

end NistP.Curve
