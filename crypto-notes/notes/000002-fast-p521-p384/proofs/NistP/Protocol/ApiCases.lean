import NistP.Protocol.Api
import NistP.Protocol.ApiMoreExec
import NistP.Protocol.Standards.Sec1Thm

/-!
# Cases of the specification on bytes
-/
namespace NistP
open Api Tie

/-- STATUS: `decompress` turns the compressed encoding of a finite point into `x || y` and refuses every other string. -/
theorem Curve.api_decompress_cases {C : Curve} (bs : Bytes) :
    (∀ P : C.Point, P ≠ 0 → bs = C.encodeC P → Api.decompress C.toParams bs = (.ok, C.encodeXY P)) ∧
    ((¬ ∃ P : C.Point, P ≠ 0 ∧ bs = C.encodeC P) → Api.decompress C.toParams bs = (.invalid, zeros (2 * C.bytes))) := by
  refine ⟨fun P h e => by rw [Curve.api_decompress, Curve.decodeC_eq_some_iff.2 ⟨h, e⟩], fun h => ?_⟩
  rw [Curve.api_decompress]
  cases e : C.decodeC bs with
  | none => rfl
  | some P => exact absurd ⟨P, Curve.decodeC_eq_some_iff.1 e⟩ h

/-- STATUS: On both curves, signing returns each of its three statuses for some input, ECDH and addition return that for the point at
infinity, and a pair off the curve is refused. -/
theorem statuses_occur : ∀ c ∈ [params384, params521],
    let one := beBytes c.bytes 1
    let g := beBytes c.bytes c.gx ++ beBytes c.bytes c.gy
    (ecdsaSign c one one one).1 = .ok ∧ (ecdsaSign c one one (beBytes c.bytes (c.n - c.gx % c.n))).1 = .infinity ∧
    (ecdsaSign c (zeros c.bytes) one one).1 = .invalid ∧ (ecdh c (beBytes c.bytes c.n) g).1 = .infinity ∧
    (add c g g).1 = .ok ∧ (add c g (beBytes c.bytes c.gx ++ beBytes c.bytes (c.p - c.gy))).1 = .infinity ∧
    pointCheck c (beBytes c.bytes c.gx ++ beBytes c.bytes (c.gy + 1)) = .invalid := by decide +kernel

/-- STATUS: On both curves, `G` followed by the multiple that `prepare` computes is trusted, and `G` followed by `G` is not. -/
theorem trusted_prepare_g : ∀ c ∈ [params384, params521], trusted c (prepare c (Exec.encodeXY c c.g)) = true ∧
    trusted c (Exec.encodeXY c c.g ++ Exec.encodeXY c c.g) = false := by decide +kernel

/-- The theorems on the standards apply to both curves. -/
example (d m : Bytes) := Nist.p384.ecdh_any d m
example (d m : Bytes) := Nist.p521.ecdh_any d m

/-- A key in the uncompressed form is never the point at infinity. -/
example {K} {T : Standards.Domain K} {c} (h : Nist T c) (m : Bytes) : point T m ≠ some none := fun e => by
  simpa [Standards.Sec1.pointToOctets] using ((h.round_trip ..).1 e).2

end NistP
