import Sylvanite.Spec.Claims.Rom
import Sylvanite.Spec.Code.Uc
import Sylvanite.Spec.Uc.JkxClaims
import Sylvanite.Spec.Traced.Final.Mode
import Sylvanite.Spec.Lemmas.Math.Final.Basic
/-!
The premises of the last clause of `Claim.uc` are met together, by an environment that makes every kind of call, and
`Untouched` separates strings.
-/
namespace Sylvanite.Witness.UcPremises
open Final Uc Model

/-- The tag word of a suite, for index 0. -/
noncomputable def tagged (s : SuiteId) (kind : Byte) : Bytes := [0, 0, 0, 0, kind, .ofNat 8 s.row.C.id, 1, 0x53]

/-- The tags of other suites are free, those of the suite are not. Its calls of H1 are untouched, those of H2 are not. -/
theorem separates (s s' : SuiteId) : (free s.row.C (tagged s' 2) ↔ s ≠ s') ∧ (Untouched s.row.C (tagged s' 2) ↔ s ≠ s') ∧
    ¬ free s.row.C (tagged s 1) ∧ Untouched s.row.C (tagged s 1) := by
  unfold Untouched Uc.free
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases s <;> cases s' <;> simp only [ne_eq, reduceCtorEq, not_true, not_false_iff, iff_true, iff_false] <;> decide

variable {Leak : Type} {free : Bytes → Prop} {len : ℕ}

theorem pays {G RG α w q n} {k : RG q → Comp G RG α} (h : w q ≤ n) (hk : ∀ r, (k r).Cost w (n - w q)) :
    (Comp.ask q >>= k).Cost w n := .query' hk (by omega)

/-- A session and an offline evaluation of `x`, a hash call `a` through the adversary, a shared one `b`, and a compromise. -/
noncomputable def visit (x : Jkx.Input len) (a b : Bytes) (h : free b) : Jkx.Env Rom free len Leak Bool := do
  let k ← call (RG := Jkx.Call.Ans _ Leak) (.party .init)
  let _ ← call (RG := Jkx.Call.Ans _ Leak) (.party (.eval 0 [] x))
  let r ← call (RG := Jkx.Call.Ans _ Leak) (.adv (.key 0 (k.2.2.headD [])))
  let _ ← call (RG := Jkx.Call.Ans _ Leak) (.party (.sndr 0))
  let p ← call (RG := Jkx.Call.Ans _ Leak) (.adv (.req 0 (r.2.2.headD [])))
  let _ ← call (RG := Jkx.Call.Ans _ Leak) (.adv (.resp 0 (p.2.2.headD [])))
  let _ ← call (RG := Jkx.Call.Ans _ Leak) (.party (.offline x))
  let _ ← Comp.ask (R := SumR (SumR Rom.RE _) (Jkx.Call.Ans _ Leak)) (.inl (.inr a))
  let _ ← call (RG := Jkx.Call.Ans _ Leak) (.hash b h)
  let _ ← call (RG := Jkx.Call.Ans _ Leak) (.adv .compromise)
  pure true

theorem bounded (x : Jkx.Input len) (a b) (h : free b) : Jkx.Bounded (visit (Leak := Leak) x a b h) ⟨1, 1, 1, 1, 1, 1⟩ := by
  constructor <;> (iterate 10 refine pays (Nat.le_of_ble_eq_true rfl) fun _ => ?_) <;> exact .pure ..

/-- In each suite with one input per request, with all untouched strings shared. -/
theorem met (s : SuiteId) (h : s.row.P.nMain = 1) (x : Jkx.Input 32) :
    (∀ x : Jkx.Input 32, s.row.Allowed [] [x.1]) ∧
      Jkx.Bounded (visit (free := Untouched s.row.C) (Leak := Leak) x (tagged s 2) (tagged s 1) (separates s s).2.2.2) ⟨1, 1, 1, 1, 1, 1⟩ ∧
      ucWork (Jkx.Tally.count ⟨1, 1, 1, 1, 1, 1⟩) 1 1 ≤ 2 ^ 45 :=
  ⟨fun x => by simpa [Claim.Row.Allowed, Final.Allowed, x.2] using h.symm, bounded .., by decide⟩

theorem some_suite : SuiteId.P192T.row.P.nMain = 1 := by decide

/-- The way in which the games with traces may use the API that has every check on. -/
def checked : Impl.Code.Mode := ⟨true, true, true, true, true⟩

end Sylvanite.Witness.UcPremises
