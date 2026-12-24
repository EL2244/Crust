import Sylvanite.Spec.Final.QClaimsRedPrf
import Sylvanite.Spec.Final.Defined
/-! The claims of Defined.lean against quantum adversaries. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Quantum

/-- A weighted count of the calls that can read the hash of a tag, with `m` inputs per request. -/
def Count.tags (n : Count) (m : ℕ) : ℕ :=
  n.hash + n.eval + 2 * n.value + n.check + (m + 2) * n.session + 1

/-- Blind gives up with probability `2^-f` and a tag has no hash with probability `2^-t`; `h` is
`Count.tags` and `T` bounds all calls. -/
noncomputable def qfailBound (f t : ℕ) (n : Count) (h T : ℕ) : ℝ≥0∞ :=
  n.session / 2 ^ f + 8 * h ^ 2 / 2 ^ t + (n.key + n.session) * T / 2 ^ num(digestBits / 2 - 10) + T ^ 3 / 2 ^ num(digestBits - 4)

variable {Leak Leak₀ : Type} {M : Reg Bytes} (Γ : Play (Qrom M) Leak)

/-- As `Defined` against quantum adversaries, with the ideal world left to `Thin.Refuses`: the real servers fail with at
most `qfailBound`. The bound of `popriv1` adds that of `QPrivate`. -/
structure QDefined (S : Scheme Bytes (Bridge.RB Bytes Block) Leak) (k : Numbers) (w : ℕ)
    (ok : Bytes → List Bytes → Prop) (f t : ℕ) : Prop where
  real : ∀ (A : (Qrom M).Adv Srv _ Unit) n T, AtServers A n → n.work ≤ T →
    Γ.servers (S.failing ok A) ≤ qfailBound f t n (n.tags S.nOut) T
  popriv1 : ∀ A n T, Within A Pop1.calls (fun _ => []) n → n.work + 2 ^ 11 * n.session ≤ T →
    gap (Γ.servers (Prod.fst <$> wrap (transEach false) A ()))
      (Γ.servers (Prod.fst <$> wrap (transEach true) A ())) ≤
      2 * k.qmade n.session (n.light w) T + 2 * qfailBound f t n (n.tags S.nOut) T

/-- The claims for a suite, with the lengths that SPEC 9.3 and 9.4 allow. -/
def Data.QDefined {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (φ : ℕ → Leak) (k : Numbers)
    (w f t : ℕ) : Prop :=
  Final.QDefined Γ (D.spec.mapLeak φ) k w (Allowed P.nMain (P.e != 0)) f t

open Seeding Bridge QPrf in
/-- In the ideal world of the POPRF simulator `Y u a` an admissible call fails with at most the distance of that world more than
`F`, the bound for the servers. The distance is that of `Thin.PseudorandomG` and `Thin.PseudorandomAt`, at the counts `seen n`. -/
def Thin.Refuses {P : Params} {C : Consts P} {N : Proofs P C.hashes} (U : Thin C N) (T : Setting C N)
    (π : (C.suite N).pk.Proof) (κ₁ : ∀ u, (regE T U.E (u + 1) M).D ↪ ℕ) (κ₂ : ∀ u, domO C N (u + 1) M ↪ ℕ) (J : Maker C N)
    (S : Scheme Bytes (RB Bytes Block) Leak) (k : Numbers) (seen : Count → Count) (r : Count → ℕ)
    (see : (Qrom M).Adv Srv (Srv.Ans Leak) Bool → (Qrom M).Adv Srv (Srv.Ans Leak₀) Bool)
    (rest : (Qrom M).Adv Srv (Srv.Ans Leak₀) Bool → RestS T M Bool)
    (Y : ℕ → ℕ → QSim (RB Bytes Block) (RB Bytes Block) M Leak) (F : Count → ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : (Qrom M).Adv Srv _ Unit) n q u (e a : ℕ+) V, AtServers A n → Aims A q → n.key = u + 1 → n.eval ≤ e →
    n.aim q ≤ a → (seen n).work + 2 ^ 11 * n.session ≤ V →
    let B := S.failing (Allowed P.nMain (P.e != 0)) A
    let d := U.dist T π κ₁ κ₂ J k u (rest (see B)) e a (seen n).few (r n) V + rt n.key / 2 ^ 115
    S.ideal (Y u a).simulator B true ≤ F n V + (2 * d + k.qseen (seen n) V) ∧
    U.FrugalM T π J u (rest (see B)) (see B) V (seen n).ops n.eval

end Sylvanite.Final
