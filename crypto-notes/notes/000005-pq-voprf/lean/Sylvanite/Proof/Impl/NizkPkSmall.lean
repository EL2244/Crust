import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.NizkPkDefs
import Sylvanite.Proof.Impl.ProtoDefs
import Sylvanite.Spec.Lemmas.Math.Nizk.KeySuites
import Sylvanite.Proof.Math.Nizk.Key
import Sylvanite.Proof.Math.PkCert.SuiteTables
import Sylvanite.Proof.Math.Protocol.Suites
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Projection.Check
/-! The witnesses that KeyGen draws do not wrap modulo `q`. -/
open Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Math.PkCert
variable {P : Params}

/-- Side conditions on the layout, for `l = ‖t‖₁`. -/
def wrapOk (L : KeyLayout P) (l : ℤ) : Bool :=
  4 * ((first₁ P * P.N : ℕ) : ℤ) ≤ L.C.B2 && 4 * ((P.m * ((P.e + 1) * P.m) * P.N : ℕ) : ℤ) ≤ L.C.B2 &&
  (((P.e + 1) * P.d : ℕ) : ℤ) * l ^ 2 ≤ 4 * L.C.B2 &&
  [L.C.g₀, L.C.g₁, L.C.g₂].all fun G => !G.spectral ||
    (List.range (P.N / 2)).all fun i => G.bd i + (P.N / 2 : ℕ) * G.F2 < P.q

theorem nsqV_le_pk {ι : Type} [Fintype ι] {N : ℕ} [NeZero N] (E : ι → Neg ℤ N) {b : ℤ}
    (h : ∀ a u, 2 * |Neg.coeff (E a) u| ≤ b) : 4 * Neg.nsqV E ≤ ((Fintype.card ι * N : ℕ) : ℤ) * b ^ 2 := by
  have : ∀ a u, 4 * Neg.coeff (E a) u ^ 2 ≤ b ^ 2 := fun a u => by
    have := h a u; have := abs_nonneg (Neg.coeff (E a) u); rw [← sq_abs]; nlinarith
  simp only [Neg.nsqV, Neg.nsq, mul_sum]
  refine (sum_le_sum fun a _ => sum_le_sum fun u _ => this a u).trans (le_of_eq ?_)
  simp [mul_assoc]

theorem SmallWit.noWrap {L : KeyLayout P} {w : P.PkWit} (hw : SmallWit w) {l : ℤ} (hl : Neg.l1 P.t ≤ l)
    (h : wrapOk L l = true) : NoWrap L w := by
  simp only [wrapOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.mem_range] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_, fun G hG hs => (h3 G hG).resolve_left (by simp [hs])⟩
  · have := nsqV_le_pk (grp₀ w.Pr w.Pu) (b := 4) fun a u => by
      rcases a with a | a
      · have := hw.Pr a.1 a.2 u; change 2 * |Neg.coeff (w.Pr a.1 a.2) u| ≤ 4; omega
      · have := hw.Pu a.1 a.2 u; change 2 * |Neg.coeff (w.Pu a.1 a.2) u| ≤ 4; omega
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
    unfold first₁ at h0; omega
  · have := nsqV_le_pk (grp₁ w.Pv) (b := 4) fun a u => by
      have := hw.Pv a.1 a.2 u; change 2 * |Neg.coeff (w.Pv a.1 a.2) u| ≤ 4; omega
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    omega
  · have := nsqV_le_pk w.kt (b := l) fun a u => (hw.kt a u).trans hl
    simp only [Fintype.card_fin] at this
    omega

theorem l1_ofList_pk {d : ℕ} [NeZero d] (a : List ℤ) :
    Neg.l1 (Neg.ofList d a) = ((List.range d).map fun i => |a.getD i 0|).sum := by
  simp only [Neg.l1, coeff_ofList]
  rw [Fin.sum_univ_eq_sum_range (fun i => |a.getD i 0|), ← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range]

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.pkNoWrap (s : SuiteId) {w} (hw : SmallWit w) : NoWrap s.layout w :=
  hw.noWrap (l := s.l1) (by cases s <;> exact (l1_ofList_pk _).trans_le (by decide +kernel)) (by cases s <;> decide +kernel)

end Sylvanite.Impl
