import Sylvanite.Spec.Suite
import Sylvanite.Witness.Par
import Meta.Num
import Sylvanite.Witness.ServerLive
import Sylvanite.Witness.LiveSuites
/-!
The OMU and POPRF witnesses in closed form. In the random-oracle model, each attacker has advantage
at least `1 - 2^-70` in the unchanged game (`1 - 2^-50` without the client's proof): against a
weakened suite, or with no bound on its time against the real one. The POPRF rows hold for every
simulator `X`.
-/
open ENNReal
namespace Sylvanite.Witness.Live
open Final Final.Model Suites Bridge
set_option maxRecDepth 8000
set_option exponentiation.threshold 500
variable {t t' x : Bytes} {xs xs' : List Bytes} {Q' : Type} {R' : Q' → Type} {M' : Model Q' R'}
  (X : Simulator (rom Bytes (RB Bytes Block)) M' ℕ)

theorem small_of {ε : ℝ≥0∞} (h : ε ≤ 1 / 2 ^ 75) :
    2 * ε ≤ 1 / 2 ^ 70 ∧ ε + 1 / 2 ^ num(digestBits) ≤ 1 / 2 ^ 70 ∧ ε ≤ 1 / 2 ^ 70 ∧ (2 ^ 22 : ℕ) * ε ≤ 1 / 2 ^ 50 := by
  have k : ∀ {a b : ℝ≥0∞}, a ≠ ⊤ → b ≠ ⊤ → a.toReal ≤ b.toReal → a ≤ b := fun ha hb =>
    (toReal_le_toReal ha hb).1
  refine ⟨(mul_le_mul_right h _).trans (k ?_ ?_ ?_), (add_le_add_left h _).trans (k ?_ ?_ ?_),
    h.trans (k ?_ ?_ ?_), (mul_le_mul_right h _).trans (k ?_ ?_ ?_)⟩ <;>
    first | finiteness | (try rw [toReal_add (by finiteness) (by finiteness)]); simp; norm_num

/-! ### The suites -/

protected theorem _root_.Sylvanite.SuiteId.err_le (s : SuiteId) : s.err ≤ 1 / 2 ^ 75 := by
  refine (toReal_le_toReal (by finiteness) (by finiteness)).1 ?_
  repeat rw [toReal_add (by finiteness) (by finiteness)]
  cases s <;> (simp; norm_num)

protected theorem _root_.Sylvanite.SuiteId.allowed_tagged (s : SuiteId) (ht : s.tagged) (h : Allowed 1 true t xs) :
    Allowed s.P.nMain s.tagged t xs := by
  cases s <;> first | exact absurd ht (by decide) | exact h

/-- The server does not check the client's proof: under 2^22 fixed requests give the key. -/
theorem P192T_noProof_won (h : Allowed 0 true t []) (hn : xs.Nodup) (hl : xs.length = num(probes_P192T + 1))
    (hx : ∀ x ∈ xs, x.length < 65535) :
    let S := withParties SuiteId.P192T.setting (noProof SuiteId.P192T.setting.W)
    1 - 1 / 2 ^ 50 ≤ S.omuAdv (Prober.prober S (rom _ _) t (probeReqs probe_P192T)
      (forge SuiteId.P192T.setting.W probe_P192T SuiteId.P192T.setting.β t) xs) :=
  (tsub_le_tsub_left (le_trans (mul_le_mul_left (Nat.cast_le.2 (by omega)) _)
    (small_of SuiteId.P192T.err_le).2.2.2) _).trans
    (noProof_ge SuiteId.P192T.setting SuiteId.P192T.lens (fun _ _ => SuiteId.P192T.once) probe_P192T (by decide +kernel) hn
      (hl ▸ by decide +kernel) fun x m => ⟨h.1, h.2.1, rfl, by simpa using hx x m⟩)

/-- A request is credited with one output less than it gives. -/
protected theorem _root_.Sylvanite.SuiteId.lessOne_won (s : SuiteId) (h : Allowed s.P.nMain s.tagged t xs) (hn : xs.Nodup) : 1 - 1 / 2 ^ 70 ≤
    (Omu.lessOne (spec s.setting)).omuAdv (Omu.client (Omu.lessOne (spec s.setting)) (rom _ _) t t [xs] s.P.nMain) :=
  (tsub_le_tsub_left (small_of s.err_le).2.2.1 _).trans (lessOne_ge s.setting s.lens (fun _ _ => s.once) h hn)

/-- All requests under a tag count once. -/
protected theorem _root_.Sylvanite.SuiteId.countOnce_won (s : SuiteId) (h : Allowed s.P.nMain s.tagged t xs) (h' : Allowed s.P.nMain s.tagged t xs') (hn : (xs ++ xs').Nodup) :
    1 - 1 / 2 ^ 70 ≤ (Omu.countOnce (spec s.setting)).omuAdv
      (Omu.client (Omu.countOnce (spec s.setting)) (rom _ _) t t [xs, xs'] (s.P.nMain + 1)) :=
  (tsub_le_tsub_left (small_of s.err_le).1 _).trans (countOnce_ge s.setting s.lens (fun _ _ => s.once) h h' hn)

/-- The parties ignore the tag. -/
protected theorem _root_.Sylvanite.SuiteId.noTag_won (s : SuiteId) (ht : s.tagged) (h : Allowed 1 true t xs) (hn : xs.Nodup) (ht' : t' ≠ t) : 1 - 1 / 2 ^ 70 ≤
    (Omu.noTag (spec s.setting) t).omuAdv (Omu.client (Omu.noTag (spec s.setting) t) (rom _ _) t t' [xs] 1) :=
  (tsub_le_tsub_left (small_of s.err_le).2.2.1 _).trans (noTag_ge s.setting s.lens (fun _ _ => s.once) (s.allowed_tagged ht h) hn ht')

/-- The unchanged suite, and a forger without a time bound. -/
protected theorem _root_.Sylvanite.SuiteId.solver_won (s : SuiteId) (h : Allowed 1 s.tagged t [x]) :
    1 - 1 / 2 ^ 70 ≤ (spec s.setting).omuAdv (Omu.solver (spec s.setting) (rom _ _) t x) :=
  (tsub_le_tsub_left (small_of s.err_le).2.2.1 _).trans (solver_ge s.setting s.lens (fun _ _ => s.once) h)

/-- POPRF: the unchanged suite, and a distinguisher without a time bound. -/
protected theorem _root_.Sylvanite.SuiteId.fn_won (s : SuiteId) (h : Allowed 1 s.tagged t [x]) : 1 - 1 / 2 ^ 70 ≤ (spec s.setting).poprfAdv X
    (predict (offline fun pk ref => (spec s.setting).fn pk ref t x) (0, t, x)) :=
  bits_le (fn_ge s.setting s.lens (fun _ _ => s.once) X h) (small_of s.err_le).2.1

/-- POPRF: the server ignores the tag. -/
protected theorem _root_.Sylvanite.SuiteId.oneTag_won (s : SuiteId) (ht : s.tagged) (h : Allowed 1 true t (x :: xs)) (ht' : t ≠ t') :
    1 - 1 / 2 ^ 70 ≤ (oneTag (spec s.setting) t).poprfAdv X (predict (viaTag t
      (clientStart (spec s.setting) t (x :: xs)) (clientFin (spec s.setting))) (0, t', x)) :=
  bits_le (oneTag_ge s.setting s.lens (fun _ _ => s.once) X (s.allowed_tagged ht h) ht') (small_of s.err_le).2.1

/-- POPRF: answers give the simulator no tickets. -/
protected theorem _root_.Sylvanite.SuiteId.noTicket_won (s : SuiteId) (h : Allowed s.P.nMain s.tagged t (x :: xs)) :
    1 - 1 / 2 ^ 70 ≤ Scheme.poprfAdv { spec s.setting with nOut := 0 } X (predict (viaTag t
      (clientStart (spec s.setting) t (x :: xs)) (clientFin (spec s.setting))) (0, t, x)) :=
  bits_le (noTicket_ge s.setting s.lens (fun _ _ => s.once) X h) (small_of s.err_le).2.1

/-- POPRF: outputs do not depend on the symbol. One hash call wins. -/
protected theorem _root_.Sylvanite.SuiteId.noSymbol_won (s : SuiteId) (h : Allowed 1 s.tagged t [x]) :
    1 - 1 / 2 ^ 70 ≤ (withParties s.setting (noSymbol s.setting.W)).poprfAdv X
      (predict (offline (askOne s.setting t x)) (0, t, x)) :=
  bits_le (noSymbol_ge s.setting s.lens (fun _ _ => s.once) X h) (small_of s.err_le).2.1

end Sylvanite.Witness.Live
