import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.ReduceSharpPrices
import Sylvanite.Proof.Impl.ReduceChainSuites
import Sylvanite.Proof.Impl.ReduceFastSuites
import Sylvanite.Proof.Impl.ReduceGuessSharpSuites
/-! The claims with running time for the suites. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Impl.Chain.Fine
open Cost Final Suites Leak Leak.Bound
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.quickLong (s : SuiteId) (col O st msg l) (w : Guess.Wf 0 st) (f : Guess.Five l msg) : Guess.Rd O s.rust.id col st 7#u8 msg
    (fun _ => True) ⟨num(stepsQuickLongT) + 203 * l, l + 262144, bif s.tagged then 67 else 2, num(bytesQuick + bytesTags + 67 * 65534) + 2 * l⟩ := by
  obtain ⟨c, t, n, ks, ls⟩ := st
  cases s
  · rw [show suites.P192T.id = 2#u8 by unfold suites.P192T; rfl]
    exact @B.cost Wt.steps _ _ _ _ _ _ (@Bounds.P192T.quick_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals f.1 f.2)
      (by simp only [Bound.Cost.Le, cond]; omega)
  · rw [show suites.V192.id = 3#u8 by unfold suites.V192; rfl]
    exact @B.cost Wt.steps _ _ _ _ _ _ (@Bounds.V192.quick_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals f.1 f.2)
      (by simp only [Bound.Cost.Le, cond]; omega)
  · rw [show suites.V192T.id = 4#u8 by unfold suites.V192T; rfl]
    exact @B.cost Wt.steps _ _ _ _ _ _ (@Bounds.V192T.quick_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals f.1 f.2)
      (by simp only [Bound.Cost.Le, cond]; omega)
  · rw [show suites.B192.id = 5#u8 by unfold suites.B192; rfl]
    exact @B.cost Wt.steps _ _ _ _ _ _ (@Bounds.B192.quick_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals f.1 f.2)
      (by simp only [Bound.Cost.Le, cond]; omega)

protected theorem _root_.Sylvanite.SuiteId.linesLong (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) (cf) :
    Lines cx cf (longLine (bif s.tagged then 66 else 1)) longJudge := by
  refine lines_long (s.lines e cf) (by cases s <;> decide) fun sv m w z hm ht => ?_
  cases s
  · exact fits_of (fun O => @Bounds.P192T.fast_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv z m w
      ((@Bounds.P192T.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1 hm) ht (by dsimp only [cond]; omega)
  · exact fits_of (fun O => @Bounds.V192.fast_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv z m w
      ((@Bounds.V192.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1 hm) ht (by dsimp only [cond]; omega)
  · exact fits_of (fun O => @Bounds.V192T.fast_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv z m w
      ((@Bounds.V192T.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1 hm) ht (by dsimp only [cond]; omega)
  · exact fits_of (fun O => @Bounds.B192.fast_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) cf cx sv z m w
      ((@Bounds.B192.ctx Wt.steps (Hasher.oracle O) _ (HB.oracle O)).within e).1 hm) ht (by dsimp only [cond]; omega)

protected theorem _root_.Sylvanite.SuiteId.sharpRates (s : SuiteId) {r} (hr : r = (bif s.tagged then .tagged else .plain) ∨ r = (bif s.tagged then Cost.Rates.tagged else .plain).long)
    {Leak} (f : ℕ → Leak) :
    s.D.Sharp r s.rust.id (confOf s.gauss s.gaussBits) f ((s.D.spec.mapLeak f).play s.D.good Rom) s.plain := by
  obtain ⟨cx, e, -⟩ := WP.spec_imp_exists s.new
  have found : suites.suite s.rust.id = .ok (some s.rust) := by
    cases s
    · rw [show suites.P192T.id = 2#u8 by unfold suites.P192T; rfl]; unfold suites.suite; rfl
    · rw [show suites.V192.id = 3#u8 by unfold suites.V192; rfl]; unfold suites.suite; rfl
    · rw [show suites.V192T.id = 4#u8 by unfold suites.V192T; rfl]; unfold suites.suite; rfl
    · rw [show suites.B192.id = 5#u8 by unfold suites.B192; rfl]; unfold suites.suite; rfl
  have k := fun g r ρ p ok => sharp_of (T := s.setting) (setup := (s.setup ·)) (g := g) (r := r) (ρ := ρ) (c := s.e)
    (context_of found e) (s.chainParts e) p ok s.clientCores s.serverCores f
  have quick : ∀ col, Guess.Sharp s.rust.id col (bif s.tagged then Guess.quickT else Guess.quickU) := by
    cases s; exacts [Guess.sharp_P192T, Guess.sharp_V192, Guess.sharp_V192T, Guess.sharp_B192]
  rcases hr with rfl | rfl
  · exact k _ _ _ ⟨quick, fun hA hT => s.fast e ⟨rfl, rfl, rfl⟩ hA hT⟩
      (by cases s; exacts [ok_tagged, ok_plain, ok_tagged, ok_plain])
  have hC := s.codeOk e
  exact k _ longRates _ ⟨fun col => quick_long (quick col) (s.quickLong col), fun hA hT => fast_mono
      (machines_fast hC (s.linesLong e) (by cases s <;> constructor <;> decide +kernel) ⟨rfl, rfl, rfl⟩ hA hT)
      (fast_le (start_le (hC.conf 0 0)) (by cases s <;> decide +kernel))⟩
    (by cases s; exacts [ok_tagged_long, ok_plain_long, ok_tagged_long, ok_plain_long])

end Sylvanite.Impl.Chain.Fine
