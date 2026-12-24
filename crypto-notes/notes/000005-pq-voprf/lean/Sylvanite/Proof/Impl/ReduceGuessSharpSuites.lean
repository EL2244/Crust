import Sylvanite.Proof.Impl.ReduceGuessSharp
import Sylvanite.Proof.Leak.Bounds.P192T.GuessSharp
import Sylvanite.Proof.Leak.Bounds.V192.GuessSharp
import Sylvanite.Proof.Leak.Bounds.V192T.GuessSharp
import Sylvanite.Proof.Leak.Bounds.B192.GuessSharp
import Sylvanite.Spec.ParSteps
/-! `Sharp` for the suites. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
namespace Sylvanite.Impl.Guess
open Leak Leak.Bound

open Bounds.P192T in
theorem sharp_P192T (col) : Sharp suites.P192T.id col quickT := by
  rw [show suites.P192T.id = 2#u8 by unfold suites.P192T; rfl]
  refine sharp_of (s := num(stepsQuickT)) (e := 270) (b := num(bytesQuick + bytesTags)) (e' := 69) (s' := num(stepsQuickLongT)) (b' := num(bytesQuick + bytesTags + 67 * 65534))
    (fun O ⟨c, t, n, ks, ls⟩ msg k w h1 h2 f => ?_)
    (fun O ⟨c, t, n, ks, ls⟩ msg l w f => @quick_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals f.1 f.2)
    (fun O ⟨c, t, n, ks, ls⟩ msg p x w f e =>
      (@quick_reply Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2 _ e).1.2)
    (fun O ⟨c, t, n, ks, ls⟩ msg w f => @B.mono Wt.steps _ _ _ _ _ _
      (@quick_corrupt Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2) (by rintro ⟨p, _⟩ h x ⟨⟩; exact h.2))
    (by decide)
  interval_cases k
  exacts [@quick7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick11 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick12 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick13 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick14 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick15 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2]

open Bounds.V192 in
theorem sharp_V192 (col) : Sharp suites.V192.id col quickU := by
  rw [show suites.V192.id = 3#u8 by unfold suites.V192; rfl]
  refine sharp_of (s := num(stepsQuick)) (e := 205) (b := num(bytesQuick)) (e' := 4) (s' := num(stepsQuickLong)) (b' := num(bytesQuick + 2 * 65534))
    (fun O ⟨c, t, n, ks, ls⟩ msg k w h1 h2 f => ?_)
    (fun O ⟨c, t, n, ks, ls⟩ msg l w f => @quick_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals f.1 f.2)
    (fun O ⟨c, t, n, ks, ls⟩ msg p x w f e =>
      (@quick_reply Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2 _ e).1.2)
    (fun O ⟨c, t, n, ks, ls⟩ msg w f => @B.mono Wt.steps _ _ _ _ _ _
      (@quick_corrupt Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2) (by rintro ⟨p, _⟩ h x ⟨⟩; exact h.2))
    (by decide)
  interval_cases k
  exacts [@quick7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick11 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick12 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick13 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick14 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick15 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2]

open Bounds.V192T in
theorem sharp_V192T (col) : Sharp suites.V192T.id col quickT := by
  rw [show suites.V192T.id = 4#u8 by unfold suites.V192T; rfl]
  refine sharp_of (s := num(stepsQuickT)) (e := 270) (b := num(bytesQuick + bytesTags)) (e' := 69) (s' := num(stepsQuickLongT)) (b' := num(bytesQuick + bytesTags + 67 * 65534))
    (fun O ⟨c, t, n, ks, ls⟩ msg k w h1 h2 f => ?_)
    (fun O ⟨c, t, n, ks, ls⟩ msg l w f => @quick_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals f.1 f.2)
    (fun O ⟨c, t, n, ks, ls⟩ msg p x w f e =>
      (@quick_reply Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2 _ e).1.2)
    (fun O ⟨c, t, n, ks, ls⟩ msg w f => @B.mono Wt.steps _ _ _ _ _ _
      (@quick_corrupt Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2) (by rintro ⟨p, _⟩ h x ⟨⟩; exact h.2))
    (by decide)
  interval_cases k
  exacts [@quick7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick11 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick12 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick13 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick14 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick15 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2]

open Bounds.B192 in
theorem sharp_B192 (col) : Sharp suites.B192.id col quickU := by
  rw [show suites.B192.id = 5#u8 by unfold suites.B192; rfl]
  refine sharp_of (s := num(stepsQuick)) (e := 205) (b := num(bytesQuick)) (e' := 4) (s' := num(stepsQuickLong)) (b' := num(bytesQuick + 2 * 65534))
    (fun O ⟨c, t, n, ks, ls⟩ msg k w h1 h2 f => ?_)
    (fun O ⟨c, t, n, ks, ls⟩ msg l w f => @quick_long Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg l w.vals f.1 f.2)
    (fun O ⟨c, t, n, ks, ls⟩ msg p x w f e =>
      (@quick_reply Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2 _ e).1.2)
    (fun O ⟨c, t, n, ks, ls⟩ msg w f => @B.mono Wt.steps _ _ _ _ _ _
      (@quick_corrupt Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2) (by rintro ⟨p, _⟩ h x ⟨⟩; exact h.2))
    (by decide)
  interval_cases k
  exacts [@quick7 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick8 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick9 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick10 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick11 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick12 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick13 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick14 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick15 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2,
      @quick16 Wt.steps (Hasher.oracle O) _ (HB.oracle O) col c t n ks ls msg w.vals f.1 f.2]

end Sylvanite.Impl.Guess
