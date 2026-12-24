import Moulin.Counted.IntSteer
import Moulin.Counted.MathPad
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace Cost
open Classical Shared.Games Shared.GamesMoulin Cost.Val Finset
open Cost.Data (code)
set_option maxRecDepth 4000
variable {E : Library} {v : Val} {c c' : Code} {m m' n : ℕ}

def rebuilt (A : Mat) (t1 : Vec 6 (Fin 1024)) (z : Vec 5 Fq) (h : Vec 6 Bool) (k : Fin 256 → ℤ) : Vec 6 (ZMod 16) :=
  fun i => useHint (h i) ((A.app z - scale k fun i => ((t1 i).val * 2 ^ 13 : Fq)) i)
theorem rebuilt_made   : Made (2 ^ 13) fun c => ∀ E (A : Mat) (t1 : Vec 6 (Fin 1024)) (z : Vec 5 Fq) (b : Vec 6 Bool) (k : Fin 256 → ℤ) w,
    (both mat (both t1vec (both (vec 5) (both (table (sized 2)) ball')))) (A, t1, z, b, k) w → Ev E w (rebuilt A t1 z b k) (w1vec) c (2 ^ 34) :=
  ⟨_, fun E A t1 z b k w h => Ev.le (Ev.once (x := (A, t1, z, b, k)) (f := fun y => rebuilt y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) (ev_id h)
    fun _ => by unfold rebuilt; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance   {A : Mat} {t1 : Vec 6 (Fin 1024)} {z : Vec 5 Fq} {b : Vec 6 Bool} {k : Fin 256 → ℤ} {r} [h : Ev E v (A, t1, z, b, k) r c m] [s : Sub r (both mat (both t1vec (both (vec 5) (both (table (sized 2)) ball'))))] :
    Ev E v (rebuilt A t1 z b k) (w1vec) (.comp (rebuilt_made).code c) (m + (2 ^ 34) + 1) := h.useAs' s ((rebuilt_made).spec E A t1 z b k)
theorem short_made   : Made (2 ^ 10) fun c => ∀ E (z : Vec 5 Fq) w,
    (vec 5) z w → Ev E w (Common.size (centred z) < 524288 - 196) (sized 2) c (2 ^ 20) :=
  ⟨_, fun E z w h => Ev.le (Ev.once (x := z) (f := fun y => Common.size (centred y) < 524288 - 196) (r' := sized 2) (ev_id h)
    fun _ => inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance   {z : Vec 5 Fq} {r} [h : Ev E v z r c m] [s : Sub r (vec 5)] :
    Ev E v (Common.size (centred z) < 524288 - 196) (sized 2) (.comp (short_made).code c) (m + (2 ^ 20) + 1) := h.useAs' s ((short_made).spec E z)
end Cost
