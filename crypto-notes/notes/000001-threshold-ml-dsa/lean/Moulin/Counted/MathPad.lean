import Moulin.Counted.IntPad
import Moulin.Counted.MathBase
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 4000
namespace Cost
open Classical Shared.Games Shared.GamesMoulin Cost.Val Finset
open Cost.Data (code)
variable {E : Library} {v : Val} {c c' : Code} {m m' n : ℕ}

theorem enc_math (b : ℕ) [hb : Fact (b ≤ 23)] : Made (2 ^ 12) fun c => ∀ E (x : Vec 6 Fq) w,
    (vec 6) x w → Ev E w (enc' b x) (pad b) c (2 ^ 24) := by
  have le := hb.out; have fx : Fixed b := ⟨⟩
  apply Exists.intro
  refine ⟨fun E x w p => ?_, ?_⟩
  · have : Has _ x w := ⟨p⟩
    exact Ev.mono (r := table (sized _)) inferInstance (fun _ t i => ⟨(t i).1, (t i).1 ▸ Small.out _⟩) (by generalize b = k at le ⊢; revert k; decide +kernel)
  · exact Sized.out.trans (by generalize b = k at le ⊢; revert k; decide +kernel)
instance {b : ℕ} [hb : Fact (b ≤ 23)] {x : Vec 6 Fq} {r} [h : Ev E v x r c m] [s : Sub r (vec 6)] :
    Ev E v (enc' b x) (pad b) (.comp (Made.under' (@enc_math b)).code c) (m + (2 ^ 24) + 1) := h.useAs' s ((Made.under' (@enc_math b)).spec hb E x)
theorem loadMat_made   : Made (2 ^ 12) fun c => ∀ E (A : Mat) w,
    (fun A w => w = code A) A w → Ev E w (id A) (mat) c (2 ^ 24) :=
  ⟨_, fun E A w p => by
    have one (y : Fq) : sized (wd q) y (code y) := ⟨rfl, Small.out y⟩
    have hA : Ev E w A _ .id 1 := ⟨_, _, rfl, p ▸ listed_code (listed_code (listed_code one)) A, le_rfl⟩
    exact Ev.le (hA.load fun _ => Ev.load inferInstance fun _ => Ev.load inferInstance fun _ => inferInstance) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance (priority := 1200) evTables' {β : Type} {k N : ℕ} {f : Fin n → Fin k → β} {r} [hn : Up E v n N c' m']
    {s : Held (sized (wd N) : Rep (Fin n)) → Rep (Fin k → β)}
    [h : ∀ i : Held (sized (wd N) : Rep (Fin n)), Ev E (pair v i.w) (f i.a) (s i) c m] [e₀ : Const s (table r)] :
    Ev E v (fun i => asIs (f i)) (table (table r)) (upToBy c' (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst))))
      (N * (m + 2 * N.size + 11 + 2 * N.size + 17) + 1 + m' + 9) := evTable
end Cost
