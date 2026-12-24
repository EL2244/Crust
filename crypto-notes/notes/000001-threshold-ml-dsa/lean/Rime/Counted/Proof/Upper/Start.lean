import Rime.Counted.Proof.Protocol.Opt
import Rime.Counted.Proof.Upper.Bill
import Rime.Counted.Proof.Upper.Call
import Rime.Counted.Proof.Upper.Rep
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Upper
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Protocol
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {δ : ℝ≥0∞} {v : Val} {c c' c'' c₁ c₂ c₃ c₄ : Code} {a a' b k m n n' n'' n₁ n₂ n₃ n₄ s : ℕ}
  {α β : Type} {J : Port (Keygen.Op x.T) Keygen.Op.Reply} [U : Under J θ φ] [L : Lends E x φ] {p : Description x.G} {i j : Party x.G}

omit U L in
theorem bindThen {Q : Type} {R : Q → Type} {J : Port Q R} {y : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} {r r'} (h : _root_.Cost.Ex E δ J v y.run (maybe r) c n)
    (h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a).run (maybe r') c' n') : _root_.Cost.Ex E δ J v (y >>= f).run (maybe r') (orFail c c') (n + n' + 11) :=
  Ex.optBind (f := fun _ => maybe r')
def knowing (P : Prop) (r : _root_.Cost.Rep α) : _root_.Cost.Rep α := fun a w => r a w ∧ P
def restP (x : Caps) : Price := { a := 1250 + 1230 * hold x, call := hold x, op := hold x, bit := 537 * hold x }
theorem rest_made (x : Caps) : Made 2840 fun c => Given x fun E φ θ δ J => ∀ (i j : Party x.G) (m : ℕ) t u w [Has (sized 4) i t] [Has (sized 4) j u]
    [Has (sized 301) m w], _root_.Cost.Ex E δ J (pair t (pair u w)) (restOf (T := x.T) x.U i m j).run (maybe (many (sized 258) (hold x))) c ((restP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U i j m t u w _ _ _ => ?_, ?_⟩
  · unfold restOf
    refine Ex.mono inferInstance (fun _ _ h => ?_) ?_
    · exact h
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [restP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
omit U L in
theorem three {γ ι Q : Type} {R : Q → Type} {J : Port Q R} {y : α} {z : β} {t : γ} {r r' r'' q} {T : _root_.Cost.Rep ι} (h : Ev E v y r c n) (h' : Ev E v z r' c' n')
    (h'' : Ev E v t r'' c'' n'') (g : ∀ u w o [Has r y u] [Has r' z w] [Has r'' t o], _root_.Cost.Ex E δ J (pair u (pair w o)) q T c₁ n₁) :
    _root_.Cost.Ex E δ J v q T (.comp c₁ (.pair c (.pair c' c''))) (n + (n' + n'' + 1) + 1 + n₁ + 1) :=
  Ex.from (h.two (h'.two h'')) fun _ ⟨u, _, e, a, w, o, e', b, d⟩ => e ▸ e' ▸ @g u w o ⟨a⟩ ⟨b⟩ ⟨d⟩
omit U L in
theorem party4 [L : Lends E x φ] (h : Ev E v i (sized a) c n) : Ev E v i (sized 4) c n := h.as fun _ g => ⟨g.1, g.1 ▸ Snug.out (E := E) i⟩
omit U L in
theorem cnt' (h : Ev E v m (sized a) c n) [u : Le a 301] : Ev E v m (sized 301) c n := h.as fun _ => sized_le u.out
instance exRest [h : Ev E v i (sized a) c n] [h' : Ev E v j (sized a') c' n'] [h'' : Ev E v m (sized b) c'' n''] [Le b 301] :
    _root_.Cost.Ex E δ J v (restOf (T := x.T) x.U i m j).run (maybe (many (sized 258) (hold x))) (.comp (rest_made x).code (.pair c (.pair c' c'')))
                  (n + (n' + n'' + 1) + 1 + ((restP x).at φ) + 1) := three (party4 h) (party4 h') (cnt' h'') fun u w o => (rest_made x).spec E φ θ δ J i j m u w o

def startP (x : Caps) : Price := { a := 22300 + 5170 * hold x, β := 1, call := 7 + 4 * hold x, long := 1, bit := 9680 + 2150 * hold x, op := 6 + 4 * hold x }
theorem start_made (x : Caps) : Made 12400 fun c => Given x fun E φ θ δ J => ∀ (p : Description x.G) (i : Party x.G) (m : ℕ) (mine : Bool) t u w o
    [Has (named θ φ) p t] [Has (sized 4) i u] [Has (sized 301) m w] [Has (sized 2) mine o],
    _root_.Cost.Ex E δ J (pair (pair t u) (pair w o)) (Keygen.start (T := x.T) x.U p i m mine).run (maybe one) c ((startP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U p i m mine t u w o _ _ _ _ => ?_, ?_⟩
  · unfold Keygen.start
    refine Ex.mono inferInstance (fun _ _ h => ?_) ?_
    · exact h
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [startP, restP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
