import Rime.Counted.Proof.Protocol.Start
import Rime.Counted.Proof.Upper.Tool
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

def viewOne (p : Description x.G) (i : Party x.G) (mine : FirstEntry) (e : Party x.G → FirstEntry) : Y x.T Dig := do
  let pid ← H (.description p)
  test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
  all (parties x.G) fun j => all ((above j).filter (sent j · = [])) fun k => do test ((e j).deal j k = some (← H (.dealDigest pid j k [])))
  view pid 1 fun j => .one (e j)
omit U L in
theorem ones {e : Party x.G → FirstEntry} {o : Val} (h : Has (sized b) e o) (g : ∀ j, OneOk (e j)) : Has (listed one) e o :=
  ⟨h.out.1 ▸ Protocol.listed_code fun j => ⟨rfl, g j⟩⟩
def viewOneP (x : Caps) : Price := { a := 101000, β := 2, call := 27, long := 1, bit := 28100 }
theorem viewOne_made (x : Caps) : Made 3010 fun c => Given x fun E φ θ δ _ => ∀ (p : Description x.G) i mine e t u w o
    [Has (named θ φ) p t] [Has (sized 4) i u] [Has one mine w], sized φ.β e o → _root_.Cost.Ex E δ (textPort θ φ) (pair (pair t u) (pair w o))
      (viewOne p i mine e).run (maybe (knowing (∀ j, OneOk (e j)) (sized 514))) c ((viewOneP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U p i mine e t u w o _ _ _ g₀ => ?_, ?_⟩
  · unfold viewOne
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      have he := Has.mk g₀
      apply bindI; intro pid; apply testI; intro g
      have ok : ∀ j, OneOk (e j) := fun j => (g.2 j).trans_le (above_le L.row j)
      have := ones he ok; clear he
      apply bindI; intro _; exact Ex.mono inferInstance (maybe_mono fun _ _ h => ⟨h, ok⟩) le_rfl
    rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [viewOneP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance exViewOne {mine e} [h : Ev E v p (named θ φ) c n] [h' : Ev E v i (sized a) c' n'] [h₁ : Ev E v mine one c₁ n₁] [h₂ : Ev E v e (sized φ.β) c₂ n₂] :
    _root_.Cost.Ex E δ (textPort θ φ) v (viewOne p i mine e).run (maybe (knowing (∀ j, OneOk (e j)) (sized 514)))
                  (.comp (viewOne_made x).code (.pair (.pair c c') (.pair c₁ c₂))) (n + n' + 1 + (n₁ + n₂ + 1) + 1 + ((viewOneP x).at φ) + 1) :=
  Ex.from ((h.two (party4 h')).two (h₁.two h₂)) fun _ ⟨_, _, e₀, ⟨t, u, e₁, g₁, g₂⟩, w, o, e₂, g₃, g₄⟩ => e₀ ▸ e₁ ▸ e₂ ▸
    have := Has.mk g₁; have := Has.mk g₂; have := Has.mk g₃
    (viewOne_made x).spec E φ θ δ J p i mine e t u w o g₄
instance exFound {s : Keygen.Up x.T} {V e} [h : Ev E v i (sized a) c n] [h' : Ev E v m (sized 301) c' n'] [h'' : Ev E v s (state θ φ k) c'' n'']
    [h₁ : Ev E v V (sized 514) c₁ n₁] [h₂ : Ev E v e (listed one) c₂ n₂] :
    _root_.Cost.Ex E δ J v (found i m s V e).run (maybe (both (sized 258) (maybe runAt))) (.comp (found_made x).code (.pair (.pair c (.pair c' c'')) (.pair c₁ c₂)))
                  (n + (n' + n'' + 1) + 1 + (n₁ + n₂ + 1) + 1 + (foundP x).at φ + 1) :=
  Ex.from (((party4 h).two (h'.two h'')).two (h₁.two h₂)) fun _ ⟨_, _, e₀, ⟨t, _, e₁, g₁, u, w, e₂, g₂, g₃⟩, o, y, e₃, g₄, g₅⟩ => e₀ ▸ e₁ ▸ e₂ ▸ e₃ ▸
    have := Has.mk g₁; have := Has.mk g₂; have := Has.mk g₃; have := Has.mk g₄; have := Has.mk g₅
    (found_made x).spec E φ θ δ J k i m s V e t u w o y
instance (priority := 1100) setTwo {R : Keygen.Run x.G} {f} [h : Ev E v R runAt c n] [h' : Ev E v f (table (maybe (sized (max 12805 12805)))) c' n'] :
    Ev E v ({ R with two := f } : Keygen.Run x.G) runAt (.comp (.pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst))
      (.pair .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))) (.pair c c')) (n + n' + 1 + 19 + 1) :=
  (h.two h').comp (m' := 19) fun _ ⟨_, _, e, g, g'⟩ => by subst e; exact ⟨_, 19, rfl, ⟨g.1, g.2.1, g', g.2.2.2⟩, le_rfl⟩
def stepOne (p : Description x.G) (i : Party x.G) (m : ℕ) (s : Keygen.Up x.T) (ours : Option (Keygen.Run x.G)) (mine : FirstEntry) (e : Party x.G → FirstEntry) :
    W x.T (Message x.G × Option (Run x.G) × Option (Keygen.Run x.G)) := do
  Keygen.keep (∀ R ∈ ours, R.e₁ = e); let y ← replyOne p i m s mine e
  pure (.two (y.1, y.2.1), some (.two 0 0 y.2.2.1 e (y.1, y.2.1)), y.2.2.2)
omit U L in
theorem stepOne_eq (s : Keygen.Up x.T) (ours mine e) : stepOne p i m s ours mine e = Keygen.keep (∀ R ∈ ours, R.e₁ = e) >>= fun _ =>
    text i m (viewOne p i mine e) >>= fun V => (OptionT.mk (call (Op.ek m V)) : W x.T (B 1568)) >>= fun ek =>
    (if s.mine = some m then found i m s V e else (·, s.run) <$> text i m (H (.dealDraw 0 .coin))) >>= fun y =>
    (pure ⟨ek, y.1⟩ : W x.T (SecondEntry x.G)) >>= fun z =>
    (text i m do identitySign 0 "round" (← H (.round V 2 (number i) (← H (.entry (.two z))))) (← H (.draw 0 V .sig)) :
      W x.T (Shake.Mark Bytes)) >>= fun sig =>
    pure (.two (z, sig), some (.two 0 0 V e (z, sig)), y.2.map fun R => if R.ms i = m then { R with two := Function.update R.two i (some z) } else R) := by
  unfold stepOne replyOne viewOne
  simp only [LawfulMonad.bind_assoc, pure_bind]
  split_ifs <;> simp only [LawfulMonad.bind_assoc, pure_bind]
def oneP (x : Caps) : Price := { a := 362000, β := 3, call := 36, long := 1, bit := 46000, op := 10 }
theorem one_made (x : Caps) : Made 15500 fun c => Given x fun E φ θ δ J => ∀ j (p : Description x.G) i m s ours mine e t u w o y q z
    [Has (named θ φ) p t] [Has (sized 4) i u] [Has (sized 301) m w] [Has (state θ φ j) s o] [Has (maybe runAt) ours y] [Has one mine q],
    sized φ.β e z → _root_.Cost.Ex E δ J (pair (pair (pair t (pair u w)) (pair o y)) (pair q z)) (stepOne p i m s ours mine e).run
      (maybe (both message (both (maybe inst) (maybe runAt)))) c ((oneP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U j p i m s ours mine e t u w o y q z _ _ _ _ _ _ g₀ => ?_, ?_⟩
  · rw [stepOne_eq]
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      have he := Has.mk g₀
      apply keepI; intro _; apply bindI; intro V
      have := ones he V.ok.2; clear he
      have : Has (sized 514) V.a V.w := ⟨V.ok.1⟩
      apply bindI; intro ek; apply bindThen (r := both (sized 258) (maybe runAt))
      · apply iteI <;> exact fun _ => inferInstance
      intro y; apply holdI (sized 12805); intro z; apply bindI; intro sig; exact endI
    rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [oneP, viewOneP, foundP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
