import Rime.Counted.Proof.Upper.LateRecover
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
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {δ : ℝ≥0∞} {c c' c'' c₁ c₂ c₃ c₄ : Code} {a a' b k m n n' n'' n₁ n₂ n₃ n₄ s : ℕ}
  {α β : Type} {J : Port (Keygen.Op x.T) Keygen.Op.Reply} [U : Under J θ φ] [L : Lends E x φ] {p : Description x.G} {i j : Party x.G}

def ending (f : Forgery x.G) (s : Keygen.Up x.T) : W x.T Dealt.Output := do
  let p ← OptionT.mk (pure s.params); let g ← text x.G.W.h 0 (check p f.recoveryData)
  discard (OptionT.mk (pure (← claim s f.recoveryData g))); pure (f.ctx, f.msg, f.first, f.second)
def lastP (x : Caps) : Price := Price.add { a := 6160000, β := 11, req := 1, op := 1 } (Price.times (1) checkPrice)
set_option maxHeartbeats 300000 in
theorem last_made (x : Caps) : Made 2950 fun c => Given x fun E φ θ δ J => ∀ j (f : Forgery x.G) (s : Keygen.Up x.T) F S,
    forgery φ f F → state θ φ j s S → _root_.Cost.Ex E δ J (pair F S) (ending f s).run (maybe (strings φ)) c ((lastP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U j f s F S hF hS => ?_, ?_⟩
  · obtain ⟨r, y₁, y₂, y₃, y₄⟩ := f
    obtain ⟨⟨rfl, h₀⟩, h₁⟩ := hF
    have := Has.mk hS
    have h : Has (sized φ.β) r (code r) := ⟨rfl, (le_pair h₁).1⟩
    have h' : Has (strings φ) (y₁, y₂, y₃, y₄) (code (y₁, y₂, y₃, y₄)) := ⟨⟨rfl, (le_pair h₀).2⟩, (le_pair h₁).2⟩
    change _root_.Cost.Ex E δ J (pair (pair (code r) (code (y₁, y₂, y₃, y₄))) S) _ _ _ _
    generalize code r = w, code (y₁, y₂, y₃, y₄) = w' at h h' ⊢
    change _root_.Cost.Ex _ _ _ _ (OptionT.run (OptionT.mk (pure s.params) >>= fun p => text x.G.W.h 0 (check p r) >>= fun g => claim s r g >>= fun o =>
      discard (OptionT.mk (pure o) : W x.T _) >>= fun _ => pure (y₁, y₂, y₃, y₄) : W x.T Dealt.Output)) _ _ _
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply bindI; intro p; apply checked (x := x) (i := x.G.W.h) (p := p.a) (r := r); intro t g; have := Fact.mk t
      apply bindI; intro o; apply bindI; intro _; exact endI
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [lastP, claimP, Price.add_at, Price.times_at, h, wd_eq, sizes,
        Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv, Nat.zero_mul, Nat.add_zero, Nat.zero_add, max_self] <;>
        exact paid₁ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
