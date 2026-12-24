import Rime.Counted.Proof.Protocol.Stub
import Rime.Counted.Proof.Upper.Bill
import Rime.Counted.Proof.Upper.LateBase
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 60000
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
  {J : Port (Keygen.Op x.T) Keygen.Op.Reply} [U : Under J θ φ] [L : Lends E x φ] {i j : Party x.G}

def instTag : Run x.G → ℕ | .one .. => 1 | .two .. => 2 | .three .. => 3 | .four .. => 4
def replyTag : Rime.Reply x.G → ℕ | .one _ => 1 | .two _ => 2 | .three .. => 3 | .four _ => 4
omit U L in
theorem ev_instTag {a : Run x.G} {t u : Val} : Ev E (pair t (pair (code a) u)) (instTag a) (sized 4) (.comp .fst (.comp .fst .snd)) 5 :=
  ⟨_, _, rfl, by cases a <;> exact ⟨rfl, by change Nat.size _ + 1 ≤ _; simp only; decide +kernel⟩, le_rfl⟩
omit U L in
theorem ev_replyTag {r : Rime.Reply x.G} {t u : Val} : Ev E (pair t (pair u (code r))) (replyTag r) (sized 4) (.comp .fst (.comp .snd .snd)) 5 :=
  ⟨_, _, rfl, by cases r <;> exact ⟨rfl, by change Nat.size _ + 1 ≤ _; simp only; decide +kernel⟩, le_rfl⟩
def spillP (x : Caps) : Price := { a := 127000 + 700 * hold x, op := 6 + hold x, μ := 5, call := 12 + hold x, bit := 124000 + 537 * hold x }
theorem spill_made (x : Caps) : Made 6510 fun c => Given x fun E φ θ δ J => ∀ (i : Party x.G) (m : ℕ) (a : Run x.G) (r : Rime.Reply x.G) I M,
    sized 4 i I → sized 301 m M → InstOk a → (code r).size ≤ φ.β →
    _root_.Cost.Ex E δ J (pair (pair I M) (pair (code a) (code r))) (Keygen.spill (T := x.T) i m a r).run (maybe message) c ((spillP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U i m a r I M hI hM ha hr => ?_, ?_⟩
  · have := Has.mk hI; have := Has.mk hM
    apply Ex.mono
    · exact exCase (r := maybe message) (P := instTag a = 3 ∧ replyTag r = 3) (by
        have := ev_instTag (E := E) (a := a) (t := pair I M) (u := code r); have := ev_replyTag (E := E) (r := r) (t := pair I M) (u := code a)
        exact inferInstance) (fun g => by
        obtain ⟨s₁, s₂, V₁, V₂, e₁, rho, sid, k, y, rfl⟩ : ∃ s₁ s₂ V₁ V₂ e₁ rho sid k y, a = .three s₁ s₂ V₁ V₂ e₁ rho sid k y := by
          cases a <;> first | exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | exact absurd g.1 (by simp [instTag])
        obtain ⟨e, f, rfl⟩ : ∃ e f, r = .three e f := by cases r <;> first | exact ⟨_, _, rfl⟩ | exact absurd g.2 (by simp [replyTag])
        have : (code f).size ≤ φ.β := (le_pair (x := code e) (le_pair (x := num 3) hr).2).2
        change _root_.Cost.Ex E δ J (pair _ (pair _ (pair (num 3) (pair (code e) (code f))))) _ _ _ _
        generalize hf : code f = w
        have : Has (sized φ.β) f w := ⟨hf ▸ ⟨rfl, this⟩⟩
        unfold Keygen.spill; dsimp only
        exact inferInstance) fun g => by
        have e : Keygen.spill (T := x.T) i m a r = text i m (a.spill i r) := by
          cases a <;> cases r <;> first | rfl | exact absurd ⟨rfl, rfl⟩ g
        rw [e]
        have : Has inst a (code a) := ⟨rfl, ha⟩
        have : Has (sized φ.β) r (code r) := ⟨rfl, hr⟩
        exact inferInstance
    · exact fun _ _ h => h
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [spillP, spillPrice, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
