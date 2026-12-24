import Rime.Counted.Proof.Upper.LateRecover
import Rime.Counted.Proof.Upper.ServeBase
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

def restore (i : Party x.G) (y : RecoveryData x.G) (s : Keygen.Up x.T) (p : Description x.G) : Mid x.T ((Bool × Bytes) × Keygen.Up x.T) :=
  if Honest i then (Keygen.recover p i s y).run >>= fun o =>
    o.elim ((fun b => ((false, b.getD []), s)) <$> (text i 0 (unboxed p 0 i y)).run) fun s' => pure ((true, []), s')
  else pure ((false, []), s)
omit U L in
theorem restore_eq (r : ℕ) (y) (s : Keygen.Up x.T) : serve (G := x.G) (T := x.T) x.U x.dl r (.recover i y) s = s.params.elim (pure ((false, []), s)) (restore i y s) := by
  unfold serve restore; dsimp only
  rcases s.params with _ | p
  · rfl
  · exact ite_congr rfl (fun _ => congrArg _ (funext fun o => by cases o <;> rfl)) fun _ => rfl
omit U L in
theorem shown [_root_.Cost.Data α] {y : α} [h : WantCode E v y a c n] (u : a ≤ 8192 := by decide) : Ev E v y (sized (2 ^ 13)) c n := h.out.as fun _ => sized_le u
def restoreP (x : Caps) : Price := Price.add (Price.add { a := 467, β := 11 } (Price.times (1) (recoverP x))) (Price.times (1) unboxedPrice)
theorem serveRecover_made (x : Caps) : Made 160000 fun c => Given x fun E φ θ δ J => ∀ r j (i : Party x.G) y v (s : Keygen.Up x.T) t,
    (callPort θ φ).call (.recover i y) (.inl v) → state θ φ j s t → j < 2 ^ 290 →
    _root_.Cost.Ex E δ J (pair v t) (serve (G := x.G) (T := x.T) x.U x.dl r (.recover i y) s) (both ((callPort θ φ).reply (.recover i y)) (state θ φ (j + 1))) c ((restoreP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U r j i y v s t hv hs hj => ?_, ?_⟩
  · obtain ⟨rfl, hb⟩ := held_call hv
    have hy : (code y).size ≤ φ.β + 1 := (le_pair (le_pair hb).2).2
    have : Has (state θ φ j) s t := ⟨hs⟩
    have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    have : Has (sized (φ.β + 1)) y (code y) := ⟨rfl, hy⟩
    change _root_.Cost.Ex E δ J (pair (pair (num 4) (pair (code i) (code y))) t) _ _ _ _
    rw [restore_eq]
    apply Ex.mono (r := both (sized (2 ^ 13)) (state θ φ (j + 1)))
    · apply Ex.caseOption (fun o => o.elim (pure ((false, []), s)) (restore i y s))
      · exact inferInstance
      · exact Ex.pure (h := evBoth shown (Ev.as inferInstance fun _ => state.next))
      intro p; change _root_.Cost.Ex _ _ _ _ (restore i y s p.a) _ _ _; unfold restore
      apply exCase (P := Honest i)
      · exact inferInstance
      · intro g; rw [if_pos g]
        apply thenP (r := maybe (state θ φ (j + 1)))
        · exact Ex.from ((Ev.two (x := p.a) inferInstance (Ev.two (x := i) (y := s) inferInstance inferInstance)).two (y := y) inferInstance)
            fun _ ⟨_, _, e, ⟨P, _, e₁, g₁, I, S, e₂, g₂, g₃⟩, g₄⟩ => by
              rw [e, e₁, e₂, g₄.1]; exact (recover_made x).spec E φ θ δ J j p.a i s y P I S g₁ g₂ g₃ hj hy
        · intro o
          apply Ex.caseOption (fun o => o.elim ((fun b => ((false, b.getD []), s)) <$> (text i 0 (unboxed p.a 0 i y)).run) fun s' => pure ((true, []), s'))
          · exact ev_snd o.ok
          · exact mapP inferInstance fun z => evBoth shown (Ev.as inferInstance fun _ => state.next)
          · exact fun z => Ex.pure (h := evBoth shown (ev_snd z.ok))
      · intro g; rw [if_neg g]
        exact Ex.pure (h := evBoth shown (Ev.as inferInstance fun _ => state.next))
    · exact fun _ _ h => h
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [restoreP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₂ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
