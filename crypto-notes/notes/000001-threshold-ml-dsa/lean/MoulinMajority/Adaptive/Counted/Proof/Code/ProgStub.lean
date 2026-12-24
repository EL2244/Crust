-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ProgStub`.
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgMaking
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)

theorem batching_made : Made (2 ^ 20) fun c => ∀ (E : Library) (r : Row) (kept e : ℕ → Fp) (K : ℕ) (live : ℕ → ℕ) R (n : ℕ) w,
    _root_.Cost.both (_root_.Cost.both row (_root_.Cost.both (table fp) (_root_.Cost.both (table fp) (_root_.Cost.both (upto 32) (table (sized 8)))))) (_root_.Cost.both replies (upto 64))
      ((r, kept, e, K, live), R, n) w →
    Ev E w (reach R n 0 (batchProgram r kept e K live)) (ahead outs) c (11 * 2 ^ 35) :=
  ⟨_, fun E r kept e K live R n w h => Ev.le (Replay.Ev.shift (c := .pair .fst .snd) (m := 3) rfl
    ((Replay.batching_fl.spec E ⟨(r, kept, e, K, live), w.fst, h.1⟩).reach le_rfl ⟨(R, n), w.snd, h.2⟩)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem making_made : Made (2 ^ 20) fun c => ∀ (E : Library) (r : Row) (kept e : ℕ → Fp) R (n : ℕ) w,
    _root_.Cost.both (_root_.Cost.both row (_root_.Cost.both (table fp) (table fp))) (_root_.Cost.both replies (upto 64)) ((r, kept, e), R, n) w →
    Ev E w (reach R n 0 (keygenProgram r kept e)) (ahead outs) c (14 * 2 ^ 31) :=
  ⟨_, fun E r kept e R n w h => Ev.le (Replay.Ev.shift (c := .pair .fst .snd) (m := 3) rfl
    ((Replay.making_fl.spec E ⟨(r, kept, e), w.fst, h.1⟩).reach (by decide) ⟨(R, n), w.snd, h.2⟩)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem coinsAt_made : Made (2 ^ 18 + 200) fun c => ∀ (E : Library) (M : ℕ) (x : Replay.Signs) R (n : ℕ) w, M ≤ 32 →
    _root_.Cost.both (Replay.signs M) (_root_.Cost.both replies (upto 64)) (x, R, n) w →
    Ev E w (reach R n 0 (noiseAndMasks x.1 (Replay.tryBits x))) (ahead Replay.tossed) c (M * 2 ^ 30 + 2 ^ 25 + 2 ^ 21) :=
  ⟨_, fun E M x R n w e h => Ev.le (Replay.Ev.shift (c := .pair .fst .snd) (m := 3) rfl
    ((Replay.coins_made.spec E M ⟨x, w.fst, h.1⟩ e).reach (by decide) ⟨(R, n), w.snd, h.2⟩)) (by omega),
    Sized.out.trans (by decide +kernel)⟩

end MoulinMajority.Adaptive.Code
