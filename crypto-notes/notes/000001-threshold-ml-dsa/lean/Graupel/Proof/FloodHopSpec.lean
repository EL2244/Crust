import Graupel.Proof.FloodSpec
open Common.Hop
noncomputable section
namespace Graupel.Proof.Flood
open Classical Finset Function Common Real
open Common.Hop (val)
open scoped ENNReal

def _root_.Graupel.NoiseDraw.least : NoiseDraw → ℝ | NoiseDraw.wide => 7884 | NoiseDraw.narrow => 1314 | NoiseDraw.place => 4.25 | NoiseDraw.two => 2 | NoiseDraw.blind => 2 ^ 74
def samp : ℝ := 2 ^ (-92.4 : ℝ)
def _root_.Graupel.NoiseSampler.Samp (S : NoiseSampler) : Prop := ∀ d, d.least ≤ S.dev d ∧
  ∀ w, Div 16384 (S.distribution d w) (coined (S.coin d) fun e => gauss (S.dev d) (S.centre d w + S.off d e)) samp

def _root_.Graupel.SmudgeStep.dev : SmudgeStep → ℝ | SmudgeStep.nonce => 1314 | SmudgeStep.lock => 4.25 | SmudgeStep.reshare => 2 ^ 74 | _ => 2

def _root_.Graupel.SmudgeStep.sums (T : ℕ) (k : SmudgeStep) : ℝ := k.size T * ratio 16384 (join k.dev)
def _root_.Graupel.SmudgeStep.edges (T : ℕ) (k : SmudgeStep) : ℝ := k.size T * edge 16384 k.dev
def _root_.Graupel.SmudgeStep.folds (T : ℕ) (k : SmudgeStep) : ℝ := if k = .lock then k.size T * ratio 16384 fold else 0
def _root_.Graupel.SmudgeStep.samps (T : ℕ) (k : SmudgeStep) : ℝ := k.size T * (k.parties T * samp)
def row (H : ℕ) (f : SmudgeStep → ℝ) : ℝ := 2 ^ 60 * (f .nonce + f .value + f .lock + f .response) + H * f .reshare

variable {S : NoiseSampler} {Q σ : Type} {R : Q → Type}
def HopAt (cap : SmudgeStep → ℝ) (T H : ℕ) (L : ℝ) : Prop := ∀ (S : NoiseSampler) (N : ℕ) [NeZero N] (Q σ α : Type) (R : Q → Type)
  (g : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ SumRequest S) (SmudgeReply S R) α) (fin : α → σ × (SmudgeStep → ℕ) → ℝ≥0∞) (s : σ) (a : ℝ),
  S.Samp → 2 ^ 10 ≤ N → (∀ b t, fin b t ≤ 1) → 1 < a → a ≤ 4096 →
  Hop.val (smudgeBox cap T H g SumRequest.real) fin p (s, 0) ≤
    (.ofReal (exp L) * Hop.val (smudgeBox cap T H g (SumRequest.ideal N)) fin p (s, 0)) ^ (1 - 1 / a)
end Graupel.Proof.Flood
