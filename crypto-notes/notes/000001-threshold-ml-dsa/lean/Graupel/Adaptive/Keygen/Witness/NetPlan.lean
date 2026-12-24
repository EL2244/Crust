import Graupel.Adaptive.Keygen.Witness.NetSpec
import Graupel.Keygen.Whole.Witness.RelayRun
/-! # The parts of the path through all rounds on the lattice engine -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure)
open Graupel.Keygen.Whole (Held View Point Draw Public honest)
open Moulin.Engine (Crs Echo Coins)

/-- Fixed answers of all oracles and tosses. -/
abbrev Fixed (N : ℕ) := (z : Ask ⊕ Echo × Digest N) → Two Ask.Ans (fun _ => Coins (Base N)) z
/-- The answers that the code on views reads. -/
def Fixed.views {N : ℕ} (g : Fixed N) : (z : Oracle ⊕ Keygen.Whole.Stream) → Two Oracle.Ans Keygen.Whole.Stream.Ans z
  | .inl z => g (.inl (.inl (.inl z))) | .inr z => g (.inl (.inr z))
variable (T N : ℕ) (D : Tape) {E : Evaluator} (F : Primitives E)
/-- The forger with unbounded time, as moves of the game. -/
def breaking (pk : PK) (msg : Bytes) : Player T N D F (Forgery types) := (Graupel.Control.breaker F T N pk msg).via fun
  | .oracle x => move T N D F (.base (.move (.oracle (.inl x)))) | .step .. | .corrupt _ => pure none | .ideal _ x => x.elim
/-- After the pass, the last rounds and the forger win on each path, if the rows add up to those of a draw whose bits are 1 and
the tests on sizes pass. The log holds the falls of C and nothing else. -/
def Closes : Prop := ∀ T N D (E : Evaluator) (F : Primitives E) c n (s : Crs (Base N)) (g : Fixed N) (w : World N) (C : Finset Party)
  ω (f : Party → Draw) (x : Party → Party → Point) K (h y : Party → Held) (k : Config (scheme F T N)) (d : Keygen.Whole.Drawn) (P : Public) msg,
  2 ≤ T → T ≤ N → N ≤ 128 → #C < T → (∀ j ∈ C, j.val < N) → (∀ e, e ∈ k.log.events ↔ ∃ j ∈ C, e = .corrupt j) →
  k.log.events.length ≤ 128 → d ∈ Keygen.Whole.Drawn.law.support → d.made.bit = 1 → P.coin = d.coin →
  Keygen.Whole.Control.Sizes T N C d.made f P → Keygen.Whole.Relay.Gives g.views P → ∑ j ∈ honest N C, h j + ∑ j ∈ C, y j = d.whole →
  Sure g ((closing T N D F C y (fun i => ∑ j ∈ C with j.val < T, x j i) >>= fun v => breaking T N D F v.table.pk msg).serve
      (answer T N (fun _ => True) D F c n s) (w, ω, { Keygen.Run.start f x K with held := h, round := fun _ => 22 }, k, []))
    fun r => Sure g (later N ((host T N (fun _ => True) D F c).last r.1 r.2.2)) id
/-- The counts of the forger. -/
def Capped : Prop := ∀ T N D (E : Evaluator) (F : Primitives E) S ι msg, Counted T N D F (forging T N D F S ι msg) 10 (1281 + N)
end Graupel.Adaptive.Keygen.Net.Control
