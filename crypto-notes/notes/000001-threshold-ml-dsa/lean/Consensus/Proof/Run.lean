import Consensus.Statement.Game
/-! The three facts on a log from which safety follows with no probability. -/
namespace Consensus
open Common

variable (G : Setting) (log : Log)
/-- Each call passed its rule at its time. -/
def Sound : Prop := ∀ c r early, (c, r) :: early <:+ log → Allowed G early c
/-- Each signature that was shown and verifies under an honest key was asked of that key before, unless the key had
leaked. -/
def Clean : Prop := ∀ c r early, (c, r) :: early <:+ log → ∀ pk m sig, .shown pk m sig ∈ c.shows G →
  G.verify pk m sig → ∀ i, (keys log)[i]? = some pk → ¬ Did early (.corrupt i) →
    (∃ T j s g, m = message (S G) T j s ∧ Did early (.vote i T j s g)) ∨ Did early (.other i m)
/-- The inputs that honest parties hash. -/
def hashed : List (Bytes × Bytes) := log.flatMap (·.1.inputs)
/-- No two of them collide. -/
def Apart : Prop := ∀ x ∈ hashed log, ∀ y ∈ hashed log, G.hash x.1 x.2 = G.hash y.1 y.2 → x = y

/-- Safety of a run with no forgery and no collision. -/
def Core : Prop := ∀ (G : Setting) (log : Log), 2 ≤ G.length →
  Sound G log → Clean G log → Apart G log → ¬ Forked G log ∧ ¬ Framed log

end Consensus
