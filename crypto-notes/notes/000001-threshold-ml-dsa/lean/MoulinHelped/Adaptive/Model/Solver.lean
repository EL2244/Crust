import MoulinHelped.Adaptive.Model.Course
/-! # The move of the dealt values at a fall

Each output of a key generation or batch has a kept value of its own, so the move of that value is the move of the output. This holds for
the MAC keys and masks and for the values of the tag test too. The autocorrelation is the inverse transform of 128 kept values, so these move
by the transform of its move. Three random values of the check then undo what the move does to the last product, and the blinds undo what it
does to the degree tests. All else stays. The move reads the transcript and the move of the outputs alone. It is given by formulas, here and
in `Model/Course`. -/
open Moulin MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof

namespace Patch
/-- The polynomial with the first 128 coefficients g that equals its conjugate. -/
def mirror (g : ℕ → Fp) (i : Fin 256) : Fp := if i.val < 128 then g i else if i.val = 128 then 0 else -g (256 - i)
/-- The move of the kept values of a key generation. -/
def keptMake (total : OutputShares) : Vals := fun n =>
  (if n < 21 then (total .tieMask n).1 else if n < 33 then (total .seedCoin (n - 21)).1 else if n < 5665 then 0
    else if n < 8481 then (total .key (n - 5665)).1 else if n < 10017 then (total .quotient (n - 8481)).1
    else if n < 10145 then ntt (mirror fun i => (total .key (2816 + i)).1) (.ofNat 256 (n - 10017))
    else if n < 10147 then (total .testBits (n - 10145)).1 else if n < 13115 then (total .macKeys (n - 10147)).1 else (total .tagTest (n - 13115)).1,
  if n < 1301 then (total .tieMask n).2 else if n < 2629 then (total .macKeys (n - 1301)).2 else (total .tagTest (n - 2629)).2)
/-- The move of the kept values of a plain batch of K attempts, which use the rounding candidates live in order. Both candidates for the
mask of an attempt's test move. -/
def keptBatch (K : ℕ) (live : List ℕ) (total : OutputShares) : Vals := fun n =>
  if n < 5632 * K then (if n / 2816 ∈ live then total (.nonce (live.idxOf (n / 2816))) (n % 2816) else 0)
  else (if n < 5632 * K + 2816 then (total .keyMask (n - 5632 * K)).1
    else if n < 5888 * K + 2816 then (total (.cross ((n - (5632 * K + 2816)) / 256)) ((n - (5632 * K + 2816)) % 256)).1
    else (total (.noise ((n - (5888 * K + 2816)) / 242)) ((n - (5888 * K + 2816)) % 121)).1, 0)
variable (P : Plan) (y : Course)
/-- A point of the last fold whose mask has a nonzero weight at the last challenge. -/
def spot : ℕ := ((List.range' (P.k2 + 1) P.k2).find? fun p : ℕ => y.r₂ = (p : Kp)).getD 0
/-- The two factors and the product that open at the end of the check. -/
def lastThree (v : Dealt) : Fin 3 → Kp := P.ends v y.seen y.r₀.1 y.τ₂ y.r₁ y.τ₄ y.r₂
/-- The move of the random values of the check, for the move u of the kept values. -/
def checkMove (u : ℕ → Fp) (i : ℕ) : Kp := let rise := lastThree P y (fun b => if b then u else 0) - lastThree P y 0
  let w (n a : ℕ) : Kp := weightAt (range n) (Nat.cast : ℕ → Fp) a y.r₂
  if i = 2 * P.k1 + 1 then -rise 0 / w (P.k2 + 1) 0 else if i = 2 * P.k1 + 2 then -rise 1 / w (P.k2 + 1) 0
  else if i = 2 * P.k1 + 3 + (spot P y - 1) then -rise 2 / w (2 * P.k2 + 1) (spot P y) else 0
/-- The move of the plain values. -/
def plainMove (u : ℕ → Fp) (n : ℕ) : Fp := if n < P.signs + P.masks then 0 else flatten (checkMove P y u) (n - (P.signs + P.masks))
/-- The move of both deals, with the blinds, for the move u of the kept values. -/
def around (u : Vals) (b : Bool) : Vals := if b then blinded (P.kept, P.keptModQ) y.r₀ u
  else blinded (P.signs + P.masks + 8 * P.quads, 0) y.r₀ (ofP (plainMove P y fun n => (u n).1))
/-- The solution for a key generation or plain batch with the transcript d, whose opened relations and challenges are y. In a batch the
MAC keys and masks come last. -/
def solution {G : Setup} (d : Transcript G) (y : Course) (total : OutputShares) : Bool → Vals := around d.task.plan y
  (if d.task.attempts = 0 then keptMake total else cat (6130 * d.task.attempts + 2816, 5632 * d.task.attempts)
    (keptBatch d.task.attempts (lives d.task (d.reply 3)) total) (total .macKeys))
end Patch

/-- The outputs, the opened relations and the challenges and sums of the check, as the transcript d gives them. -/
def Plan.course {G : Setup} (P : Plan) (d : Transcript G) : Course := let r := d.reply 3
  match reach (P.program (signsOf r.sum) (candidateOf d.task r)) P.start (squares P r) (d.gots.drop 3) with
  | some (.inl (out, seen, γ)) => let coin (n : ℕ) := (γ[n]?.bind d.task.coinOf).getD 0
    ⟨out, seen, [], coin 0, γ[1]?.elim 0 sumsOf, (coin 2).1, γ[3]?.elim 0 sumsOf, (coin 4).1⟩
  | _ => ⟨⟨fun _ => none, 0⟩, [], [], 0, 0, 0, 0, 0⟩

namespace Packed.Solve
variable {G : Setup} (t : Task G) (γ : ℕ → Broadcast G) (total : OutputShares)

/-- The cover and the slot to which kept place n is tied. -/
def tieOf (n : ℕ) : ℕ × ℕ := (width t * (n / width t / t.slots) + n % width t, n / width t % t.slots)
/-- The move of the rounding masks, with 2,816 places for each candidate. -/
def nonceMove (n : ℕ) : Twin := let live := lives t (γ 3)
  if n / 2816 ∈ live then total (.nonce (live.idxOf (n / 2816))) (n % 2816) else 0
/-- The move of the kept values that are outputs. Both candidates for the mask of an attempt's test move. The MAC keys and masks come
after the check's own values. -/
def outMove : Vals := fun n => let x := (tieOf t n).1; let s := (tieOf t n).2; let c := polysPerUnit t; let e := 11 * c * t.candidates
  (if n < rest t true then
      (if x < e then (if c * s + x % c < 256 then (nonceMove t γ total (256 * (x / c) + (c * s + x % c))).1 else 0)
        else (total (.noise (t.slots * ((x - e) / 242) + s)) ((x - e) % 121)).1)
    else if n < rest t true + 2816 then (total .keyMask (n - rest t true)).1
    else if n < top t true then (total (.cross ((n - (rest t true + 2816)) / 256)) ((n - (rest t true + 2816)) % 256)).1
    else (total .macKeys (n - mid t)).1,
  if n < 2816 * t.candidates then (nonceMove t γ total n).2 else (total .macKeys (n - 2816 * t.candidates)).2)
variable (y : Course)
/-- A point of the last fold whose mask has a nonzero weight at the last challenge. -/
def spot : ℕ := ((List.range' ((plan t).k2 + 1) (plan t).k2).find? fun p : ℕ => y.r₂ = (p : Kp)).getD 0
/-- The two factors of the unpacked part and the target that the weighted products of both parts must sum to, which open at the end of the check. -/
def lastThree (v : Dealt) : Fin 3 → Kp := let c := c₅' t y v; ![c.x 0, c.y 0, c.z]
/-- The move of the random values of the check, for the move u of the kept values. -/
def checkMove (u : ℕ → Fp) (i : ℕ) : Kp := let P := plan t; let rise := lastThree t y (fun b => if b then u else 0) - lastThree t y 0
  let w (n a : ℕ) : Kp := weightAt (range n) (Nat.cast : ℕ → Fp) a y.r₂
  if i = 2 * P.k1 + 2 then -rise 0 / w (P.k2 + 1) 0 else if i = 2 * P.k1 + 3 then -rise 1 / w (P.k2 + 1) 0
  else if i = 2 * P.k1 + 4 + (spot t y - 1) then -rise 2 / w (2 * P.k2 + 1) (spot t y) else 0
/-- The move u of the kept values, with the move of the check's own values in their places. -/
def withCheck (u : Vals) : Vals := fun n => (if top t true ≤ n ∧ n < mid t then
  flatten (checkMove t y fun n => if n < top t true ∨ mid t ≤ n ∧ n < (count t true).1 - 8 then (u n).1 else 0) (n - top t true) else (u n).1, (u n).2)
/-- The solution for a packed batch with the replies γ. -/
def solution (b : Bool) : Vals := let y := course t γ
  if b then blinded ((count t true).1 - 8, 2816 * t.candidates + t.macCount.2) y.r₀
    (withCheck t y (outMove t γ total)) else 0

end Packed.Solve

namespace Patch
variable {G : Setup}
/-- The solution for a key generation or plain batch, from the transcript and the move of the outputs alone. -/
def solver (d : Transcript G) (total : OutputShares) : Bool → Vals := solution d (d.task.plan.course d) total

/-- The move of both deals for the move total of the outputs. -/
def delta (d : Transcript G) (total : OutputShares) : Bool → Vals :=
  if d.task.slots = 0 then solver d total else Packed.Solve.solution d.task d.reply total
end Patch
end MoulinHelped.Adaptive
