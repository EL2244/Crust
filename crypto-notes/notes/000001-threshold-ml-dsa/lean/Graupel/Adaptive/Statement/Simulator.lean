import Graupel.Adaptive.Statement.Box
import Graupel.Statement.Smudging
/-! # Graupel under adaptive corruption: the simulator, and the whole step at the protocol's widths

On the wire each sum is reduced modulo a number m, and a simulator knows the centre of a sum only modulo m. This file
defines a box that is told the centre of a sum modulo m when the sum is asked for, and a party's centres when the party is
corrupted. It holds no centre of an honest party. The last claim goes from the real box to this one in one step, with the
widths and caps of the static claim `Graupel.Smudging`.

The real box of this file draws exact Gaussians and shows no coins, so its factor leaves out the sampler's cost, which
the static factor holds. `Statement/Coins.lean` adds it. The error e must be small as a real number, so a caller adds to
its centre a multiple of m that reads all shares. `Statement/Shares.lean` has this step, and shows that the multiple is
lost. -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Common
open scoped ENNReal
variable {N : ℕ} {α S : Type}

/-! ## Sums and their centres modulo m -/

/-- The real number x modulo m, in [0, m). At m = 0 it is x. -/
def wrap (m : ℕ) (x : ℝ) : ℝ := x - m * ⌊x / m⌋
/-- The same box with each sum reduced modulo its m. The draws of a corrupted party are shown whole, but for the last honest party of a sum: its draw is not
shown, and the replies fix it only modulo m. -/
def wired (box : (z : Ask N) → S → PMF (z.Reply × S)) : (z : Ask N) → S → PMF (z.Reply × S)
  | .close x, s => (box (.close x) s).map fun r => (r.1 % x.m, r.2)
  | .corrupt i, s => box (.corrupt i) s

/-- What the simulator is told: the widths, the modulus, the honest parties and the centre t of a sum, or the centres c
of a corrupted party in all earlier sums, newest first. -/
inductive Told (N : ℕ) | close (σ υ : ℝ) (m : ℕ) (H : Finset (Fin N)) (t : ℝ) | corrupt (i : Fin N) (c : List ℝ)
/-- The sum modulo m, or the party's draw in each earlier sum. -/
abbrev Told.Reply : Told N → Type | close .. => ℤ | corrupt .. => List (Option ℤ)
/-- What the simulator keeps of a sum: the widths, and the noise n that is left among the parties H. -/
structure Rest (N : ℕ) where (σ υ : ℝ) (H : Finset (Fin N)) (n : ℝ)
/-- A corruption: one link of the chain for each sum a in which party i has a part, around the party's centre c. -/
def simFall (i : Fin N) : List (Rest N × ℝ) → PMF (List (Option ℤ) × List (Rest N))
  | [] => .pure ([], [])
  | (a, c) :: s => if i ∈ a.H ∧ 2 ≤ #a.H then
      (gauss (a.σ * left a.σ a.υ (#a.H - 1) / left a.σ a.υ #a.H) (c + a.n * a.σ ^ 2 / left a.σ a.υ #a.H ^ 2)).bind fun y =>
        (simFall i s).map fun r => (some y :: r.1, { a with H := a.H.erase i, n := a.n - (y - c) } :: r.2)
    else (simFall i s).map fun r => (none :: r.1, a :: r.2)
/-- The simulator's box. -/
def simBox : (z : Told N) → List (Rest N) → PMF (z.Reply × List (Rest N))
  | .close σ υ m H t, s => (gauss (left σ υ #H) t).map fun R => (R % m, ⟨σ, υ, H, R - t⟩ :: s)
  | .corrupt i c, s => simFall i (s.zip c)
/-- What the game passes on to the simulator's box. It keeps the centres of the earlier requests. For a sum it draws the
hidden part V and passes on the simulator's centre plus V, modulo m. For a corruption it passes on that party's centres.
The test ok stays in the game. It may read any centre, and the simulated run then depends on that centre through the test.
The box itself reads no centre of an honest party. -/
def tell (ok : Value N → Prop) : (z : Ask N) → List (Fin N → ℝ) → Prog (Told N) Told.Reply (z.Reply × List (Fin N → ℝ))
  | .close x, s => if ok x then do
      let V ← sample x.ν
      let R ← call (R := Told.Reply) (.close x.σ x.υ x.m x.H (wrap x.m (∑ j ∈ x.H, x.c j + x.e + V)))
      pure (R, x.c :: s)
    else pure (0, s)
  | .corrupt i, s => (·, s) <$> call (R := Told.Reply) (.corrupt i (s.map (· i)))
/-- The distribution of a program's result when the simulator's box answers. -/
def simulated (ok : Value N → Prop) (p : Prog (Ask N) Ask.Reply α) : PMF α :=
  (lawWith simBox (p.serve (tell ok) []) []).map fun r => r.1.1
/-- **The simulator needs no centre of an honest party.** With sums modulo m, the box of chains with a hidden part and
the simulator's box give each program the same distribution. -/
def BoxBlind : Prop := ∀ (N : ℕ) (α : Type) (ok : Value N → Prop) (p : Prog (Ask N) Ask.Reply α),
  (∀ x, ok x → 0 ≤ x.υ ∧ x.υ < x.σ ∧ x.H.Nonempty) → result (wired (hiddenBox ok)) p = simulated ok p

/-! ## The hidden part at the lock -/

/-- The error of the lock's module-LWE samples on the grid 1/G, scaled to a place of the lock as in `wrappedDraw`. -/
def lockError (G : ℕ) [NeZero G] : PMF ℝ := (realError G).map fun w => 2 ^ 11 * ((gridPoint w.1 + w.2) / 769)
/-- The request has the width of the protocol's noise of kind d, and its hidden part: the lock's error at a place of the
lock, and none elsewhere. -/
def Value.Is (G : ℕ) [NeZero G] (d : NoiseDraw) (x : Value N) : Prop := d ≠ .blind ∧ x.σ = d.deviation ∧ x.H.Nonempty ∧
  if d = .place then x.υ = 2 ^ 11 * 1.5 / 769 ∧ x.ν = lockError G else x.υ = 0 ∧ x.ν = .pure 0
/-- **The lock's error can be the hidden part**, at the ratio 1 + 2^-59. The lock's problem has the grid G = 2^400. -/
def LockSmooth : Prop := ∀ (N G : ℕ) [NeZero G] (x : Value N), 8 ≤ G → x.Is G .place → x.Smooth (1 + 1 / 2 ^ 59)

/-! ## From the real box to the simulator -/

/-- On each path the weights of the program's calls add up to at most W. -/
def Adds {Q : Type} {R : Q → Type} (weight : Q → ℝ) : Prog Q R α → ℝ → Prop
  | .ret _, W => 0 ≤ W
  | .draw _ k, W => ∀ b, Adds weight (k b) W
  | .ask z k, W => ∀ r, Adds weight (k r) (W - weight z)
/-- The most sums of each kind in one attempt. -/
def sums : NoiseDraw → ℕ | .wide => 1280 | .narrow => 1536 | .place => lockPlaces 128 | .two => 1 + 1280 | .blind => 0
/-- The static caps on the squared errors of one attempt, for 128 signers. -/
def squares : NoiseDraw → ℝ
  | .wide | .narrow => SmudgeStep.nonce.cap 128
  | .place => SmudgeStep.lock.cap 128
  | .two => SmudgeStep.value.cap 128 + SmudgeStep.response.cap 128
  | .blind => 0
/-- The part of the error that the caps bound. A party of the protocol rounds its centre to within 2 / 2^bits, so with
rounded centres 128 parties add at most 2 · 128 / 2^bits to the error. -/
def Value.excess (rounded : Bool) (d : NoiseDraw) (x : Value N) : ℝ :=
  max 0 (|x.e| - if rounded then 2 * 128 / 2 ^ d.bits else 0)
/-- The weight w on each request in ok that has the width of the kind d, and 0 on all other calls. -/
def weigh (ok : Value N → Prop) (d : NoiseDraw) (w : Value N → ℝ) : Ask N → ℝ
  | .close x => if ok x ∧ x.σ = d.deviation then w x else 0
  | .corrupt _ => 0
/-- The caps of 2^60 attempts, on the number of sums of each kind and on their squared errors. -/
def Caps (rounded : Bool) (ok : Value N → Prop) (p : Prog (Ask N) Ask.Reply α) : Prop := ∀ d : NoiseDraw,
  Adds (weigh ok d fun _ => 1) p (2 ^ 60 * sums d) ∧ Adds (weigh ok d fun x => x.excess rounded d ^ 2) p (2 ^ 60 * squares d)
/-- **The whole step.** For at most 128 parties, corruptions in any adaptive order, each test fin with values in [0, 1]
and each order a up to 4,096, the mean in the real run is at most (F · mean in the simulated run)^(1 - 1/a). The factor F
is 1.014 for exact centres and 1.02 for rounded ones, so ln F is below 2^-6.16 and 2^-5.65. -/
def Whole : Prop := ∀ (N G : ℕ) [NeZero G] (α : Type) (ok : Value N → Prop) (p : Prog (Ask N) Ask.Reply α)
  (fin : α → ℝ≥0∞) (a : ℝ) (rounded : Bool), N ≤ 128 → 8 ≤ G → (∀ x, ok x → ∃ d, x.Is G d) → Caps rounded ok p →
  (∀ b, fin b ≤ 1) → 1 < a → a ≤ 4096 →
  mean (result (wired (realBox ok)) p) fin ≤
    (.ofReal (if rounded then 1.02 else 1.014) * mean (simulated ok p) fin) ^ (1 - 1 / a)

end Graupel.Adaptive
