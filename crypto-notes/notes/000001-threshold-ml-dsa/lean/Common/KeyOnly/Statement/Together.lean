import Common.KeyOnly.Statement.Bare
import Common.KeyOnly.Statement.Halves
import Common.KeyOnly.Statement.Matrix
import Common.KeyOnly.Statement.Shared
/-! # The extensions side by side

`Halves`, `Bare` and `OrdinaryShared` take a uniform matrix, and `AnyMatrix` takes no further oracle. The claims here join them:
each holds for any joint distribution `seeds` of seed and matrix, and the last two reach the worlds with further random oracles,
in which `Fips204` and `LowBits` speak of the standard's ExpandA. As in `AnyMatrix`, the end term is then an assumption on that
function beside a random `H`. -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
variable (F : Signer) (C : Caps)

/-! ## The written game with a counter -/
/-- `writes` with a counter in place of the test on masses, at the first `m` candidates. -/
def writesAll {S : Type} (pk : PK) : (y : Ask S) → List Bytes × Table → P (y.Ans × List Bytes × Table)
  | .ball ct, s => (·, s) <$> read s.2 (List.ofFn ct)
  | .attempt msg p, s => if s.1.length < C.Q then do
      let mu ← digest (read s.2) pk msg; let z ← sample p; let l := z.1.take C.m; let y ← sample (unif (Fin l.length → Out))
      let o := List.ofFn fun i => (l[i], y i)
      pure (some (o, z.2), msg :: s.1, put s.2 mu o)
    else pure (none, s)
def writingAll (k : Key) : (x : Bytes ⊕ F.Call) → F.State × List Bytes × Table →
    P (Two (fun _ => Out) F.Reply x × F.State × List Bytes × Table)
  | .inl x, s => (·, s) <$> read s.2.2 x
  | .inr c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (F.step k c s.1).serve (writesAll C k.pub.pk) s.2
/-- The game `written` in the form that a reduction can run. -/
def writtenAll (A : Forger F) : P Prop := do
  let k ← sample F.key
  let ((msg, s), st, l, T) ← A.serve (writingAll F C k) (F.start, [], fun _ => none)
  pure ((← accepts (read T) 55 k.pub.pk msg s) ∧ F.valid st ∧ msg ∉ l)
/-- A reduction for a computational step cannot test masses. It starts from `writtenAll`, and pays the keys that are not good once more. -/
def ByCount : Prop := ∀ (F : Signer) (C : Caps) good (A : Forger F), Fresh F C good →
  Pr (written F C A) ≤ Pr (writtenAll F C A) + spoilt F good

/-! ## Any distribution of seed and matrix -/
variable (seeds : PMF (Rho × Mat))
/-- The random oracle model with seed and matrix drawn from `seeds`. -/
abbrev romOn : World := { World.rom with matrix := sample seeds }
/-- The same beside further random oracles. -/
abbrev romWithOn {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : World := { World.romWith ν with matrix := sample seeds }
/-- `simulated` under such a key. -/
def simulatedOn (χ : PMF Pair) (A : Forger F) : P Prop := do
  let k ← sample (idealOn seeds χ)
  let ((msg, s), _, l, T) ← A.serve (simHost F k.pub) (F.simStart, [], fun _ => none)
  pure ((← accepts (read T) 55 k.pub.pk msg s) ∧ msg ∉ l)
/-- The last step of `Halves`. Its first step reads the design's own key and needs no change. -/
def LastStep : Prop := ∀ (F : Signer) seeds (χ : PMF Pair) (A : Forger F) (v : Gains) (N w : ℕ), Light F w →
  Sends Sum.isLeft (fun _ : Unit => A) N → v.Bounds Sum.isLeft (fun _ : Unit => A) → Pr (simulatedOn F seeds χ A) ≤
    (romOn seeds).nma true χ 55 (toNma F A) + v.collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512
/-- `atMu` under such a key. -/
def atMuOn (χ : PMF Pair) (B : Public → P (Dig × Sig)) : P Prop := do
  let k ← sample (idealOn seeds χ); let a ← B k.pub
  acceptsAt call k.pub.pk (List.ofFn a.1) a.2
/-- `Bare` under such a key. -/
def BareOn : Prop := ∀ seeds (χ : PMF Pair) (pre : Bytes) (B : Public → P (Dig × Sig)) (v : Gains), pre.length < 704 →
  v.Bounds (fun _ => true) B → Pr (atMuOn seeds χ B) ≤ (romOn seeds).nma true χ 55 (toMessage pre B) + v.factor 1 2 (2 ^ 512)
/-- A key-only forger that calls the hash alone wins as often beside further random oracles. So the end terms above are
advantages in those worlds too. -/
def SameBeside : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) seeds (χ : PMF Pair)
  (B : Public → P (Bytes × Sig)), (romOn seeds).nma true χ 55 B = (romWithOn seeds ν).nma true χ 55 fun k => onHash (B k)
/-- `OrdinaryShared` under such a key. -/
def SharedOn : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (F : Shared V)
  (C : Caps) seeds (χ : PMF Pair) good (stages : List Stage) (κ y : ℝ) (A : F.Forger) (v : Gains) (N w : ℕ), (∀ s ∈ stages, s.Ok) →
  (∀ g, Close (F.at g) C good (chain stages) ∧ Light (F.at g) w) → 0 ≤ κ → RatioLe (.ofReal κ) F.key (idealOn seeds χ) →
  0 ≤ C.ε → Sends Sum.isLeft (fun _ : Unit => A) N → v.Bounds Sum.isLeft (fun _ : Unit => A) → 0 < y →
  κ * ((romWithOn seeds ν).nma true χ 55 (F.toNma A) + v.collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512) ≤ y →
  let n := ((C.m + 2) * w + 7) * (N + 2)
  0 ≤ v.freshX 1 n C.Q C.ε → 0 ≤ v.freshE 1 n C.Q C.ε →
  Near ((World.romWith ν).Pr (F.game C A)) (chain stages y + (F.key.toOuterMeasure {k | ¬ good k}).toReal)
    (v.freshX 1 n C.Q C.ε) (v.freshE 1 n C.Q C.ε)
end Common.KeyOnly
