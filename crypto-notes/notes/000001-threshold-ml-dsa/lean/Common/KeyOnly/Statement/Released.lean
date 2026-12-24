import Common.KeyOnly.Statement
/-! # Notions that count released signatures

A stronger notion excuses a signature only if the signer released a response for it. The forgery may then sit at the point
of an attempt that the adversary stopped. This costs little if the simulator writes the hash only for attempts that will
pass, and the verdict stays hidden until the response shows: a stopped attempt is unwritten with the chance of a rejection.
The simulator here reads the true hash at the candidates of each attempt, and then writes over some of them. -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
variable (F : Signer) (C : Caps)

/-- The adversary wins with a signature that the stock verifier accepts under a valid key, and whose message and commitment `w₁` the signer's state does not excuse. If a
release excuses all commitments of its message, this is ordinary unforgeability counted at the release. If it excuses
its own commitment alone, this is the strong form, up to two signatures with one commitment. -/
def strict (excused : F.State → Bytes → High → Prop) (A : Forger F) : P Prop := do
  let k ← sample F.key
  let ((msg, s), st, _) ← A.serve (host F C k) (F.start, [])
  let (_, w, _) ← recompute call k.pub.pk msg s
  pure ((← accepts call 55 k.pub.pk msg s) ∧ F.valid st ∧ ¬ excused st msg w)
/-- A simulator that opens attempts as the signer does. Given an attempt's private data and the values at its
candidates, `fix` names the values to write over them. -/
structure Sparing (F : Signer) where
  (Sim Side : Type) (start : Sim)
  step : Public → (x : F.Call) → Sim → Prog (Ask Side) Ask.Ans (F.Reply x × Sim)
  fix : Side → Opened → Prog Seed (fun _ => Out) Opened
variable {F} (X : Sparing F)
/-- The candidates with the values of `f` where it names any. -/
def patch (o f : Opened) : Opened := o.map fun e => (e.1, (f.lookup e.1).getD e.2)
/-- The points that the simulator wrote over, by message and commitment. -/
abbrev Armed := List (Bytes × High)
def spare (ball : Seed → Out) : (y : Ask X.Side) → ℕ × Writes × Armed → PMF (y.Ans × ℕ × Writes × Armed)
  | .ball ct, s => pure (ball ct, s)
  | .attempt msg p, s => if C.Allow s.1 p then do
      let z ← p; let y ← unif (Fin z.1.length → Out)
      let o := List.ofFn fun i => (z.1[i], y i)
      let f ← fixed ball (X.fix z.2 o)
      pure (some (patch o f, z.2), s.1 + 1, s.2.1 ++ [(msg, patch o f)], s.2.2 ++ f.map fun e => (msg, e.1))
    else pure (none, s)
/-- One step of the simulator on fresh values. It shows the values after the writes, and keeps secret which it wrote. -/
def spared (ball : Seed → Out) (k : Public) (x : F.Call) (s : X.Sim × ℕ × Armed) :
    PMF ((F.Reply x × Writes) × X.Sim × ℕ × Armed) :=
  (lawWith (spare C X ball) (X.step k x s.1) (s.2.1, [], s.2.2)).map fun r => ((r.1.1, r.2.2.1), r.1.2, r.2.1, r.2.2.2)
/-- The environment also names a message and a commitment. A win that the signer does not excuse is bounded by the
chance of a win at a point that the simulator did not write. The hidden verdict enters as a stage with the factor
`1/π₀`, where `π₀` bounds from below the chance that an attempt with no release is unwritten. -/
def CloseStrict (excused : F.State → Bytes → High → Prop) (good : Key → Prop) (Φ : ℝ → ℝ) : Prop :=
  ∀ ball k (D : Prog F.Call (fun x => F.Reply x × Writes) (Prop × Bytes × High)), good k →
  ((lawWith (detached F C ball k) D (F.start, 0)).toOuterMeasure
    {r | r.1.1 ∧ F.valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2}).toReal ≤
  Φ ((lawWith (spared C X ball k.pub) D (X.start, 0, [])).toOuterMeasure {r | r.1.1 ∧ r.1.2 ∉ r.2.2.2}).toReal
/-- At the candidates, the table takes the values of `f` and forgets older ones. -/
def mend (T : Table) (mu : Bytes) (l : List High) (f : Opened) : Table :=
  l.foldl (fun T w => update T (mu ++ w1Encode w) (f.lookup w)) T
def sparse (pk : PK) : (y : Ask X.Side) → List Bytes × Armed × Table → P (y.Ans × List Bytes × Armed × Table)
  | .ball ct, s => (·, s) <$> call (List.ofFn ct)
  | .attempt msg p, s => if s.1.length < C.Q then do
      let mu ← digest (read s.2.2) pk msg; let z ← sample p
      let o ← (z.1.take C.m).mapM fun w => (w, ·) <$> call (mu ++ w1Encode w)
      let f ← (X.fix z.2 o).via fun ct => call (List.ofFn ct)
      pure (some (patch o f, z.2), msg :: s.1, s.2.1 ++ f.map (fun e => (msg, e.1)), mend s.2.2 mu z.1 f)
    else pure (none, s)
def sparseHost (k : Public) : (x : Bytes ⊕ F.Call) → X.Sim × List Bytes × Armed × Table →
    P (Two (fun _ => Out) F.Reply x × X.Sim × List Bytes × Armed × Table)
  | .inl x, s => (·, s) <$> read s.2.2.2 x
  | .inr c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (X.step k c s.1).serve (sparse C X k.pk) s.2
/-- The key-only forger beside this simulator. -/
def toNmaStrict (A : Forger F) (k : Public) : P (Bytes × Sig) :=
  Prod.fst <$> A.serve (sparseHost C X k) (X.start, [], [], fun _ => none)
/-- **The notions counted at the release reduce to key-only forgery too.** The simulator's attempts are redrawn once
more, which gives the inner root. They must be fresh under the keys that `fine` names, and the other keys are paid for. -/
def Released : Prop := ∀ (F : Signer) (C : Caps) (X : Sparing F) excused (χ : PMF Pair) good (fine : Key → Prop) (stages : List Stage) (κ y : ℝ)
  (A : Forger F) (v : Gains) (N w : ℕ), (∀ s ∈ stages, s.Ok) → CloseStrict C X excused good (chain stages) → 0 ≤ κ →
  RatioLe (.ofReal κ) F.key (ideal χ) → 0 ≤ C.ε → (∀ k x s, (F.step k x s).Calls (fun _ => true) w) →
  (∀ k x s, (X.step k x s).Calls (fun _ => true) w) → (∀ s o, (X.fix s o).Calls (fun _ => true) w) →
  (∀ k x s, fine k → Only C.Fit (X.step k.pub x s)) →
  Sends Sum.isLeft (fun _ : Unit => A) N → v.Bounds Sum.isLeft (fun _ : Unit => A) → 0 < y →
  let n := ((C.m + 2) * w + 7) * (N + 2); let n' := ((C.m + w + 2) * w + 7) * (N + 2)
  κ * (√(World.rom.nma true χ 55 (toNmaStrict C X A) + ((ideal χ).toOuterMeasure {k | ¬ fine k}).toReal +
    v.collide 1 (N * (w * (C.m + w + 3)) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 +
    v.freshE 1 n' C.Q C.ε) + v.freshX 1 n' C.Q C.ε) ^ 2 ≤ y →
  Near (Pr (strict F C excused A)) (chain stages y + spoilt F good) (v.freshX 1 n C.Q C.ε) (v.freshE 1 n C.Q C.ε)
end Common.KeyOnly
