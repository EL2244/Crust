import Common.KeyOnly.Statement
/-! # The first and the last step on their own

A design whose simulation takes computational steps proves its own bound between two games: the signer with fresh values
written over the hash, and the simulator. The claims here lead into the first game and out of the second.

The two games also differ in the key, which is the design's own in the first and ideal in the second. So the design's bound
holds its statistical stages and the factor on the key too. The first game keeps the test on masses, which no reduction can
run, and `ByCount` in `Together` removes it. There is no further oracle, and the matrix of the second game is uniform
(`LastStep` takes any distribution). The simulator must run fast, as in `Ordinary`. -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
variable (F : Signer) (C : Caps)
/-- Each attempt takes fresh uniform values, which are written over the hash. -/
def writes {S : Type} (pk : PK) : (y : Ask S) → List Bytes × Table → P (y.Ans × List Bytes × Table)
  | .ball ct, s => (·, s) <$> read s.2 (List.ofFn ct)
  | .attempt msg p, s => if C.Allow s.1.length p then do
      let mu ← digest (read s.2) pk msg; let z ← sample p; let y ← sample (unif (Fin z.1.length → Out))
      let o := List.ofFn fun i => (z.1[i], y i)
      pure (some (o, z.2), msg :: s.1, put s.2 mu o)
    else pure (none, s)
/-- The host of the adversary: the hash through the table, and the signer's steps. -/
def writing (k : Key) : (x : Bytes ⊕ F.Call) → F.State × List Bytes × Table →
    P (Two (fun _ => Out) F.Reply x × F.State × List Bytes × Table)
  | .inl x, s => (·, s) <$> read s.2.2 x
  | .inr c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (F.step k c s.1).serve (writes C k.pub.pk) s.2
/-- The real game with these values. All parties read the hash through the table. -/
def written (A : Forger F) : P Prop := do
  let k ← sample F.key
  let ((msg, s), st, l, T) ← A.serve (writing F C k) (F.start, [], fun _ => none)
  pure ((← accepts (read T) 55 k.pub.pk msg s) ∧ F.valid st ∧ msg ∉ l)
/-- The game beside the simulator. -/
def simulated (χ : PMF Pair) (A : Forger F) : P Prop := do
  let k ← sample (ideal χ)
  let ((msg, s), _, l, T) ← A.serve (simHost F k.pub) (F.simStart, [], fun _ => none)
  pure ((← accepts (read T) 55 k.pub.pk msg s) ∧ msg ∉ l)
/-- Writing fresh values costs the terms for reprogramming, and forwarding the forgery costs a collision of `μ`. -/
def Halves : Prop := ∀ (F : Signer) (C : Caps) (χ : PMF Pair) (A : Forger F) (v : Gains) (N w : ℕ), 0 ≤ C.ε → Light F w →
  Sends Sum.isLeft (fun _ : Unit => A) N → v.Bounds Sum.isLeft (fun _ : Unit => A) →
  let n := ((C.m + 2) * w + 7) * (N + 2)
  Near (Pr (game F C A)) (Pr (written F C A)) (v.freshX 1 n C.Q C.ε) (v.freshE 1 n C.Q C.ε) ∧
  Pr (simulated F χ A) ≤ World.rom.nma true χ 55 (toNma F A) + v.collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512
end Common.KeyOnly
