import Common.KeyOnly.Statement.Released
/-! # The game with no test on the signer's attempts

The games of the other statements refuse an attempt whose commitment is too easy to guess. A real signer goes on. If no
such attempt occurs under a good key, the two games differ on the other keys alone. The cap `Q` on attempts stays: it is
the design's own cap, or a bound on what the adversary asks for. -/
noncomputable section
namespace Common.KeyOnly
open Classical
variable (F : Signer) (C : Caps)
/-- Under a good key each attempt fits. -/
def Fresh (good : Key → Prop) : Prop := ∀ k x s, good k → Only C.Fit (F.step k x s)
/-- The game opens every attempt up to the cap `Q`, at its first `m` candidates. -/
def answerAll {S : Type} (pk : PK) : (y : Ask S) → List Bytes → P (y.Ans × List Bytes)
  | .ball ct, l => (·, l) <$> call (List.ofFn ct)
  | .attempt msg p, l => if l.length < C.Q then do
      let mu ← digest call pk msg; let z ← sample p
      let o ← (z.1.take C.m).mapM fun w => (w, ·) <$> call (mu ++ w1Encode w)
      pure (some (o, z.2), msg :: l)
    else pure (none, l)
def hostAll (k : Key) : (x : Bytes ⊕ F.Call) → F.State × List Bytes →
    P (Two (fun _ => Out) F.Reply x × F.State × List Bytes)
  | .inl x, s => (·, s) <$> call x
  | .inr c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (F.step k c s.1).serve (answerAll C k.pub.pk) s.2
def gameAll (A : Forger F) : P Prop := do
  let k ← sample F.key
  let ((msg, s), st, l) ← A.serve (hostAll F C k) (F.start, [])
  pure ((← accepts call 55 k.pub.pk msg s) ∧ F.valid st ∧ msg ∉ l)
def strictAll (excused : F.State → Bytes → High → Prop) (A : Forger F) : P Prop := do
  let k ← sample F.key
  let ((msg, s), st, _) ← A.serve (hostAll F C k) (F.start, [])
  let (_, w, _) ← recompute call k.pub.pk msg s
  pure ((← accepts call 55 k.pub.pk msg s) ∧ F.valid st ∧ ¬ excused st msg w)
def Unguarded : Prop := ∀ (F : Signer) (C : Caps) good (A : Forger F), Fresh F C good →
  Pr (gameAll F C A) ≤ Pr (game F C A) + spoilt F good ∧
  ∀ excused, Pr (strictAll F C excused A) ≤ Pr (strict F C excused A) + spoilt F good
end Common.KeyOnly
