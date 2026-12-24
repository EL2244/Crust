import Common.KeyOnly.Statement.Unguarded
/-! # Many keys

The adversary speaks to `G` signers of one design, each with a seed and key of its own, and may forge under any of them. A guess of the
key costs the factor `G`. A key generation that the adversary stops, or that fails a test, is one of the `G`. The games
open every attempt, and `Unguarded` leads from them to the claims for one key. -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
variable (F : Signer) (C : Caps) (G : ℕ)
/-- The adversary names the signer in each call, and the key of its forgery. -/
abbrev AnyForger := Prog (Bytes ⊕ Fin G × F.Call) (Two (fun _ => Out) fun c => F.Reply c.2) (Fin G × Bytes × Sig)
abbrev States := Fin G → F.State × List Bytes
variable {G}
def hostMany (k : Fin G → Key) : (x : Bytes ⊕ Fin G × F.Call) → States F G →
    P (Two (fun _ => Out) (fun c => F.Reply c.2) x × States F G)
  | .inl x, s => (·, s) <$> call x
  | .inr c, s => (fun r => (r.1, update s c.1 r.2)) <$> hostAll F C (k c.1) (.inr c.2) (s c.1)
/-- `gameAll` with `G` keys. The caps hold for each key. -/
def gameMany (A : AnyForger F G) : P Prop := do
  let k ← sample (each G fun _ => F.key)
  let ((g, msg, s), st) ← A.serve (hostMany F C k) fun _ => (F.start, [])
  pure ((← accepts call 55 (k g).pub.pk msg s) ∧ F.valid (st g).1 ∧ msg ∉ (st g).2)
/-- `strictAll` with `G` keys. -/
def strictMany (excused : F.State → Bytes → High → Prop) (A : AnyForger F G) : P Prop := do
  let k ← sample (each G fun _ => F.key)
  let ((g, msg, s), st) ← A.serve (hostMany F C k) fun _ => (F.start, [])
  let (_, w, _) ← recompute call (k g).pub.pk msg s
  pure ((← accepts call 55 (k g).pub.pk msg s) ∧ F.valid (st g).1 ∧ ¬ excused (st g).1 msg w)
/-- Calls for the guessed signer pass on. The other signers run here, on their own keys. -/
def others : (x : Bytes ⊕ Fin G × F.Call) → Fin G × (Fin G → Key) × States F G →
    Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply)
      (Two (fun _ => Out) (fun c => F.Reply c.2) x × Fin G × (Fin G → Key) × States F G)
  | .inl x, s => (·, s) <$> call (R := Two (fun _ => Out) F.Reply) (.inl x)
  | .inr c, s => if c.1 = s.1 then (·, s) <$> call (R := Two (fun _ => Out) F.Reply) (.inr c.2) else
      (fun r => (r.1, s.1, s.2.1, update s.2.2 c.1 r.2)) <$> (hostAll F C (s.2.1 c.1) (.inr c.2) (s.2.2 c.1)).via
        fun x => call (R := Two (fun _ => Out) F.Reply) (.inl x)
/-- A place for the one signer, and keys for the others. -/
def guess (G : ℕ) [NeZero G] : PMF (Fin G × (Fin G → Key) × States F G) := do
  pure (← unif (Fin G), ← each G fun _ => F.key, fun _ => (F.start, []))
/-- The forger against one signer. It runs the adversary once. -/
def anyKey [NeZero G] (A : AnyForger F G) : Forger F := do (·.1.2) <$> A.serve (others F C) (← sample (guess F G))
/-- **`G` keys cost the factor `G`.** The counts and gains that the claims for one key read pass to the guessing forger, which
makes `n` calls of the hash for the other signers. -/
def ManyKeys : Prop := ∀ (F : Signer) (C : Caps) (G : ℕ) [NeZero G] (A : AnyForger F G),
  Pr (gameMany F C A) ≤ G * Pr (gameAll F C (anyKey F C A)) ∧
  (∀ excused, Pr (strictMany F C excused A) ≤ G * Pr (strictAll F C excused (anyKey F C A))) ∧
  ∀ N w : ℕ, (∀ k x s, (F.step k x s).Calls (fun _ => true) w) → Sends Sum.isLeft (fun _ : Unit => A) N →
    let n := (C.m + 2) * w * N
    Sends Sum.isLeft (fun _ : Unit => anyKey F C A) N ∧
    (∀ v : Gains, v.Bounds Sum.isLeft (fun _ : Unit => A) →
      (v.under (fun k => k) n).Bounds Sum.isLeft fun _ : Unit => anyKey F C A) ∧
    ∀ q, Law.Calls Sum.isLeft A q → Law.Calls Sum.isLeft (anyKey F C A) (q + n)
end Common.KeyOnly
