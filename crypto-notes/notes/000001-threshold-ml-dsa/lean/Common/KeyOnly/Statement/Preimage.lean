import Common.KeyOnly.Statement.Unguarded
import Common.LowBits.Statement
/-! # A second way to win: a short preimage of `t`

In some proofs one kind of lie passes only if the adversary knows a short preimage of `t`, so the game lets it win with one.
Such a preimage signs. An adversary that may win either way gives a forger against the same signer, with one more call
that shows the public key, and the claims on forgery apply to it. The games open every attempt, as in `Unguarded`. -/
noncomputable section
namespace Common.KeyOnly
open Classical Function LowBits
variable (F : Signer) (C : Caps)
def Preimage (k : Public) (s : Pair) : Prop := size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ image k.1.2 s = k.2
/-- The adversary outputs a message with a signature, and a candidate for a preimage. -/
abbrev Finder := Prog (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) ((Bytes × Sig) × Pair)
def gameEither (A : Finder F) : P Prop := do
  let k ← sample F.key
  let (((msg, s), x), st, l) ← A.serve (hostAll F C k) (F.start, [])
  pure (F.valid st ∧ ((← accepts call 55 k.pub.pk msg s) ∧ msg ∉ l ∨ Preimage k.pub x))
def strictEither (excused : F.State → Bytes → High → Prop) (A : Finder F) : P Prop := do
  let k ← sample F.key
  let (((msg, s), x), st, _) ← A.serve (hostAll F C k) (F.start, [])
  let (_, w, _) ← recompute call k.pub.pk msg s
  pure (F.valid st ∧ ((← accepts call 55 k.pub.pk msg s) ∧ ¬ excused st msg w ∨ Preimage k.pub x))
abbrev Shows (F : Signer) : Option F.Call → Type | none => Public | some c => F.Reply c
/-- The signer with one more call, which shows the seed, the matrix and `t`. -/
@[reducible] def showing : Signer := { F with
  Call := Option F.Call
  Reply := Shows F
  step := fun k => fun | none, s => .ret (k.pub, s) | some c, s => F.step k c s
  sim := fun k => fun | none, s => .ret ((k, []), s) | some c, s => F.sim k c s }
@[reducible] def Sparing.showing {F : Signer} (X : Sparing F) : Sparing (showing F) := { X with
  step := fun k => fun | none, s => .ret (k, s) | some c, s => X.step k c s }
/-- The forger. If the adversary's candidate is a preimage, it signs a random message with it. -/
def signing (pre : Bytes) (L : ℕ) (A : Finder F) : Forger (showing F) := do
  let a ← A.via (R' := Two (fun _ => Out) (Shows F)) fun
    | .inl x => call (R := Two (fun _ => Out) (Shows F)) (.inl x)
    | .inr c => call (R := Two (fun _ => Out) (Shows F)) (.inr (some c))
  let k : Public ← call (R := Two (fun _ => Out) (Shows F)) (.inr none)
  if Preimage k a.2 then Prog.via (fun x => call (R := Two (fun _ => Out) (Shows F)) (.inl x)) (do
    let m ← sample (message pre)
    pure (m, (← Stock.sign call 55 L k.1 a.2 m).getD ⟨[], 0, fun _ => false⟩) : P (Bytes × Sig))
  else pure a.1
/-- **The second way to win adds the stock signer's rate of failure and a guess of a random message,** for keys with
coefficients in `[-4, 4]`. In the strict game each state excuses at most `n` messages, so a design must cap its log of releases.
All premises of the claims on forgery pass to the signer that shows its key. -/
def SecondWin : Prop := ∀ (F : Signer) (C : Caps) (A : Finder F) pre L,
  (∀ χ (κ : ℝ), Short χ → 0 ≤ κ → RatioLe (.ofReal κ) F.key (ideal χ) →
    Pr (gameEither F C A) ≤ Pr (gameAll (showing F) C (signing F pre L A)) + κ * fail .rom pre χ L + C.Q / 2 ^ 512 ∧
    ∀ (excused : F.State → Bytes → High → Prop) (n : ℕ), (∀ st, {m | ∃ w, excused st m w}.encard ≤ n) →
      Pr (strictEither F C excused A) ≤
        Pr (strictAll (showing F) C excused (signing F pre L A)) + κ * fail .rom pre χ L + n / 2 ^ 512) ∧
  (∀ good Φ, Close F C good Φ → Close (showing F) C good Φ) ∧
  (∀ (X : Sparing F) excused good Φ, CloseStrict C X excused good Φ → CloseStrict C X.showing excused good Φ) ∧
  (∀ w, Light F w → Light (showing F) w) ∧ (∀ good, Fresh F C good → Fresh (showing F) C good) ∧
  (∀ w, (∀ k x s, (F.step k x s).Calls (fun _ => true) w) → ∀ k x s, ((showing F).step k x s).Calls (fun _ => true) w) ∧
  (∀ X : Sparing F, (∀ w, (∀ k x s, (X.step k x s).Calls (fun _ => true) w) → ∀ k x s, (X.showing.step k x s).Calls (fun _ => true) w) ∧
    ∀ k, (∀ x s, Only C.Fit (X.step k x s)) → ∀ x s, Only C.Fit (X.showing.step k x s)) ∧
  ∀ N, Sends Sum.isLeft (fun _ : Unit => A) N → Sends Sum.isLeft (fun _ : Unit => signing F pre L A) (N + 1) ∧
    (∀ v : Gains, v.Bounds Sum.isLeft (fun _ : Unit => A) →
      (v.under (fun k => k) (2 * L + 2)).Bounds Sum.isLeft fun _ : Unit => signing F pre L A) ∧
    ∀ q, Law.Calls Sum.isLeft A q → Law.Calls Sum.isLeft (signing F pre L A) (q + (2 * L + 2))
end Common.KeyOnly
