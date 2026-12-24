import Common.KeyOnly.Statement.Unguarded
/-! # The strong form: one more signature than releases

The adversary wins with more distinct valid signatures on a message than the signer released responses for it. Either
one of them has a commitment that was not released, which is a win of `strictAll`, or two share a commitment, which solves
ML-DSA-65's own instance of MSIS. -/
noncomputable section
namespace Common.KeyOnly
open Classical
variable {F : Signer} (C : Caps)
abbrev Calls (F : Signer) : Bytes ⊕ F.Call → Type := Two (fun _ => Out) F.Reply
/-- The adversary names the key, a message and a list of signatures. -/
abbrev ManyForger (F : Signer) := Prog (Bytes ⊕ F.Call) (Calls F) (PK × Bytes × List Sig)
/-- The releases that the signer's state holds, and those that a reply announces. -/
structure Notes (F : Signer) where
  log : F.State → List (Bytes × High)
  note : (x : F.Call) → F.Reply x → List (Bytes × High)
/-- Replies announce each release. The notion is as strong as the notes: a design notes one pair for each response that a
reply shows, and no other. -/
def Notes.Public (N : Notes F) : Prop :=
  N.log F.start = [] ∧ ∀ k x s, Leaves (fun r => N.log r.2 = N.note x r.1 ++ N.log s) (F.step k x s)
variable (N : Notes F) (n : ℕ)
def oneMore (A : ManyForger F) : P Prop := do
  let k ← sample F.key
  let ((pk, msg, l), st, _) ← A.serve (hostAll F C k) (F.start, [])
  let ok ← l.mapM (accepts call 55 k.pub.pk msg)
  pure (pk = k.pub.pk ∧ (∀ v ∈ ok, v) ∧ l.Nodup ∧ l.length ≤ n ∧ F.valid st ∧
    ((N.log st).filter (·.1 = msg)).length < l.length)
/-- Each signature with the commitment that the verifier recomputes. -/
def marked {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (a : PK × Bytes × List Sig) : M (List (Sig × High)) :=
  (a.2.2.take n).mapM fun s => do pure (s, (← recompute hash a.1 a.2.1 s).2.1)
/-- The forger that notes the releases, and outputs the first signature whose commitment is not among them. -/
def picking : Layer Unit (Calls F) (PK × Bytes × List Sig) Unit (Calls F) (Bytes × Sig) where
  σ := List (Bytes × High)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := pure ((), [])
  host
    | .inl x, l => .ask (.inl (.inl x)) fun r => .ret (r, l)
    | .inr c, l => .ask (.inl (.inr c)) fun r => .ret (r, N.note c r ++ l)
  last a l := do
    let m ← marked n (fun x => call (R := Two (Calls F) Nothing) (.inl (.inl x))) a
    pure (a.2.1, ((m.find? fun e => (a.2.1, e.2) ∉ l).map (·.1)).getD ⟨[], 0, fun _ => false⟩)
/-- The solver for MSIS. It draws the secret, runs the real signer, and subtracts two responses with one commitment. -/
def twin (χ : PMF Pair) (A : ManyForger F) (a : Rho × Mat) : P (Vec 5 Fq × Vec 6 Fq) := do
  let s ← sample χ
  let r ← A.serve (hostAll F C (a, s)) (F.start, [])
  let m ← marked n call r.1
  let x := ((m ×ˢ m).find? fun e => e.1.2 = e.2.2 ∧ e.1.1.z ≠ e.2.1.z).elim 0 fun e => e.1.1.z - e.2.1.z
  pure (x, -a.2.app x)
/-- **One more signature.** The forger keeps the adversary's count of messages and, up to `3 n` calls, its gains, so the
claim on released signatures applies to it, through `Unguarded`. -/
def OneMore : Prop := ∀ (F : Signer) (C : Caps) (N : Notes F) (n : ℕ) (χ : PMF Pair) (κ : ℝ) (A : ManyForger F),
  N.Public → 0 ≤ κ → RatioLe (.ofReal κ) F.key (ideal χ) → let B := (picking N n).run fun _ => A
  Pr (oneMore C N n A) ≤ Pr (strictAll F C (fun st m w => (m, w) ∈ N.log st) (B ())) + κ * World.rom.msis65 (twin C n χ A) ∧
  ∀ m, Sends Sum.isLeft (fun _ : Unit => A) m → Sends Sum.isLeft B m ∧ ∀ v : Gains,
    v.Bounds Sum.isLeft (fun _ : Unit => A) → (v.under id (3 * n)).Bounds Sum.isLeft B
end Common.KeyOnly
