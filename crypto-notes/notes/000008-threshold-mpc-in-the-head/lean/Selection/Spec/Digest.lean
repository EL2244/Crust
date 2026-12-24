import Selection.Spec.Single
/-! # Key-only forgery on strings and on messages (`simulators:digest` of the paper) -/
namespace Selection.Scheme
open Faest
open Faest.Prog hiding pure bind
variable (S : Scheme) (n : Nat) {α : Type}

/-- The functions of the scheme, and a digest `H₀` of messages with `n` output bits. -/
inductive MsgQ (S : Scheme) where
  | fn (q : S.Query)
  | digest (msg : Bits)

abbrev MsgSig : Sig := ⟨MsgQ S, fun | .fn q => S.All.R q | .digest _ => BitVec n⟩

def fns (p : Prog S.All α) : Prog (S.MsgSig n) α := p.lift fun q => ask (S := S.MsgSig n) (.fn q)

/-- Key-only forgery for the scheme that signs `msg` as `μ = H₀(msg)`. -/
def nmaMsgGame (B : S.PK → Prog (S.MsgSig n) (Bits × S.Signature)) : Prog (S.MsgSig n) Bool := do
  let (pk, _) ← S.fns n (S.others S.gen)
  let (msg, σ) ← B pk
  let (μ : BitVec n) ← ask (S := S.MsgSig n) (.digest msg)
  S.fns n (S.check pk (toBits μ) σ)

def lazyDigest : (q : MsgQ S) → List (Bits × BitVec n) → Prog S.All ((S.MsgSig n).R q × List (Bits × BitVec n))
  | .fn q, s => .query q fun y => pure (y, s)
  | .digest msg, s => match s.lookup msg with
    | some y => pure (y, s)
    | none => do let y ← bits n; pure (y, (msg, y) :: s)

/-- `H₀` is a further independent random oracle. -/
def probMsgROM (f : S.Others) (p : Prog (S.MsgSig n) Bool) : Rat :=
  S.probROM f do pure (← p.simulate (S.lazyDigest n) []).1

/-- A call at `(ι, μ, ctr)` is answered by `H(ι, H₀(μ), ctr)`. -/
def viaDigest : (q : S.All.Q) → Prog (S.MsgSig n) (S.All.R q)
  | .last ι μ ctr => .query (.digest μ) fun (y : BitVec n) => ask (S := S.MsgSig n) (.fn (.last ι (toBits y) ctr))
  | q => ask (S := S.MsgSig n) (.fn q)

def msgForger (B : S.PK → Prog S.All (Bits × S.Signature)) (pk : S.PK) : Prog (S.MsgSig n) (Bits × S.Signature) :=
  (B pk).lift (S.viaDigest n)

/-- On every path, the last hash is called at no more than `q` strings `μ` outside `seen`. -/
def Strings : Prog S.All α → (seen : List Bits) → (q : Nat) → Prop
  | .pure _, _, _ => True
  | .unif _ k, seen, q => ∀ i, Strings (k i) seen q
  | .query (.last _ μ _) k, seen, q =>
    if μ ∈ seen then ∀ y, Strings (k y) seen q else 1 ≤ q ∧ ∀ y, Strings (k y) (μ :: seen) (q - 1)
  | .query _ k, seen, q => ∀ y, Strings (k y) seen q

/-- The verifier reads `μ` only in its calls of the last hash. -/
def IgnoresString : Prop := ∀ pk μ μ' σ, S.verify pk μ σ = S.verify pk μ' σ

def MsgQ.isDigest {S : Scheme} : MsgQ S → Bool | .digest _ => true | _ => false
def MsgQ.calls {S : Scheme} (P : Query S → Bool) : MsgQ S → Bool | .fn q => P q | _ => false

end Scheme
open Faest Scheme

/-- The paper takes `n = 2λ`. -/
def StringsFromMessages : Prop :=
  ∀ (S : Scheme) (n : Nat) (f : S.Others), S.IgnoresString →
  ∀ (B : S.PK → Prog S.All (Bits × S.Signature)) (q : Nat), (∀ pk, S.Strings (B pk) [] q) →
    S.probROM f (S.nmaGame B) ≤ S.probMsgROM n f (S.nmaMsgGame n (S.msgForger n B)) + (q + 1) * q / 2 / 2 ^ n

/-- The forger on messages adds one call of `H₀` to each call of the last hash. A program with `q` calls of the last
hash calls it at no more than `q` strings. -/
def DigestCalls : Prop :=
  ∀ (S : Scheme) (n : Nat) (B : S.PK → Prog S.All (Bits × S.Signature)) (pk : S.PK) (q : Nat),
    ((B pk).AtMost Query.isLast q → (S.msgForger n B pk).AtMost MsgQ.isDigest q ∧ S.Strings (B pk) [] q) ∧
    ((B pk).AtMost Query.isHash q → (S.msgForger n B pk).AtMost (MsgQ.calls Query.isHash) q) ∧
    ∀ P, (B pk).AtMost (Query.otherIn P) q → (S.msgForger n B pk).AtMost (MsgQ.calls (Query.otherIn P)) q

end Selection
