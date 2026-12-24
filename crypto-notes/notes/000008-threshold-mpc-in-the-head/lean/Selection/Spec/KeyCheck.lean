import Selection.Spec.Threshold
/-!
# Key generation and presigning on the arithmetic black box (`prop:keycheck` of the paper)

The holders keep shares of the key `w`, of `ξ` and of the tag `ϑ`. Presigning uses the key that `t` holders input, if the
check passes. One check serves any number of sessions, which the adversary may choose after it has seen the result; this
covers one check for each session. The box also opens `a + p` for a fresh `p`, as the program for MQOM does.
-/
namespace Selection.Protocol
open Faest
open Faest.Prog hiding pure bind
open Faest.GF (sumOver)
variable (G : Protocol) {T : Sig}

structure Box where
  /-- the degree `r'` of the tag -/
  degree : Nat
  saltBits : Nat

variable (B : Box)

/-- `(w, ξ, ϑ)`, or a share of it. -/
abbrev Tagged := Vector G.K (G.S.r + 2)

/-- `ξ^r' + w_r ξ^r + … + w₁ ξ` -/
def tag (w : G.S.Key) (ξ : G.K) : G.K := ξ ^ B.degree + sumOver fun j : Fin G.S.r => w[j] * ξ ^ (j.val + 1)

def deal (w : G.S.Key) : Prog T (G.Party → G.Tagged) := do
  let ξ ← GF.random
  G.share (w ++ #v[ξ, G.tag B w ξ])

def keyOf (x : G.Tagged) : G.S.Key := .ofFn fun j => x[j.val]

def leak (sh : G.Party → G.Tagged) (i : G.Party) : Option G.Tagged := if i ∈ G.corrupt then some (sh i) else none

/-- What the box interpolates when the corrupt holders among `first` input their entries of `given`. -/
def input (sh : G.Party → G.Tagged) (first : List G.Party) (given : Vector G.Tagged G.n) : G.Tagged :=
  G.interpolate first fun i => if i ∈ G.corrupt then given[i] else sh i

inductive BoxCall (G : Protocol) where
  | check (first : List G.Party) (given : Vector G.Tagged G.n)
  /-- a session with the key of check number `b` -/
  | presign (b : Nat) (sid : Sid G) (given : Vector (Coins G) G.n)
  | fn (q : G.S.Query)
  | sign (msg : Bits)
  | round1 (sid : Sid G) (i : G.Party) (Q : G.Quorum) (msg : Bits) (known : G.Word)
  | round2 (sid : Sid G) (i : G.Party) (msg : Bits) (a : G.S.Hidden) (m : G.K)

inductive Opened (G : Protocol) (B : Box) where
  | refused
  | stopped (salt : BitVec B.saltBits)
  | ok (b : Blob G) (aPlusP : G.S.Hidden)

abbrev BoxApi : Sig := ⟨BoxCall G, fun
  | .check .. => Option G.K
  | .presign .. => Opened G B
  | .fn q => G.S.All.R q
  | .sign .. => G.S.Signature
  | .round1 .. => Option G.Word
  | .round2 .. => Option (List G.K)⟩

/-- For each check, the interpolated key if it passed. -/
abbrev BoxState := List (Option G.S.Key) × State G

/-- Only the owner, if there is one, reads `w`. -/
def boxOracles (pk : G.S.PK) (w : G.S.Key) (sh : G.Party → G.Tagged) :
    (q : BoxCall G) → G.BoxState → Prog G.PrfSig ((G.BoxApi B).R q × G.BoxState)
  | .check first given, (keys, s) =>
    if ¬ (first.Nodup ∧ first.length = G.t) then pure (none, keys, s) else do
    let x := G.input sh first given
    let ω ← GF.random
    let v := ω * (x[G.S.r + 1] + G.tag B (G.keyOf x) x[G.S.r])
    pure (some v, keys ++ [if v = 0 then some (G.keyOf x) else none], s)
  | .presign b sid given, (keys, s) =>
    match keys.getD b none with
    | none => do pure (.stopped (← bits _), keys, s)
    | some key => do
      let (blob, s) ← G.oracles pk key (.presign sid given) s
      match blob, s.sessions.lookup sid with
      | some blob, some ((_, a, _), _) => pure (.ok blob (plus a (← vec GF.random _)), keys, s)
      | _, _ => pure (.refused, keys, s)
  | .fn q, (keys, s) => do let r ← G.oracles pk w (.fn q) s; pure (r.1, keys, r.2)
  | .sign msg, (keys, s) => do let r ← G.oracles pk w (.sign msg) s; pure (r.1, keys, r.2)
  | .round1 sid i Q msg known, (keys, s) => do let r ← G.oracles pk w (.round1 sid i Q msg known) s; pure (r.1, keys, r.2)
  | .round2 sid i msg a m, (keys, s) => do let r ← G.oracles pk w (.round2 sid i msg a m) s; pure (r.1, keys, r.2)

/-- A forger gets the public key and the shares of the corrupt holders. -/
abbrev BoxForger := G.S.PK → (G.Party → Option G.Tagged) → Prog (G.BoxApi B) (Bits × G.S.Signature)

def boxPlay (A : G.BoxForger B) : Prog G.PrfSig G.Outcome := do
  let (pk, w) ← G.call (G.S.others G.S.gen)
  let sh ← G.deal B w
  let (out, _, s) ← (A pk (G.leak sh)).simulate (G.boxOracles B pk w sh) ([], {})
  pure (pk, out, s)

def boxGame (f : Prf G) (A : G.BoxForger B) : Prog G.S.All Bool := do G.wins (← G.withPrf f (G.boxPlay B A))

/-! ## The simulator of `prop:keycheck` -/

/-- `sh` is a sharing of zero. The state says which checks passed. -/
def boxSimulator (sh : G.Party → G.Tagged) : (q : BoxCall G) → List Bool → Prog G.Api ((G.BoxApi B).R q × List Bool)
  | .check first given, passed =>
    if ¬ (first.Nodup ∧ first.length = G.t) then pure (none, passed)
    else if G.input sh first given = G.interpolate first sh then pure (some 0, passed ++ [true])
    else do pure (some (← GF.random), passed ++ [false])
  | .presign b sid given, passed =>
    if ¬ passed.getD b false then do pure (.stopped (← bits _), passed) else
    .query (.presign sid given) fun
      | none => pure (.refused, passed)
      | some blob => do pure (.ok blob (← vec GF.random _), passed)
  | .fn q, passed => .query (.fn q) fun r => pure (r, passed)
  | .sign msg, passed => .query (.sign msg) fun r => pure (r, passed)
  | .round1 sid i Q msg known, passed => .query (.round1 sid i Q msg known) fun r => pure (r, passed)
  | .round2 sid i msg a m, passed => .query (.round2 sid i msg a m) fun r => pure (r, passed)

/-- A forger against the box, as a forger against the functionality. -/
def ofBox (A : G.BoxForger B) : G.Forger := fun pk => do
  let sh ← G.share zeros
  pure (← (A pk (G.leak sh)).simulate (G.boxSimulator B sh) []).1

variable {G}
def BoxCall.isCheck : BoxCall G → Bool | .check .. => true | _ => false

/-- The call of the functionality or of a signer that a call leads to, tested by `p`. -/
def BoxCall.leadsTo (p : Call G → Bool) : BoxCall G → Bool
  | .check .. => false
  | .presign _ sid given => p (.presign sid given)
  | .fn q => p (.fn q)
  | .sign msg => p (.sign msg)
  | .round1 sid i Q msg known => p (.round1 sid i Q msg known)
  | .round2 sid i msg a m => p (.round2 sid i msg a m)

end Selection.Protocol
