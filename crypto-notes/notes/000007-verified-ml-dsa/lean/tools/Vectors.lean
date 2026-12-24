import Fips.Sign
import Fips.KeccakFast
import Fips.Lanes
import Lang.Eval
/-! Runs test vectors through the definitions under the theorems. It reads lines in the form of note 000003 (vectors/README.md) and
prints one verdict for each. With the argument fast, for runs on changed definitions, ML-DSA calls KeccakFast, and the first wrong case ends
the run. A line dsa-odd lists answers that replace those of SHAKE (code/tests/oracles.py). -/
open MlDsa Skel

namespace Vectors
open Keccak

/-- Chunk j of a sponge, with one absorption for its 64 bytes. -/
def chunk (rate d : Nat) (M : Bytes) (j : Nat) : Array Nat :=
  let P := pad rate d M
  let b := 64 * j / rate
  let A := Nat.repeat f b (absorb rate (P.length / rate) (Array.replicate 25 0) P)
  let A' := if (64 * j + 63) / rate = b then A else f A
  Array.ofFn (n := 64) fun i => byte (if (64 * j + i) / rate = b then A else A') ((64 * j + i) % rate)

theorem chunk_eq {rate : Nat} (h : rate = 136 ∨ rate = 168) (d : Nat) (M : Bytes) (j : Nat) (i : Fin 64) :
    (chunk rate d M j).getD i 0 = sponge rate d M (64 * j + i) := by
  have hi := i.isLt
  simp only [chunk, sponge, Array.getD, Array.size_ofFn, hi, dite_true, Array.getInternal_eq_getElem, Array.getElem_ofFn]
  split
  · next e => rw [e]
  · next e =>
    have e' : (64 * j + i) / rate = 64 * j / rate + 1 := by rcases h with rfl | rfl <;> omega
    rw [if_neg (by rcases h with rfl | rfl <;> omega), e']; rfl

/-- The value of a program under Keccak, where the points that over lists have the listed answers. -/
def run {α : Type} (over : XQ → Option Chunk) : Orc α → Option α
  | .ret x => some x
  | .coin .. => none
  | .ask q k => match over q, q with
    | some y, _ => run over (k y)
    | none, (.shake128, M, j) => let a := chunk 168 0x1F M j; run over (k fun i => .ofNat 256 (a.getD i 0))
    | none, (.shake256, M, j) => let a := chunk 136 0x1F M j; run over (k fun i => .ofNat 256 (a.getD i 0))

theorem run_gives {α : Type} (over : XQ → Option Chunk) (T : Orc α) (v : α) (h : run over T = some v) :
    Gives (fun q => (over q).getD (keccakOracle q)) T v := by
  induction T with
  | ret x => exact (Option.some.inj h).symm
  | coin => cases h
  | ask q k ih =>
    unfold run at h
    split at h
    · next y e => simpa only [Gives, e, Option.getD_some] using ih _ h
    · next M j e =>
      simp only [chunk_eq (.inr rfl)] at h
      simp only [Gives, e, Option.getD_none, keccakOracle_eq] at ih ⊢; exact ih _ h
    · next M j e =>
      simp only [chunk_eq (.inl rfl)] at h
      simp only [Gives, e, Option.getD_none, keccakOracle_eq] at ih ⊢; exact ih _ h

def keccak {α : Type} (T : Orc α) : Option α := run (fun _ => none) T
theorem keccak_gives {α : Type} (T : Orc α) (v : α) (h : keccak T = some v) : Gives keccakOracle T v := run_gives _ T v h
/-- The same with KeccakFast, and none after n queries. -/
def quick {α : Type} (over : XQ → Option Chunk) : Orc α → Nat → Option α
  | .ret x, _ => some x
  | .ask q k, n + 1 => match over q with
    | some y => quick over (k y) n
    | none => let (y, _) := KeccakFast.Cache.ask {} q; quick over (k y) n
  | _, _ => none
/-- The stream a as the answer to all points with this input. -/
def answer (a : Array Nat) (q : XQ) : Chunk := fun i => .ofNat 256 (a.getD (64 * q.2.2 + i) 0)

def unhex (s : String) : Bytes :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let a := s.toList.toArray
  (List.range (a.size / 2)).map fun i => 16 * digit a[2 * i]! + digit a[2 * i + 1]!
/-- M' of Algorithms 2 and 3 for the form pure. -/
def formatted (form : String) (M ctx : Bytes) : Bytes := if form = "pure" then 0 :: ctx.length :: ctx ++ M else M
#guard formatted "pure" (unhex "0aff") [7] == [0, 1, 7, 10, 255]

/-- The kind of a line and its verdict; none if the line asks for a refusal that lies outside Algorithms 6 to 8. -/
def verdict (fast : Bool) (line : List String) : String × Option Bool :=
  let run {α : Type} (over : XQ → Option Chunk) (T : Orc α) := if fast then quick over T 8000 else run over T
  let keccak {α : Type} (T : Orc α) := run (fun _ => none) T
  -- Verification on a given μ: verify on the message 0, with μ as the answer to tr ‖ 0, its only query of 65 bytes.
  let verifyMu (pk μ σ : Bytes) := run (fun q => if q.2.1.length = 65 then some (answer μ.toArray q) else none) (Fips.verify pk [0] σ)
  match line with
  | ["dsa-keygen", _, ξ, pk, sk] => ("keygen", keccak (Fips.keyGen (unhex ξ)) == some (some (unhex pk, unhex sk)))
  | ["dsa-sign", _, ok, kind, key, pk, form, M, ctx, rnd, σ] => ("sign " ++ form, if ok = "0" then none else some <| Option.isSome do
      let sk ← if kind = "sk" then pure (unhex key) else do
        let r ← (keccak (Fips.keyGen (unhex key))).join
        guard (r.1 = unhex pk); pure r.2
      let T := if form = "mu" then Fips.signMu sk (unhex M) else Fips.sign sk (formatted form (unhex M) (unhex ctx))
      guard ((← (keccak (T (unhex rnd))).join) = unhex σ))
  | ["dsa-verify", _, ok, pk, form, M, ctx, σ] => (s!"verify {form} {ok}", if 255 < (unhex ctx).length then none else
      (if form = "mu" then verifyMu (unhex pk) (unhex M) (unhex σ)
        else keccak (Fips.verify (unhex pk) (formatted form (unhex M) (unhex ctx)) (unhex σ))) == some (some (ok == "1")))
  | "dsa-odd" :: _ :: entry :: pk :: M :: x :: coins :: y :: listed => ("odd " ++ entry,
      let listed := listed.filterMap fun l => if let [d, u, a] := l.splitOn ":" then some (d, unhex u, (unhex a).toArray) else none
      let over (q : XQ) := (listed.find? fun l => l.2.1 == q.2.1 && (l.1 == "shake128") == (q.1 == .shake128)).map (answer ·.2.2 q)
      let (pk, M, x, coins, y) := (unhex pk, unhex M, unhex x, unhex coins, if y = "-" then none else some (unhex y))
      (if entry = "keygen" then (run over (Fips.keyGen coins)).map (·.map fun k => k.1 ++ k.2)
        else if entry = "sign" then run over (Fips.sign x M coins)
        else if entry = "sign_mu" then run over (Fips.signMu x M coins)
        else (run over (Fips.verify pk M x)).map (·.map ([·.toNat]))) == some y)
  | ["shake", n, M, y] => ("shake" ++ n,
      (List.range (y.length / 2)).map (fun p =>
      (keccakOracle (if n = "128" then .shake128 else .shake256, unhex M, p / 64) (.ofNat 64 p)).val) == unhex y)
  | ["sha3", n, M, y] => ("sha3-" ++ n, (List.range (y.length / 2)).map (sponge (200 - n.toNat! / 4) 0x06 (unhex M)) == unhex y)
  | _ => ("line", some false)
end Vectors

def main (args : List String) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let l ← stdin.getLine
    if l.isEmpty then break
    let (kind, r) := Vectors.verdict (args == ["fast"]) (l.trimAscii.toString.splitOn " ")
    IO.println s!"{kind} {match r with | some true => "ok" | some false => "WRONG" | none => "outside"}"
    if r == some false && args == ["fast"] then IO.Process.exit 1
