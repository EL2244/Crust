import Fips204.Run.Stream
/-! # Runs the definitions of Fips204 on a file of test cases

The format is that of code/common/mldsa/vectors/README.md. For each case the program prints its kind, set, name and one of
pass, fail, bound (a loop passed the least bound of Appendix C) and unread. A signature that Sign gives under a key from a
seed must also pass Verify. With the arguments FILE K N it runs the cases whose number is K modulo N. -/
open Fips204 Fips204.Run

/-- The sponge with the states of the last input kept between calls. Kept.read_ok shows that a read gives the byte of
Keccak.sponge. The cache itself is a mutable cell, which no theorem covers. -/
unsafe def cached (r : ℕ) (d : Fin 256) (cell : IO.Ref (Option (Bytes × Kept))) (M : Bytes) (i : ℕ) : Fin 256 := unsafeBaseIO do
  let k := match ← cell.swap none with
    | some (M', k) => if ptrAddrUnsafe M' == ptrAddrUnsafe M || M' == M then k else .start r d M
    | none => .start r d M
  let (y, k) := k.read r i
  cell.set (some (M, k))
  return y

def digit (c : Char) : ℕ := if c.isDigit then c.toNat - 48 else c.toNat - 87
def hex (s : String) : Bytes :=
  let rec go : List Char → Bytes → Bytes
    | a :: b :: t, acc => go t (.ofNat 256 (16 * digit a + digit b) :: acc)
    | _, acc => acc.reverse
  go s.toList []

/-- The hashes, with SHA3-256 for outputs that a case gives by their digest, and the named values read so far. -/
structure Ctx where
  (X : Xof) (sum : Bytes → Bytes) (keys : List (String × Bytes))

def Ctx.bytes (c : Ctx) (s : String) : Bytes :=
  if s.startsWith "@" then (c.keys.lookup (s.drop 1).toString).getD [] else hex s
def Ctx.rnd (c : Ctx) (s : String) : Bytes := if s == "-" then .replicate 32 0 else c.bytes s
def Ctx.meets (c : Ctx) (want : String) (y : Bytes) : Bool :=
  want == "*" || if want.startsWith "#" then c.sum y == hex (want.drop 1).toString else y == c.bytes want
def word : Option Bool → String | none => "bound" | some true => "pass" | some false => "fail"

/-- A case of signing. check is the verifier that must accept the signature when the public key is known. -/
def Ctx.signs (c : Ctx) (p : Params) (sk want : String) (sign : Bytes → Option (Option Bytes))
    (check : Bytes → Bytes → Option Bool) : Option Bool := do
  let (pk, sk) ← if sk.startsWith "s:" then (fun k => (some k.1, k.2)) <$> keyGen p c.X .least (c.bytes (sk.drop 2).toString)
    else some (none, c.bytes sk)
  match ← sign sk with
  | none => return want == "!"
  | some s => return want != "!" && c.meets want s && (← pk.elim (some true) (check · s))

def Ctx.run (c : Ctx) (p : Params) (kind : String) (f : List String) : String :=
  let (X, b, y) := (c.X, Bound.least, c.bytes)
  let yes (r : Option (Option Bool)) := r.map (· == some true)
  let verdict (r : Option Bool) (v : String) := word (r.map (· == (v == "1")))
  match kind, f with
  | "keygen", [seed, pk, sk] => word ((keyGen p X b (y seed)).map fun k => c.meets pk k.1 && c.meets sk k.2 && k.2.length == p.skLen)
  | "sign", [sk, ctx, m, rnd, s] =>
    word (c.signs p sk s (sign p X b · (y m) (y ctx) (c.rnd rnd)) fun pk s => yes (verify p X b pk (y m) s (y ctx)))
  | "hashsign", [sk, ctx, n, ph, rnd, s] =>
    let oid := hashOid ((y n).headD 0)
    word (c.signs p sk s (hashSign p X b · (y ctx) oid (y ph) (c.rnd rnd)) fun pk s => yes (hashVerify p X b pk s (y ctx) oid (y ph)))
  | "signint", [sk, m, rnd, s] =>
    word (c.signs p sk s (some <$> signInternal p X b · (y m) (c.rnd rnd)) fun pk s => verifyInternal p X b pk (y m) s)
  | "signmu", [sk, mu, rnd, s] =>
    word (c.signs p sk s (some <$> signMu p X b · (y mu) (c.rnd rnd)) fun pk s => verifyMu p X b pk (y mu) s)
  | "verify", [pk, ctx, m, s, v] => verdict (yes (verify p X b (y pk) (y m) (y s) (y ctx))) v
  | "hashverify", [pk, ctx, n, ph, s, v] => verdict (yes (hashVerify p X b (y pk) (y s) (y ctx) (hashOid ((y n).headD 0)) (y ph))) v
  | "verifyint", [pk, m, s, v] => verdict (verifyInternal p X b (y pk) (y m) (y s)) v
  | "verifymu", [pk, mu, s, v] => verdict (verifyMu p X b (y pk) (y mu) (y s)) v
  | _, _ => "unread"

/-- The first and the last byte of each block are also read from the definition with no cache. -/
def Ctx.stream (c : Ctx) (fast slow : ℕ → Fin 256) (r n : ℕ) (want : String) : String :=
  word (some (c.meets want ((List.range n).map fast) && [0, r - 1, r, n - 1].all fun i => fast i == slow i))

unsafe def main (args : List String) : IO Unit := do
  let new : IO (IO.Ref (Option (Bytes × Kept))) := IO.mkRef none
  let X : Xof := ⟨cached 136 0x1F (← new), cached 168 0x1F (← new)⟩
  let (sum, custom) := (cached 136 0x06 (← new), cached 136 0x04 (← new))
  let mut c : Ctx := ⟨X, fun y => (List.range 32).map (sum y), []⟩
  let (k, n) := ((args.getD 1 "0").toNat!, (args.getD 2 "1").toNat!)
  let mut count := 0
  for l in ← IO.FS.lines (args.headD "") do
    match l.splitOn " " with
    | ["key", name, v] => c := { c with keys := (name, hex v) :: c.keys }
    | kind :: set :: name :: f =>
      if kind.startsWith "#" then continue
      count := count + 1
      if count % n != k then continue
      let r := match kind, set, f with
        | "sha3", _, [m, d] => word (some (Keccak.sha3 set.toNat! (hex m) == hex d))
        | "shake", "128", [m, len, d] => c.stream (X.G (hex m)) (real.G (hex m)) 168 len.toNat! d
        | "shake", "256", [m, len, d] => c.stream (X.H (hex m)) (real.H (hex m)) 136 len.toNat! d
        | "cshake", "256", [s, m, len, d] =>
          let (s, m) := (hex s, hex m)
          let y := Keccak.bytepad (Keccak.encodeString [] ++ Keccak.encodeString s) 136 ++ m
          if s ≠ [] ∧ Keccak.sponge 136 0x04 y 136 ≠ custom y 136 ∨ Keccak.encodeString s ≠ Keccak.leftEncode (8 * s.length) ++ s then "fail" else
          c.stream (if s = [] then X.H m else custom y) (Keccak.cshake256 s m) 136 len.toNat! d
        | "turbo", _, [d, m, y] =>
          let (t, y) := (if set == "128" then Keccak.turboShake128 else Keccak.turboShake256, hex y)
          let (d, r) := ((hex d).headD 0, if set == "128" then 168 else 136)
          word (some ((List.range y.length).map (t d (hex m)) == y && Keccak.spongeP r 12 d (hex m) 0 == y.headD 0))
        | "kmacxof", "256", [key, m, s, y] =>
          let x := Keccak.bytepad (Keccak.encodeString (hex key)) 136 ++ hex m ++ Keccak.rightEncode 0
          word (some ((List.range (hex y).length).map (Keccak.kmacXof256 (hex key) (hex m) (hex s)) == hex y &&
            Keccak.cshake256N [0x4B, 0x4D, 0x41, 0x43] (hex s) x 0 == (hex y).headD 0))
        | _, "44", _ => c.run ml44 kind f
        | _, "65", _ => c.run ml65 kind f
        | _, "87", _ => c.run ml87 kind f
        | _, _, _ => "unread"
      IO.println s!"{kind} {set} {name} {r}"
      (← IO.getStdout).flush
    | _ => pure ()
