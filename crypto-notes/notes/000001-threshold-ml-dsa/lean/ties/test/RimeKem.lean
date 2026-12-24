/-! Keccak and ML-KEM-1024 (FIPS 202 and 203) for the test of rime, which takes ML-KEM from outside. -/
namespace RimeKem
abbrev Bytes := Array UInt8

def rot (x : UInt64) (n : Nat) : UInt64 := if n = 0 then x else x <<< n.toUInt64 ||| x >>> (64 - n).toUInt64
/-- The offsets of ρ, and the constants of ι. Lane (x, y) lies at x + 5 y. -/
def offsets : Array Nat := #[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
def constants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
  0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
  0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
def lanes (f : Nat → Nat → UInt64) : Array UInt64 := Array.ofFn fun i : Fin 25 => f (i.val % 5) (i.val / 5)
def round (a : Array UInt64) (constant : UInt64) : Array UInt64 :=
  let c := Array.ofFn fun x : Fin 5 => a[x.val]! ^^^ a[x.val + 5]! ^^^ a[x.val + 10]! ^^^ a[x.val + 15]! ^^^ a[x.val + 20]!
  let d := Array.ofFn fun x : Fin 5 => c[(x.val + 4) % 5]! ^^^ rot c[(x.val + 1) % 5]! 1
  let a := lanes fun x y => rot (a[x + 5 * y]! ^^^ d[x]!) offsets[x + 5 * y]! -- θ and ρ
  let a := lanes fun x y => a[(x + 3 * y) % 5 + 5 * x]! -- π
  let a := lanes fun x y => a[x + 5 * y]! ^^^ (~~~a[(x + 1) % 5 + 5 * y]! &&& a[(x + 2) % 5 + 5 * y]!) -- χ
  a.modify 0 (· ^^^ constant) -- ι
def keccak (a : Array UInt64) : Array UInt64 := constants.foldl round a
def sponge (rate : Nat) (pad : UInt8) (m : Bytes) (n : Nat) : Bytes := Id.run do
  let z := rate - m.size % rate
  let p := (m ++ (Array.replicate z 0).set! 0 pad).modify (m.size + z - 1) (· ||| 0x80)
  let mut a := Array.replicate 25 (0 : UInt64)
  for k in [:p.size / rate] do
    for i in [:rate] do a := a.modify (i / 8) (· ^^^ p[k * rate + i]!.toUInt64 <<< (8 * (i % 8)).toUInt64)
    a := keccak a
  let mut out := #[]
  for _ in [:n / rate + 1] do
    for i in [:rate] do out := out.push (a[i / 8]! >>> (8 * (i % 8)).toUInt64).toUInt8
    a := keccak a
  return out.extract 0 n
def sha256 (m : Bytes) := sponge 136 6 m 32 -- SHA3-256, the H of FIPS 203
def sha512 (m : Bytes) := sponge 72 6 m 64 -- SHA3-512, the G of FIPS 203
def shake128 := sponge 168 0x1f
def shake256 := sponge 136 0x1f

abbrev Poly := Array Nat
def q := 3329
def zeta (i : Nat) : Nat := 17 ^ ((List.range 7).foldl (fun s b => 2 * s + i / 2 ^ b % 2) 0) % q
def ntt (f : Poly) : Poly := Id.run do
  let mut f := f; let mut i := 1
  for l in [:7] do
    let len := 128 / 2 ^ l
    for s in [:128 / len] do
      for j in [2 * len * s:2 * len * s + len] do
        let t := zeta i * f[j + len]! % q
        f := (f.set! (j + len) ((f[j]! + q - t) % q)).modify j fun x => (x + t) % q
      i := i + 1
  return f
def intt (f : Poly) : Poly := Id.run do
  let mut f := f; let mut i := 127
  for l in [:7] do
    let len := 2 * 2 ^ l
    for s in [:128 / len] do
      for j in [2 * len * s:2 * len * s + len] do
        let t := f[j]!
        f := (f.set! j ((t + f[j + len]!) % q)).modify (j + len) fun x => zeta i * (x + q - t) % q
      i := i - 1
  return f.map (· * 3303 % q)
def times (f g : Poly) : Poly := Array.ofFn fun i : Fin 256 =>
  let k := i.val / 2 * 2; let c := (zeta (i.val / 2)) ^ 2 * 17 % q
  if i.val % 2 = 0 then (f[k]! * g[k]! + f[k + 1]! * g[k + 1]! % q * c) % q else (f[k]! * g[k + 1]! + f[k + 1]! * g[k]!) % q
def plus (f g : Poly) : Poly := f.zipWith (fun a b => (a + b) % q) g
def dot (u v : Array Poly) : Poly := (u.zipWith times v).foldl plus (Array.replicate 256 0)
def encode (d : Nat) (f : Poly) : Bytes := Array.ofFn fun j : Fin (32 * d) =>
  (List.range 8).foldl (fun s b => let p := 8 * j.val + b; s + (f[p / d]! / 2 ^ (p % d) % 2 * 2 ^ b).toUInt8) 0
def bit (b : Bytes) (p : Nat) : Nat := b[p / 8]!.toNat / 2 ^ (p % 8) % 2
def decode (d : Nat) (b : Bytes) (k : Nat) : Poly := Array.ofFn fun i : Fin 256 =>
  (List.range d).foldl (fun s t => s + bit b (256 * d * k + d * i.val + t) * 2 ^ t) 0
def compress (d : Nat) (f : Poly) : Poly := f.map fun x => (2 ^ (d + 1) * x + q) / (2 * q) % 2 ^ d
def decompress (d : Nat) (f : Poly) : Poly := f.map fun y => (2 * q * y + 2 ^ d) / 2 ^ (d + 1)
def entry (rho : Bytes) (i j : Nat) : Poly :=
  let s := shake128 ((rho.push j.toUInt8).push i.toUInt8) 1680
  ((Array.range 560).flatMap fun k => #[s[3 * k]!.toNat + 256 * (s[3 * k + 1]!.toNat % 16),
    s[3 * k + 1]!.toNat / 16 + 16 * s[3 * k + 2]!.toNat].filter (· < q)).extract 0 256
def noise (s : Bytes) (n : Nat) : Poly :=
  let b := shake256 (s.push n.toUInt8) 128
  Array.ofFn fun i : Fin 256 => (bit b (4 * i.val) + bit b (4 * i.val + 1) + q - bit b (4 * i.val + 2) - bit b (4 * i.val + 3)) % q
def four (f : Nat → α) : Array α := (Array.range 4).map f
/-- The encapsulation key and the secret vector of the seed d. -/
def keys (d : Bytes) : Bytes × Array Poly :=
  let g := sha512 (d.push 4); let rho := g.extract 0 32; let sigma := g.extract 32 64
  let s := four fun i => ntt (noise sigma i)
  ((four fun i => encode 12 (plus (dot (four (entry rho i)) s) (ntt (noise sigma (4 + i))))).flatten ++ rho, s)
def encrypt (ek m r : Bytes) : Bytes :=
  let rho := ek.extract 1536 1568; let y := four fun i => ntt (noise r i)
  let u := four fun i => plus (intt (dot (four (entry rho · i)) y)) (noise r (4 + i))
  let v := plus (plus (intt (dot (four (decode 12 ek)) y)) (noise r 8)) (decompress 1 (decode 1 m 0))
  (u.map fun f => encode 11 (compress 11 f)).flatten ++ encode 5 (compress 5 v)
def publicKey (dz : Bytes) : Bytes := (keys (dz.extract 0 32)).1
/-- The check of FIPS 203, and the test of kem-bytes that no block of 48 bytes of t is zero. -/
def valid (ek : Bytes) : Bool := ek.size = 1568 ∧ (four (decode 12 ek)).all (·.all (· < q)) ∧
  (Array.range 32).all fun k => (ek.extract (48 * k) (48 * k + 48)).any (· ≠ 0)
def encaps (ek m : Bytes) : Bytes × Bytes :=
  let g := sha512 (m ++ sha256 ek); (encrypt ek m (g.extract 32 64), g.extract 0 32)
def decaps (dz c : Bytes) : Bytes :=
  let (ek, s) := keys (dz.extract 0 32)
  let u := four fun i => ntt (decompress 11 (decode 11 c i))
  let w := (decompress 5 (decode 5 (c.extract 1408 1568) 0)).zipWith (fun a b => (a + q - b) % q) (intt (dot s u))
  let (c', key) := encaps ek (encode 1 (compress 1 w))
  if c' = c then key else shake256 (dz.extract 32 64 ++ c) 32
end RimeKem
