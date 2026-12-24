/-! SHA-512 (FIPS 180-4), for runs of translations that leave it outside. -/
namespace Sha512
/-- The 64 bits after the point of the k-th root of p. -/
def root (k p : Nat) : UInt64 :=
  ((List.range 70).foldr (fun i x => if (x + 2 ^ i) ^ k ≤ p * 2 ^ (64 * k) then x + 2 ^ i else x) 0).toUInt64
def primes : List Nat := (List.range' 2 408).filter fun n => (List.range' 2 (n - 2)).all (n % · ≠ 0)
def constants : Array UInt64 := (primes.map (root 3)).toArray
def start : Array UInt64 := ((primes.take 8).map (root 2)).toArray
def rotr (x n : UInt64) : UInt64 := x >>> n ||| x <<< (64 - n)
def block (m : ByteArray) (at₀ : Nat) (h : Array UInt64) : Array UInt64 := Id.run do
  let mut w : Array UInt64 := .emptyWithCapacity 80
  for t in [0:16] do w := w.push ((List.range 8).foldl (fun x i => x <<< 8 ||| (m.get! (at₀ + 8 * t + i)).toUInt64) 0)
  for t in [16:80] do
    let (x, y) := (w[t - 15]!, w[t - 2]!)
    w := w.push ((rotr y 19 ^^^ rotr y 61 ^^^ y >>> 6) + w[t - 7]! + (rotr x 1 ^^^ rotr x 8 ^^^ x >>> 7) + w[t - 16]!)
  let mut (a, b, c, d, e, f, g, k) := (h[0]!, h[1]!, h[2]!, h[3]!, h[4]!, h[5]!, h[6]!, h[7]!)
  for t in [0:80] do
    let t₁ := k + (rotr e 14 ^^^ rotr e 18 ^^^ rotr e 41) + (e &&& f ^^^ ~~~e &&& g) + constants[t]! + w[t]!
    let t₂ := (rotr a 28 ^^^ rotr a 34 ^^^ rotr a 39) + (a &&& b ^^^ a &&& c ^^^ b &&& c)
    (a, b, c, d, e, f, g, k) := (t₁ + t₂, a, b, c, d + t₁, e, f, g)
  return h.zipWith (· + ·) #[a, b, c, d, e, f, g, k]
def hash (m : List UInt8) : ByteArray :=
  let n := m.length
  let length := (List.range 16).reverse.map fun i => ((8 * n) >>> (8 * i)).toUInt8
  let m := (m ++ 0x80 :: List.replicate (127 - (n + 16) % 128) 0 ++ length).toByteArray
  let h := (List.range (m.size / 128)).foldl (fun h i => block m (128 * i) h) start
  ⟨.ofFn (n := 64) fun i => (h[i.val / 8]! >>> (56 - 8 * (i.val % 8)).toUInt64).toUInt8⟩
end Sha512
