import NistP.Small.Extra.Pinned
/-! # Edges of the further calls, evaluated -/
namespace NistP.Small.Extra.Pinned

/-- Each line is an input on which a variant of the specification would differ.  z is a root of b, t the x-coordinate of [2]G modulo n. -/
def edges (c : Params) (z t i : ℕ) : Bool :=
  let b := beBytes c.bytes
  let G := (b c.gx, b c.gy)
  let minus := (b c.gx, b (c.p - c.gy))
  let row (l : List ℕ) := l.flatMap b
  let ones := [1, 1, 1, 1, 1, 1, 1]
  let mul (d x y) := answer c 0 (b d) [] [] (b x) (b y) 6
  let check (x y) := answer c 0 [] [] [] (b x) (b y) 7
  let keys (l) := answer c 0 (row l) [] [] [] [] 8
  let sign (n d k h) := answer c n (row d) (row k) h [] [] 9
  let e (v : ℕ) := b (v * 2 ^ (8 * c.bytes - c.bits))
  let lift (l : List Bytes) := together (2 * c.bytes * l.length) (l.map (Api.decompress c))
  let odd := UInt8.ofNat (2 + c.gy % 2)
  match i with
  | 0 => mul 1 0 z == [0] :: shown (b 0 ++ b z) && mul (c.n - 1) c.gx c.gy == [0] :: shown (minus.1 ++ minus.2) && mul 0 0 z == refusal (2 * c.bytes) && mul (c.n + 1) 0 z == refusal (2 * c.bytes) && mul 1 c.p z == refusal (2 * c.bytes)
  | 1 => check 0 z == [[0]] && check c.p z == [[1]] && check 0 0 == [[1]] && check c.gx (c.gy + 1) == [[1]]
  | 2 => keys (ones ++ [c.n - 1]) == [0] :: shown (ones.flatMap (fun _ => G.1 ++ G.2) ++ (minus.1 ++ minus.2)) && keys (ones ++ [0]) == refusal (16 * c.bytes) && keys ((c.n + 1) :: ones) == refusal (16 * c.bytes)
  | 3 => sign 1 (1 :: ones) (1 :: ones) [0, 0, 0, 0, 0, 0, 0, 1] == [0] :: shown (ones.flatMap (fun _ => b (c.gx % c.n) ++ b (c.gx % c.n)) ++ (b (c.gx % c.n) ++ b (c.gx % c.n + 1)))
  | 4 => sign 0 (ones ++ [c.n]) (1 :: ones) [] == refusal (16 * c.bytes) && sign 0 (1 :: ones) (ones ++ [c.n + 1]) [] == refusal (16 * c.bytes)
  | 5 => (sign 65 (1 :: ones) (1 :: ones) (NistP.zeros 520)).head? == some [0] && sign 66 (1 :: ones) (1 :: ones) (NistP.zeros 528) == refusal (16 * c.bytes)
  | 6 => answer c 2 [] [] [] G.1 G.2 10 == [0] :: shown (G.1 ++ G.2 ++ Exec.encodeXY c (c.mul (2 ^ (3 * ((c.bits + 5) / 6))) c.g)) && answer c 3 [] [] [] (b 0) (b 0) 10 == refusal (6 * c.bytes)
  | 7 => accepts c 11 [G] (e t) (b t) (b t) && !accepts c 11 [G] (e t) (b (t + c.n)) (b t) && !accepts c 11 [minus] [1] (b 1) (b 1) && accepts c 11 [G, G] (e t) (b t) (b t) && !accepts c 11 [G, (b 0, b 0)] (e t) (b t) (b t)
  | 8 => accepts c 13 [G, G] [] (b 2) (b 1) && accepts c 13 [G, minus] [] (b 0) (b 1) && accepts c 13 [G, G] [] (b 1) (b 0) && !accepts c 13 [G, minus] [] (b c.n) (b 1) && !accepts c 13 [G, G] [] (b 1) (b c.n)
  | 9 => !accepts c 13 [G, G] [] (b 2) (b 2) && accepts c 13 [minus, G] [] (b (c.n - 1)) (b 2) && !accepts c 13 [G, minus] [] (b (c.n - 1)) (b 2) && !accepts c 13 [(b 0, b 0), G] [] (b 1) (b 0)
  | 10 => lift [] == [[0]] && lift [odd :: G.1, (5 - odd) :: G.1] == [0] :: shown (G.1 ++ G.2 ++ (minus.1 ++ minus.2)) && lift [odd :: G.1, 4 :: G.1] == refusal (4 * c.bytes) && lift [0 :: b 0] == refusal (2 * c.bytes)
  | _ => lift [2 :: b c.p] == refusal (2 * c.bytes)

def edges384 := edges params384 0xc306610fb0ae5a159cf45c06069f22a6c5eb3641c602d42dea2c4b4f75550793406d80d2b91ad54f9048bd487af1ade1
  0x8d999057ba3d2d969260045c55b97f089025959a6f434d651d207d19fb96e9e4fe0e86ebe0e64f85b96a9c75295df61
/-- STATUS: control: the edges on P-384. -/
theorem edges384_hold : ∀ i < 12, edges384 i = true := fun i h => by interval_cases i <;> decide +kernel

def edges521 := edges params521 0x12df13601594a883ef2d935e44bb90bf4d6619b74e52af7552f97769011c0719eb439cfab2a88d40fe59a2bed1f43557169a2d0a2ccd280c607b92bbf51ffe0b078
  0x433c219024277e7e682fcb288148c282747403279b1ccc06352c6e5505d769be97b3b204da6ef55507aa104a3a35c5af41cf2fa364d60fd967f43e3933ba6d783d
/-- STATUS: control: the edges on P-521. -/
theorem edges521_hold : ∀ i < 12, edges521 i = true := fun i h => by interval_cases i <;> decide +kernel

end NistP.Small.Extra.Pinned
