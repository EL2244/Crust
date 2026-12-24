import BlakeMatrices.Spec
/-! The gate tables of one NL block, all four planes at once. z = words in the block circuit's numbering (122..165 plane-0 wires, 166.. IO); U l = the table of layer l - 1. -/
namespace BlockPlanes
open BlakeCompression Bits
variable (z : Nat → BitVec 64) (U : Nat → Nat → Bool)
def PP (q n : Nat) : Nat := 7 - n / 2 + 8 * (n % 2) + 16 * q
def bt (w b : Nat) : Bool := (z w).getLsbD b
/-- G number n = 4 hr + g; adder a < 6 or b (a = 6); nibble j -/
def pos (n a j : Nat) : Nat := PP (n % 4 / 2 + 2 * a + 16 * (n / 4)) (8 * (n % 2) + j)
def K0 (n a j : Nat) : Bool := bt z (122 + 3 * (n / 4) + pos (n % 4) a j / 64) (pos (n % 4) a j % 64)
def w0 (n a j : Nat) : Bool := if a < 6 then j != 0 && K0 z n a j else if j < 6 then K0 z n j 0 else bt z (164 + n % 4 / 2) (32 * (n % 2) + 2 * (n / 4) + j - 6)
def wire (n a i : Nat) : Bool := if i % 4 = 0 then w0 z n a (i / 4) else U (i % 4) (pos n a (i / 4))
def wd (n a : Nat) : W := (BitVec.ofBoolListLE ((List.range 32).map (wire z U n a))).cast (by simp)
structure Step where
  (p r : List W)
  x : W
  next : List W
def step (s : List W) (a b c d : Nat) (m₀ m₁ : W) (k : Nat → W) : Step :=
  let s1 := s.set a (rd s a ^^^ rd s b ^^^ k 0 ^^^ m₀ ^^^ k 1)
  let s2 := s1.set d ((rd s1 d ^^^ rd s1 a).rotateRight 16)
  let s3 := s2.set c (rd s2 c ^^^ rd s2 d ^^^ k 2)
  let s4 := s3.set b ((rd s3 b ^^^ rd s3 c).rotateRight 12)
  let s5 := s4.set a (rd s4 a ^^^ rd s4 b ^^^ k 3 ^^^ m₁ ^^^ k 4)
  let s6 := s5.set d ((rd s5 d ^^^ rd s5 a).rotateRight 8)
  let s7 := s6.set c (rd s6 c ^^^ rd s6 d ^^^ k 5)
  ⟨[rd s a, rd s a ^^^ rd s b ^^^ k 0, rd s2 c, rd s4 a, rd s4 a ^^^ rd s4 b ^^^ k 3, rd s6 c], [rd s b, m₀, rd s2 d, rd s4 b, m₁, rd s6 d], rd s7 b ^^^ rd s7 c, s7.set b (k 6)⟩
def msg : Nat → List W
  | 0 => halves z 336 16
  | r + 1 => permute (msg r)
def ix (n t : Nat) : Nat := 4 * t + (n + n % 8 / 4 * t) % 4
def stp (n : Nat) (s : List W) : Step := step s (ix n 0) (ix n 1) (ix n 2) (ix n 3) (rd (msg z (n / 8)) (2 * (n % 8))) (rd (msg z (n / 8)) (2 * (n % 8) + 1)) (wd z U n)
def st : Nat → List W
  | 0 => halves z 352 8 ++ (IV.take 4).map (fun c => if bt z 167 56 then c else 0#32) ++ [half z 332, half z 333, half z 334 &&& 0xff#32, half z 335 &&& 0xff#32]
  | n + 1 => (stp z U n (st n)).next
abbrev ABC := Bool × Bool × Bool
def ABC.T (t : ABC) : Bool := (t.1 && t.2.1) ^^ t.2.2
/-- forms at layer i % 4, position pos n a (i / 4) -/
def gate (h : Step) (n a i : Nat) : ABC := let k := wire z U n a i; let c := i % 4 == 3 && w0 z n a ((i / 4 + 1) % 8)
  if a = 6 then (false, false, h.x.getLsbD ((i + 8) % 32) ^^ c) else if i = 31 then (false, false, false) else ((rd h.p a).getLsbD i ^^ k, (rd h.r a).getLsbD i ^^ k, k ^^ c)
/-- forms at layer b % 4, position PP (224 + c) (b / 4); v = the last state -/
def chk (v : List W) (c b : Nat) : ABC := let o := fun i => (rd v (i + 2 * (c % 4) + b / 32)).getLsbD (b % 32)
  if c < 12 then (bt z 167 (57 + c / 2), bt z (180 + c % 4) b ^^ bt z (if c < 4 then 176 + c else 164 + c) b, false)
  else if c < 16 then (bt z 167 63, bt z (180 + c % 4) b ^^ bt z (176 + c % 4) b ^^ o 8, false)
  else if c = 16 then (bt z 188 b ^^ bt z 190 b, bt z 189 b ^^ bt z 190 b, bt z 190 b ^^ if b < 63 then bt z 190 (b + 1) else bt z 191 0)
  else if c = 17 then (bt z 188 b, bt z 189 b, bt z 192 b)
  else if c = 18 then (false, false, if b = 0 then false else if b = 1 then bt z 190 0 ^^ bt z 191 1 else bt z 191 b)
  else if c = 19 then (false, false, false) else (false, false, bt z (184 + c % 4) b ^^ (o 0 ^^ o 8))
/-- each layer feeds the next, the top layer vanishes, check positions vanish in every layer -/
def Rows : Prop := (∀ n < 56, ∀ a < 7, ∀ i < 32, (gate z U (stp z U n (st z U n)) n a i).T = (i % 4 != 3 && U (i % 4 + 1) (pos n a (i / 4)))) ∧ ∀ c < 24, ∀ b < 64, (chk z (st z U 56) c b).T = false
end BlockPlanes
