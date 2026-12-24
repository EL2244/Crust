import Gyre.Async.Statement.Circuit.Runs
/-! # The signing circuit and its game over ideal shared arithmetic

This module defines the signing circuit of an attempt and the game that runs it over ideal shared arithmetic. The
circuit covers the steps from the fresh random values to the openings. It also defines the public verification and the
signature that an accepted attempt gives.

The mask m (code name `lam`) is uniform on [-288, 287], and the mask m' (code name `lam'`) is uniform on [-9, 8]. Each
mask is a value on [-4, 4], made from two trits, plus nine times a number made from bits. The claims hold for every
function H in place of the hash and for every function E in place of ExpandA. -/
open Gyre.Async.Arith Common Common.Coin
noncomputable section
namespace Gyre.Async.Circuit
open Classical Finset
open Standards.Fips204 (ML_DSA_65 Power2Round LowBits)
variable {Q α S : Type} {R : Q → Type} [AddCommGroup S] [Module Fq S] [One S]

/-- The probability that `p` outputs true when the hash is the function `H`. -/
def PrH (H : Bytes → Out) (p : Coin.P Bool) : ℝ := (Coin.law p (fun x => some (H x)) true).toReal
/-- A seed of 32 bytes, such as the public seed `rho`. -/
abbrev Seed := Fin 32 → Fin 256
/-- HighBits (Algorithm 37 of FIPS 204), computed as UseHint with no hint. -/
abbrev highBits (r : Fq) : ZMod 16 := Arith.useHint false r
def lowBits (r : Fq) : ℤ := LowBits (P := ML_DSA_65) r
/-- The low part t0 of Power2Round (Algorithm 35 of FIPS 204). Each coordinate of `t` is reduced centrally modulo 2^13 =
8192. -/
def low (t : Vec 6 Fq) : Vec 6 Fq := fun k => (Power2Round (t k)).2
theorem lowBits_fun : lowBits = fun r => let r0 := modpm r.val 523776; if r.val - r0 = q - 1 then r0 - 1 else r0 := by
  funext r; change (decompose r).2 = _; rw [decompose_form]; dsimp only; split <;> rfl
theorem low_fun : low = fun t k => ((modpm (t k).val 8192 : ℤ) : Fq) := by funext t k; rw [low, Standard.power2Round_eq]
theorem lowBits_form (r : Fq) : lowBits r = let r0 := modpm r.val 523776; if r.val - r0 = q - 1 then r0 - 1 else r0 :=
  congrFun lowBits_fun r
theorem low_form (t : Vec 6 Fq) (k) : low t k = (modpm (t k).val 8192 : ℤ) := congrFun₂ low_fun t k
/-- The number of coordinates in which the hint vector `h` is set. -/
def hints (h : Vec 6 Bool) : ℕ := #{k | h k}
/-- Verify_internal (Algorithm 8 of FIPS 204). It adds the bound of at most 55 set hints that sigDecode enforces. -/
def verify (rho : Seed) (A : Arith.Mat) (t : Vec 6 Fq) (f : Forgery) : Coin.P Bool := do
  pure ((← Arith.verify Coin.call rho A t f) && decide (hints f.h ≤ 55))
/-- This computes the challenge hash c~ and the challenge polynomial c from mu and w1. The value c~ is the first 48 bytes
of the hash of mu followed by the encoding of w1. The polynomial c is sampled in the ball from the hash of c~. -/
def challenge (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Coin.P (Bytes × (Fin 256 → Fq)) := do
  let ct := take 48 (← Coin.call (mu ++ w1Encode w1))
  pure (ct, Arith.sampleInBall (← Coin.call ct))
/-- The threshold (q - d) / 2^8 for an opened value `d`, with integer division. -/
def th (d : Fq) : ℕ := (q - d.val) / 2 ^ 8
def off (d : Fq) : ℤ := d.val + 2 ^ 8 * th d - q
def lift (d x : Fq) : ℤ := off d + (x - off d).val
/-- The products b_(2j + 10) b_(2j + 9) of neighbouring bits, for each j below the last argument. -/
def pairs (b : ℕ → Vec 6 S) : ℕ → Circ S (ℕ → Vec 6 S)
  | 0 => pure 0
  | j + 1 => do let m ← pairs b j; pure (Function.update m j (← product (b (2 * j + 10)) (b (2 * j + 9))))
/-- This applies the test `f` to the digit th_j and to h_j = 2 b_(2j + 10) + b_(2j + 9). The digit th_j is (th / 2^(2j +
1)) mod 4, with integer division. The result is a linear form in 1, the two bits and their product `m j`. -/
def digit (d : Vec 6 Fq) (b m : ℕ → Vec 6 S) (f : ℕ → ℕ → Prop) (j : ℕ) : Vec 6 S :=
  two (fun c => f (th (d c) / 2 ^ (2 * j + 1) % 4)) (b (2 * j + 10)) (b (2 * j + 9)) (m j)
/-- Steps 4 and 5 of an attempt after `d` opens. They use the values p_1 to p_3 of step 2 and run in 24 groups of products
that fit in seven rounds. The function outputs e. Each wrap j compares the bits b_8 to b_(2j + 10) of R with the low
bits of th, so wrap6 is [R ≥ 2^8 th]. The value s3 is the sign of (R mod 16) - u. -/
def rounding (d : Vec 6 Fq) (u r4 : Vec 6 S) (ub b : ℕ → Vec 6 S) : Circ S (Vec 6 S) := do
  let p1 ← differ (ub 1) (b 1); let p2 ← differ (ub 2) (b 2); let p3 ← differ (ub 3) (b 3)
  let m ← pairs b 7
  let g := digit d b m (· < ·)
  let e := digit d b m (· = ·)
  let wrap0 := g 0 + (← product (e 0) fun c => if th (d c) % 2 = 0 then 1 else b 8 c)
  let e4g3 ← product (e 4) (g 3); let e4e3 ← product (e 4) (e 3)
  let e6g5 ← product (e 6) (g 5); let e6e5 ← product (e 6) (e 5)
  let s1 := b 1 - ub 1 + (← product (1 - p1) (b 0 - ub 0))
  let wrap1 := g 1 + (← product (e 1) wrap0)
  let s2 := b 2 - ub 2 + (← product (1 - p2) s1)
  let wrap2 := g 2 + (← product (e 2) wrap1)
  let s3 := b 3 - ub 3 + (← product (1 - p3) s2)
  let wrap4 := g 4 + e4g3 + (← product e4e3 wrap2)
  let square ← product s3 s3
  let wrap6 := g 6 + e6g5 + (← product e6e5 wrap4)
  pure (u - r4 + wrap6 + 8 • (square + s3) + 16 • (← product (1 - square) (1 - wrap6)))
/-- Steps 1 to 5 of an attempt. The first call to `multiply` opens the squares behind the bits and the masked squares
behind the trits. The second call opens the masked factors of the tests on the slots, and the cubes. The circuit
builds the mask m (`lam`) on [-288, 287] and the mask m' (`lam'`) on [-9, 8]. It returns `none` if the attempt runs
out of its 3 spare bits, its 3 spare trits or its 14 spare slots. -/
def prepare (A : Arith.Mat) : Circ S (Option (Ready S)) := do
  let a ← fresh 80453; let t ← fresh 5635; let l ← fresh 5635
  let one ← multiply (Fin.append a t) (Fin.append a t) (Fin.append 0 l)
  let square (i : Fin 80453) : Fq := one (.castAdd _ i)
  let t2 (i : Fin 5635) : S := one (.natAdd _ i) • (1 : S) + l i
  let some place := passing 80450 (square · ≠ 0) | pure none
  let bit (i : ℕ) : S := (2 : Fq)⁻¹ • (1 + (root (nth square (place i)))⁻¹ • nth a (place i))
  let num (i len : ℕ) : S := ∑ j ∈ range len, 2 ^ j • bit (i + j)
  let ones (i len : ℕ) : S := ∑ j ∈ range len, bit (i + j)
  let g ← fresh 2830; let l' ← fresh 5660
  let two ← multiply (Fin.append (fun i : Fin 5660 => nth g (i / 2)) t) (Fin.append (fun i : Fin 5660 =>
    ones (23 * (i / 2) + 13) 10 + if i.val % 2 = 0 then const 296 else const 941781 + (const 13 - ones (23 * (i / 2)) 13)) t2)
    (Fin.append l' 0)
  let f (i : Fin 5660) : S := two (.castAdd _ i) • (1 : S) + l' i
  let cube (i : Fin 5635) : Fq := two (.natAdd _ i)
  let some third := passing 5632 (cube · ≠ 0) | pure none
  let trit (i : ℕ) : S := let s := nth cube (third i) ^ 1862315
    (1898495 : Fq)⁻¹ • (s⁻¹ • nth t (third i) - s⁻¹ ^ 2 • nth t2 (third i))
  let coef (c : ℕ) : S := 3 • trit (2 * c) + trit (2 * c + 1)
  let test ← multiply (n := 2830) (fun s => nth f (2 * s)) (fun s => nth f (2 * s + 1)) 0
  let some slot := passing 2816 (fun s => ¬ IsSquare (test s)) | pure none
  let y : Vec 5 S := fun c => num (23 * slot c + 3) 20 - const 523776
  let lam : Vec 5 S := fun c => coef c + 9 • num (65090 + 6 * c) 6 - const 284
  let lam' : Vec 6 S := fun c => coef (1280 + c) + 9 • bit (72770 + c) - const 5
  let ub (i : ℕ) : Vec 6 S := fun c => bit (74306 + 4 * c + i)
  let u : Vec 6 S := fun c => num (74306 + 4 * c) 4
  let b (i : ℕ) : Vec 6 S := fun c => bit (23 * slot (1280 + c) + i)
  let r (len : ℕ) : Vec 6 S := fun c => num (23 * slot (1280 + c)) len
  let x := 16 • (A.app (y - lam) + lam' + const 261880) + u
  let d ← reveal (x - r 23)
  pure (some ⟨fun c => num (23 * slot c) 23, lam, x, ← rounding d u (r 4) ub b, d⟩)
/-- The test of step 7 on the view (w1, psi, psi'). In an accepted attempt, v is LowBits(A z - c t) + m'. The last
condition counts the coordinates that take a hint for some value of m', and it requires at most 55 of them. -/
def accepts (t : Vec 6 Fq) (c : Fin 256 → Fq) (view : View) : Prop :=
  let v (k : Fin (6 * 256)) : ℤ := (((view.2.2 k).val + (view.1 k).val) / 16 : ℕ) - 261880
  let e (k : Fin (6 * 256)) : ℤ := (Arith.scale c (low t) k).valMinAbs
  (∀ i, 8 * 196 ≤ (view.2.1 i).val ∧ (view.2.1 i).val < q - 8 * 196) ∧ (∀ k, -261683 ≤ v k ∧ v k ≤ 261682) ∧
  #{k | 261888 < v k + 9 + e k ∨ v k - 8 + e k ≤ -261888} ≤ 55
/-- Steps 6 to 8 of an attempt, on mu. The circuit opens e, psi and psi'. It opens the mask m only if `accepts` holds, and
it always returns `none`. -/
def finish (A : Arith.Mat) (t : Vec 6 Fq) (s1 : Vec 5 S) (r : Ready S) (mu : Bytes) : Circ S (Option (Ready S)) := do
  let e ← reveal (pack 308 5 16 (r.e - 1))
  let w1 : Vec 6 (ZMod 16) := fun k => ((nth e (k / 5)).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1 - (r.d k).val
  let c := Arith.sampleInBall (← Coin.call (Op.hash (take 48 (← Coin.call (Op.hash (mu ++ w1Encode w1))))))
  let psi ← reveal (r.xi + 8 • Arith.scale c s1)
  let psi' ← reveal (r.x - 16 • Arith.scale c ((fun i => t i • (1 : S)) - A.app s1))
  if accepts t c (w1, psi, psi') then discard (reveal (pack 640 2 1024 (r.lam + const 288)))
  pure none
/-- The public part of step 8. It computes the signature from `d` and from the openings e, psi and the packed mask m of
steps 6 to 8. -/
def signature (A : Arith.Mat) (t d : Vec 6 Fq) (m mu : Bytes) (e psi lam : List Fq) : Coin.P Forgery := do
  let w1 : Vec 6 (ZMod 16) := fun k => ((e.getD (k / 5) 0).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1 - (d k).val
  let (ct, c) ← challenge mu w1
  let z : Vec 5 Fq := fun i =>
    ((psi.getD i 0).val / 8 : ℕ) - 523776 - (((lam.getD (i / 2) 0).val / 1024 ^ (i % 2 : ℕ) % 1024 : ℕ) - 288)
  let r := A.app z - Arith.scale c fun i => (Arith.high (t i) * 2 ^ 13 : Fq)
  pure ⟨m, ct, z, fun k => highBits (r k) ≠ w1 k⟩

/-- The state of the game: the attempts, the messages that they were given and the signatures that accepted attempts gave. -/
structure State where
  /-- The attempt at each index. -/
  (attempts : ℕ → Attempt)
  /-- The messages given to attempts, with the latest first. -/
  (msgs : List Bytes)
  /-- The signatures that accepted attempts gave, with the newest first. -/
  (made : List Forgery)
  /-- Becomes true once some finisher returns a true mark, and never resets. -/
  (dry : Bool)
/-- Advances attempt `i` by one step of its program, with calls to the hash. It returns the field elements that the step
outputs, together with the state that holds the updated attempt. -/
def State.step (s : State) (i : ℕ) : Coin.P (List Fq × State) :=
  (fun (v, c) => (v, { s with attempts := Function.update s.attempts i c })) <$> next Coin.call (s.attempts i)
/-- Describes how a prepared attempt goes on. It takes the number of earlier messages, the prepared attempt, its message
and mu. It returns the rest of the attempt, the signatures that the attempt gave, and a mark. -/
abbrev Finisher (Q : Type) (R : Q → Type) := ℕ → Ready Fq → Bytes → Bytes → Coin.Prog Q R (Attempt × List Forgery × Bool)
/-- Answers one call of the adversary. The map `up` carries a program that calls H into the program that runs the game. A
message to a prepared attempt derives mu from `tr` and the message, runs `fin`, and records the message and the
signatures. A message to any other attempt gets an empty reply. -/
def respond (up : ∀ {β : Type}, Coin.P β → Coin.Prog Q R β) (tr : Bytes) (fin : Finisher Q R) :
    (x : Call) → State → Coin.Prog Q R (x.Reply × State)
  | .hash x, s => (·, s) <$> up (Coin.call x)
  | .step i, s => up (s.step i)
  | .message i m, s => match s.attempts i with
    | .ret (some r) => do
      let (c, made, dry) ← fin s.msgs.length r m (take 64 (← up (Coin.call (tr ++ m))))
      up (State.step ⟨Function.update s.attempts i c, m :: s.msgs, made ++ s.made, s.dry || dry⟩ i)
    | _ => pure ([], s)
/-- Runs key generation on the matrix `A` for three steps. It returns the two openings that key generation makes before
`t`, first the masked squares and then the cubes. It also returns the pair (s1, t) when the run ends with one, and `none`
otherwise. -/
def setup (A : Arith.Mat) : Coin.P (List (List Fq) × Option (Vec 5 Fq × Vec 6 Fq)) := do
  let (squares, c) ← next Coin.call (keygen A); let (cubes, c) ← next Coin.call c; let (_, c) ← next Coin.call c
  pure ([squares, cubes], match c with | .ret key => key | _ => none)
/-- Runs the adversary on the public key `rho`, `A`, `t` and the openings `opened`. It derives `tr` from the encoded
public key, starts every attempt with `prepare A` and serves each call with `respond`. It returns the forgery and the
final state. -/
def play (up : ∀ {β : Type}, Coin.P β → Coin.Prog Q R β) (𝒜 : Attacker) (rho : Seed) (A : Arith.Mat) (t : Vec 6 Fq)
    (opened : List (List Fq)) (fin : Finisher Q R) : Coin.Prog Q R (Forgery × State) := do
  let tr := take 64 (← up (Coin.call (pkEncode rho t)))
  (𝒜 rho A t opened).serve (respond up tr fin) ⟨fun _ => prepare A, [], [], false⟩
/-- The signature of the attempt `c`, if the attempt is accepted. The game reads ahead in the attempt to compute it, and
no party sees this. So the signature counts as given even if the attempt stops before step 8. -/
def gives (A : Arith.Mat) (t d : Vec 6 Fq) (m mu : Bytes) (c : Attempt) : Coin.P (List Forgery) := do
  let (e, c) ← next Coin.call c; let (psi, c) ← next Coin.call c; let (_, c) ← next Coin.call c; let (lam, _) ← next Coin.call c
  if lam = [] then pure [] else (fun f => [f]) <$> signature A t d m mu e psi lam
/-- A winning condition: a probabilistic test of the forgery and the final state under a public key. -/
abbrev Win := Seed → Arith.Mat → Vec 6 Fq → Forgery × State → Coin.P Bool
/-- The adversary wins if Verify accepts its signature on a message that no attempt was given. -/
def wins : Win := fun rho A t (f, s) => do pure ((← verify rho A t f) && decide (f.msg ∉ s.msgs))
/-- The adversary wins if Verify accepts its signature and no accepted attempt gave that signature on its message. -/
def winsStrongly : Win := fun rho A t (f, s) => do pure ((← verify rho A t f) && decide (f ∉ s.made))

/-- Runs the game under a key with the distribution of FIPS 204, where the adversary sees no opening of key generation.
Each attempt finishes with `finish` on `s1`, and its mark is always false. -/
def keyed (win : Win) (E : Seed → Arith.Mat) (𝒜 : Attacker) : Coin.P Bool := do
  let rho ← Coin.unif Seed; let A := E rho
  let s1 ← Arith.box 5 (-4) 8; let s2 ← Arith.box 6 (-4) 8; let t := A.app s1 + s2
  win rho A t (← play id 𝒜 rho A t [] fun _ r m mu => do
    let c := finish A t s1 r mu
    pure (c, ← gives A t r.d m mu c, false))
/-- The openings of steps 6 to 8 for a view, as an `Attempt`. The openings end with the opening of the mask m (`lam`) if
the attempt is accepted. -/
def shown (d : Vec 6 Fq) (v : View) (lam : Option (Vec 5 Fq)) : Attempt := do
  discard (reveal (pack 308 5 16 fun k => ((v.1 k + (d k).val - 1).val : Fq)))
  discard (reveal v.2.1); discard (reveal v.2.2)
  lam.elim (pure ()) fun lam => discard (reveal (pack 640 2 1024 (lam + const 288)))
  pure none
/-- The adversary sends at most `N` messages, for every public key and every list of openings. -/
def Gives (𝒜 : Attacker) (N : ℕ) : Prop := ∀ rho A t v, (𝒜 rho A t v).Calls (· matches .message ..) N
/-- On a key from `keygen`, each prepared attempt that reaches its fourth opening gives a signature that Verify accepts
with probability 1, for every function H. The signature meets the limit on the hints. -/
def Signs : Prop := ∀ H rho A m s1 t r opened prepared e psi psi' lam,
  let mu := take 64 (H (take 64 (H (pkEncode rho t)) ++ m))
  Runs H (keygen A) opened (some (s1, t)) → Runs H (prepare A) prepared (some r) →
  Runs H (finish A t s1 r mu) [e, psi, psi', lam] none →
  PrH H (signature A t r.d m mu e psi lam >>= verify rho A t) = 1
end Gyre.Async.Circuit
