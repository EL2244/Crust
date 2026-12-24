import Common.Coin
import Common.MLDSA
/-! # The unfiltered circuit over ideal shared arithmetic: the game and the claim

This is not the circuit of the current design. It has masks on 32 and 128 values ([-16, 15] and
[-64, 63]), the offset 253,696, cells of 2^18 and no count of hints. This folder gives the no-message bound for an
unfiltered circuit, and a copy of its base (shared arithmetic, key generation, the verifier) serves `Gyre.Async`. Algorithm
numbers are those of FIPS 204.

*Ideal here:* shared values are held whole and only openings are shown, so no party, threshold or corrupt set appears.
The hash H is a classical random oracle that the reductions program, and the seed and the matrix are uniform and
independent. Running time is not modeled; each reduction is written out and runs the adversary once.

What a reader should know of this claim:
- `Gyre.Circuit` and `Gyre.Band.Circuit` hold the present circuits, and no engine theorem is stated for this one.
- The adversary cannot have an unused tape disclosed.
- All of t is public.
- A message is the formatted M' of FIPS 204. N counts attempts that get a message, and a message is exempt once an attempt gets it, also
if that attempt is rejected or left.
- The test counts no hints. About 99% of accepted attempts stay within the limit of 55 and give a FIPS 204 signature,
by a simulation outside Lean. Nearly all of them lie outside the set that a stock signer gives.
- The mask terms are MLWE at the widths 32 and 128, which are not multiples of the key's width 9 (rung 3). There are
2N of them, a loss of 41 bits at N = 2^40.
- The reductions program H and the adversary calls it classically, so no quantum claim follows.
- The verifier and the problems are written out here. For a fixed hash the verifier is that of `Common`
(`verify_common`), and no theorem ties the problems to `Common`. `stmsis` calls H twice.
The step to the form with one call costs about (qH + 2N + 6)^2 / 2^384 more, which the bound does not show. -/
open Common Common.Coin
noncomputable section
namespace Gyre.Unfiltered
open Classical Finset
open Standards.Fips204 (ML_DSA_65 Power2Round UseHint)
/-- A 6 by 5 matrix of ring elements, each given by its 256 coefficients in F_q. -/
abbrev Mat := Fin 6 → Fin 5 → Fin 256 → Fq

variable {Q Q' α β σ S : Type} {n : ℕ} [AddCommGroup S] [Module Fq S] [One S]

/-- Coefficient k of the product of a with element j of v, in F_q[X]/(X^256 + 1). -/
def ringMul (a : Fin 256 → Fq) (v : Vec n S) (j : Fin n) (k : Fin 256) : S :=
  ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) • v (finProdFinEquiv (j, e))
/-- Applies the matrix A to a vector of 5 ring elements, giving 6 ring elements. -/
def Mat.app (A : Mat) (v : Vec 5 S) : Vec 6 S := fun c => ∑ j, ringMul (A c.divNat j) v j c.modNat
/-- Multiplies each ring element of v by the ring element c. -/
def scale (c : Fin 256 → Fq) (v : Vec n S) : Vec n S := fun i => ringMul c v i.divNat i.modNat
/-- The infinity norm: the largest absolute value of a coefficient, with each coefficient taken in its centered
representative. -/
def infNorm (v : Fin n → Fq) : ℕ := univ.sup fun i => (v i).valMinAbs.natAbs
/-- The high part t1 of Power2Round (Algorithm 35 of FIPS 204), with d = 13. -/
def high (t : Fq) : ℕ := (Power2Round t).1.toNat
/-- UseHint (Algorithm 40 of FIPS 204) at ML-DSA-65. -/
def useHint (h : Bool) (r : Fq) : ZMod 16 := UseHint (P := ML_DSA_65) h r
/-- pkEncode (Algorithm 22 of FIPS 204) on rho and the high parts of t. -/
def pkEncode (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) : Bytes := Standard.pkEncode ML_DSA_65 rho (Common.high t)
theorem high_fun : high = fun t => ((t.val - modpm t.val 8192) / 8192).toNat := by
  funext t; rw [high, Standard.power2Round_eq]
theorem useHint_fun : useHint = fun (h : Bool) r => let r0 := modpm r.val 523776
    let d : ℤ × ℤ := if r.val - r0 = q - 1 then (0, r0 - 1) else ((r.val - r0) / 523776, r0)
    if h then (if 0 < d.2 then (d.1 : ZMod 16) + 1 else d.1 - 1) else d.1 :=
  funext₂ fun h r => (Common.useHint_form h r).trans (by rw [decompose_form])
theorem pkEncode_fun : pkEncode = fun rho t => List.ofFn rho ++ bitPack 10 fun i => high (t i) := by
  funext rho t
  refine (PK.encode_form ⟨rho, 0, Common.high t⟩).trans (congrArg (List.ofFn rho ++ bitPack 10 ·) (funext fun i => ?_))
  have := (Standards.Fips204.Power2Round_range (t i)).1
  exact Nat.mod_eq_of_lt (show (Power2Round (t i)).1.toNat < 1024 by omega)
theorem high_form (t : Fq) : high t = ((t.val - modpm t.val 8192) / 8192).toNat := congrFun high_fun t
theorem useHint_form (h : Bool) (r : Fq) : useHint h r = let r0 := modpm r.val 523776
    let d : ℤ × ℤ := if r.val - r0 = q - 1 then (0, r0 - 1) else ((r.val - r0) / 523776, r0)
    if h then (if 0 < d.2 then (d.1 : ZMod 16) + 1 else d.1 - 1) else d.1 := congrFun₂ useHint_fun h r
theorem pkEncode_form (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) :
    pkEncode rho t = List.ofFn rho ++ bitPack 10 fun i => high (t i) := congrFun₂ pkEncode_fun rho t
/-- SampleInBall (Algorithm 29 of FIPS 204) on the hash's answer, with tau = 49, so the loop starts at i = 207. The first
8 bytes give the signs, and the fold's state holds c and i. -/
def sampleInBall (o : Out) : Fin 256 → Fq := fun k => ((List.ofFn o).drop 8 |>.foldl (fun (c, i) j =>
  if i < 256 ∧ j.val ≤ i then (Function.update (Function.update c i (c j)) j
    (if (o (.ofNat _ ((i - 207) / 8))).val.testBit ((i - 207) % 8) then -1 else 1), i + 1) else (c, i))
  (fun _ : ℕ => (0 : ℤ), 207)).1 k
/-- A formatted message M' of whole bytes, with a decoded signature (c~, z, h). -/
structure Forgery where
  /-- The formatted message M' and the hash c~. -/
  (msg ct : Bytes)
  /-- The response vector z. -/
  (z : Vec 5 Fq)
  /-- The hint bits h. -/
  (h : Vec 6 Bool)
/-- Lines 6 to 10 of Verify_internal (Algorithm 8 of FIPS 204), which give mu and w1'. The argument H answers the hash
calls. -/
def recompute (H : Bytes → Coin.P Out) (rho : Fin 32 → Fin 256) (A : Mat) (t : Vec 6 Fq) (f : Forgery) :
    Coin.P (Bytes × Vec 6 (ZMod 16)) := do
  let tr ← H (pkEncode rho t)
  let mu ← H (take 64 tr ++ f.msg)
  let c := sampleInBall (← H f.ct)
  pure (take 64 mu, fun k => useHint (f.h k) ((A.app f.z - scale c fun i => (high (t i) * 2 ^ 13 : Fq)) k))
/-- Verify_internal of FIPS 204. It accepts when the norm of z is below 524,288 - 196 and c~ equals the first 48 bytes of
the hash of mu and w1Encode(w1'). It leaves out sigDecode's limit on the hints, which only helps a forger. -/
def verify (H : Bytes → Coin.P Out) (rho : Fin 32 → Fin 256) (A : Mat) (t : Vec 6 Fq) (f : Forgery) : Coin.P Bool := do
  let (mu, w1) ← recompute H rho A t f
  pure (decide (infNorm f.z < 524288 - 196 ∧ f.ct = take 48 (← H (mu ++ w1Encode w1))))

/-- A vector with coefficients uniform on [lo, lo + w]. -/
def box (n : ℕ) (lo : ℤ) (w : ℕ) : Coin.P (Vec n Fq) :=
  (fun v i => ((lo + (v i).val : ℤ) : Fq)) <$> Coin.unif (Vec n (Fin (w + 1)))
/-- The advantage of D against decision MLWE on a 6 by 5 matrix, with the secret drawn by s and the error drawn by e. -/
def mlwe (s : Coin.P (Vec 5 Fq)) (e : Coin.P (Vec 6 Fq)) (D : Mat → Vec 6 Fq → Coin.P Bool) : ℝ :=
  |Coin.Pr (do let A ← Coin.unif Mat; D A (A.app (← s) + (← e))) - Coin.Pr (do D (← Coin.unif Mat) (← Coin.unif (Vec 6 Fq)))|
/-- The success of B against a form of SelfTargetMSIS with the hash of FIPS 204. Given uniform A and t, B must find 64
bytes mu, together with w1 and z. Both z and 2 gamma2 w1 - (A z - c t) must have norm at most 724,481, where c =
SampleInBall(H(mu, w1Encode(w1))). This norm is the zeta of Kiltz, Lyubashevsky and Schaffner (Eurocrypt 2018) for
ML-DSA-65. -/
def stmsis (B : Mat → Vec 6 Fq → Coin.P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq)) : ℝ := Coin.Pr do
  let A ← Coin.unif Mat; let t ← Coin.unif (Vec 6 Fq); let (mu, w1, z) ← B A t
  let c := sampleInBall (← Coin.call (take 48 (← Coin.call (mu ++ w1Encode w1))))
  pure (decide (mu.length = 64 ∧ infNorm z ≤ 724481 ∧
    infNorm ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c t)) ≤ 724481))

/-- The operations of the ideal shared arithmetic on values of type S. -/
inductive Op (S : Type)
  /-- Draws n fresh uniform shared values. -/
  | fresh (n : ℕ)
  /-- Opens the n shared values v. -/
  | reveal (n : ℕ) (v : Fin n → S)
  /-- Opens x y - l for n triples of shared values. -/
  | multiply (n : ℕ) (x y l : Fin n → S)
  /-- Calls the hash H on the bytes x. -/
  | hash (x : Bytes)
/-- The answer each operation gets. `fresh` gets shared values, `reveal` and `multiply` get opened field values, and
`hash` gets a hash answer. -/
abbrev Op.Reply : Op S → Type
  | fresh n => Fin n → S | reveal n _ => Fin n → Fq | multiply n .. => Fin n → Fq | hash _ => Out
/-- A circuit: a program whose calls are operations of the ideal arithmetic on values of type S. -/
abbrev Circ (S : Type) := Coin.Prog (Op S) Op.Reply
/-- What a prepared attempt keeps for its message. -/
structure Ready (S : Type) where
  /-- The wide nonce xi and the mask m on z. The others are x, the digits E and the opened D. -/
  (xi lam : Vec 5 S) (x e : Vec 6 S) (d : Vec 6 Fq)
/-- Draws n fresh shared values. -/
def fresh (n : ℕ) : Circ S (Fin n → S) := Coin.call (Op.fresh n)
/-- Opens the shared values v. -/
def reveal (v : Fin n → S) : Circ S (Fin n → Fq) := Coin.call (Op.reveal n v)
/-- Opens x y - l. -/
def multiply (x y l : Fin n → S) : Circ S (Fin n → Fq) := Coin.call (Op.multiply n x y l)
/-- The shared product of x and y. It draws a fresh l, opens x y - l, and adds the opened value back to l. -/
def product (x y : Fin n → S) : Circ S (Fin n → S) := do
  let l ← fresh n
  let g ← multiply x y l
  pure fun i => g i • (1 : S) + l i
/-- The integer m as an element of T. -/
def const {T : Type} [AddCommGroup T] [One T] (m : ℤ) : T := m • 1
/-- Entry i of v, or 0 if i is past the end. -/
def nth [Zero α] (v : Fin n → α) (i : ℕ) : α := if h : i < n then v ⟨i, h⟩ else 0
/-- The places that pass a test, in order, if m or more places pass. -/
def passing (m : ℕ) (p : Fin n → Prop) : Option (ℕ → ℕ) :=
  let l := ((List.finRange n).filter fun i => decide (p i)).map Fin.val
  if m ≤ l.length then some (l.getD · 0) else none
/-- The square root of g in [0, (q - 1)/2], which Tonelli and Shanks's method finds. -/
def root (g : Fq) : Fq := epsilon fun s => s.val ≤ q / 2 ∧ s * s = g
/-- The number of whole cells of 2^18 in q - d. -/
def th (d : Fq) : ℕ := (q - d.val) / 2 ^ 18
/-- The offset d + 2^18 th(d) - q, the lower end of the range that `lift` uses. -/
def off (d : Fq) : ℤ := d.val + 2 ^ 18 * th d - q
/-- The lift of x into [o, o + q), for o = off d. -/
def lift (d x : Fq) : ℤ := off d + (x - off d).val
/-- The test on opened values. Each coefficient of psi lies in [8·196, q - 8·196). Each coefficient of psi', lifted by d,
lies in [off + 16·196, off + q - 16·196). -/
def accepts (d : Vec 6 Fq) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) : Prop :=
  (∀ i, 8 * 196 ≤ (psi i).val ∧ (psi i).val < q - 8 * 196) ∧
  ∀ k, off (d k) + 16 * 196 ≤ lift (d k) (psi' k) ∧ lift (d k) (psi' k) < off (d k) + q - 16 * 196
/-- The exclusive or of the bit vectors u and b, computed as u + b - 2 u b with one shared product. -/
def differ (u b : Vec 6 S) : Circ S (Vec 6 S) := do pure (u + b - 2 • (← product u b))
/-- Returns (p - u + b)/2 + (1 - p) last, with one shared product. -/
def borrow (p u b last : Vec 6 S) : Circ S (Vec 6 S) := do
  pure ((2 : Fq)⁻¹ • (p - u + b) + (← product (1 - p) last))
/-- The test f on 2 b + b' for bits b and b', as a linear form in 1, b, b' and their product m. -/
def two (f : Fin (6 * 256) → ℕ → Prop) (b b' m : Vec 6 S) : Vec 6 S :=
  fun c => ∑ h : Fin 4, if f c h then ![1 - b - b' + m, b' - m, b - m, m] h c else 0
/-- Digits packed m to a value in this base, low digit first. -/
def pack (len m base : ℕ) (v : Fin n → S) : Fin len → S := fun g => ∑ i ∈ range m, base ^ i • nth v (m * g + i)
/-- Key generation. It draws 5,640 values, which include 8 spares, and keeps the first 5,632 whose cube is nonzero as
trits. It returns none if fewer than 5,632 values pass. Each coefficient is 3 t + t' for two trits t and t'. The first
1,280 coefficients form s1 and the next 1,536 form s2. It returns s1 and the opened t = A s1 + s2. The exponent
1,862,315 gives a cube root of a cube, and 1,898,495^2 = -3 modulo q. -/
def keygen (A : Mat) : Circ S (Option (Vec 5 S × Vec 6 Fq)) := do
  let a ← fresh 5640
  let a2 ← product a a
  let cube ← multiply a a2 0
  let some place := passing 5632 (cube · ≠ 0) | pure none
  let trit (i : ℕ) : S := let s := nth cube (place i) ^ 1862315
    (1898495 : Fq)⁻¹ • (s⁻¹ • nth a (place i) - s⁻¹ ^ 2 • nth a2 (place i))
  let coef (c : ℕ) : S := 3 • trit (2 * c) + trit (2 * c + 1)
  let s1 : Vec 5 S := fun c => coef c
  pure (some (s1, ← reveal (A.app s1 + fun c : Fin (6 * 256) => coef (1280 + c))))
/-- Runs steps 1 to 5 of an attempt, with 115,311 products. The product of 296 + S and 941,781 + S' is a non-residue
exactly if a slot's number lies below q, and 253,696 = gamma2 - 2^13 centres the low part. The attempt fails and
returns `none` if its 3 spare bits or its 14 spare slots run out. -/
def prepare (A : Mat) : Circ S (Option (Ready S)) := do
  let a ← fresh 88389
  let square ← multiply a a 0
  let some place := passing 88386 (square · ≠ 0) | pure none
  let bit (i : ℕ) : S := (2 : Fq)⁻¹ • (1 + (root (nth square (place i)))⁻¹ • nth a (place i))
  let num (i len : ℕ) : S := ∑ j ∈ range len, 2 ^ j • bit (i + j)
  let ones (i len : ℕ) : S := ∑ j ∈ range len, bit (i + j)
  let f ← product (n := 5660) (nth (← fresh 2830) <| · / 2) fun i => ones (23 * (i / 2) + 13) 10 +
    if i.val % 2 = 0 then const 296 else const 941781 + (const 13 - ones (23 * (i / 2)) 13)
  let test ← multiply (n := 2830) (fun s => nth f (2 * s)) (fun s => nth f (2 * s + 1)) 0
  let some slot := passing 2816 (fun s => ¬ IsSquare (test s)) | pure none
  let y : Vec 5 S := fun c => num (23 * slot c + 3) 20 - const 523776
  let lam : Vec 5 S := fun c => num (65090 + 5 * c) 5 - const 16
  let lam' : Vec 6 S := fun c => num (71490 + 7 * c) 7 - const 64
  let ub (i : ℕ) : Vec 6 S := fun c => bit (82242 + 4 * c + i)
  let u : Vec 6 S := fun c => num (82242 + 4 * c) 4
  let b (i : ℕ) : Vec 6 S := fun c => bit (23 * slot (1280 + c) + i)
  let r (len : ℕ) : Vec 6 S := fun c => num (23 * slot (1280 + c)) len
  let x := 16 • (A.app (y - lam) + lam' + const 253696) + u
  let p0 ← differ (ub 0) (b 0); let p1 ← differ (ub 1) (b 1); let p2 ← differ (ub 2) (b 2); let p3 ← differ (ub 3) (b 3)
  let hi ← product (b 22) (b 21); let mid ← product (b 20) (b 19)
  let d ← reveal (x - r 23)
  let inner ← product (two (fun c h => h = th (d c) / 2 % 4) (b 20) (b 19) mid)
    fun c => if th (d c) % 2 = 0 then 1 else b 18 c
  let outer ← product (two (fun c h => h = th (d c) / 8) (b 22) (b 21) hi)
    (two (fun c h => th (d c) / 2 % 4 < h) (b 20) (b 19) mid + inner)
  let wrap := two (fun c h => th (d c) / 8 < h) (b 22) (b 21) hi + outer
  let b1 ← borrow p1 (ub 1) (b 1) (← borrow p0 (ub 0) (b 0) (1 - wrap))
  let b3 ← borrow p3 (ub 3) (b 3) (← borrow p2 (ub 2) (b 2) b1)
  pure (some ⟨fun c => num (23 * slot c) 23, lam, x, u - r 4 + wrap + 16 • b3, d⟩)
/-- Runs steps 6 to 8 of an attempt on the digest `mu`. The signature, or its absence, follows from the opened values, so
the circuit always returns `none`. It opens the mask m (code name `lam`), shifted by 16, only when `accepts` holds. -/
def finish (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 S) (r : Ready S) (mu : Bytes) : Circ S (Option (Ready S)) := do
  let e ← reveal (pack 308 5 16 (r.e - 1))
  let w1 : Vec 6 (ZMod 16) := fun k => ((nth e (k / 5)).val / 16 ^ (k % 5 : ℕ) % 16 : ℕ) + 1 - (r.d k).val
  let c := sampleInBall (← Coin.call (Op.hash (take 48 (← Coin.call (Op.hash (mu ++ w1Encode w1))))))
  let psi ← reveal (r.xi + 8 • scale c s1)
  let psi' ← reveal (r.x - 16 • scale c ((fun i => t i • (1 : S)) - A.app s1))
  if accepts r.d psi psi' then discard (reveal (pack 320 4 32 (r.lam + const 16)))
  pure none

/-- Gives the ideal shared arithmetic, in which a shared value is its own value. It runs a circuit up to its next opening
and returns the opened values with the rest of the circuit. Fresh values are uniform, and hash calls go to `H`. -/
def next (H : Bytes → Coin.P Out) : Circ Fq α → Coin.P (List Fq × Circ Fq α)
  | .ret a => pure ([], .ret a)
  | .coin n k => .coin n fun i => next H (k i)
  | .ask (.fresh n) k => Coin.unif (Fin n → Fq) >>= fun v => next H (k v)
  | .ask (.hash x) k => H x >>= fun o => next H (k o)
  | .ask (.reveal _ v) k => pure (List.ofFn v, k v)
  | .ask (.multiply _ x y l) k => pure (List.ofFn (x * y - l), k (x * y - l))
/-- Lists the calls of the adversary. It can call H, move an attempt to its next opening, or give a prepared attempt its
message and see step 6. So the adversary sees each opening before the circuit goes on, orders the attempts as it
likes, and aborts an attempt by leaving it. -/
inductive Call
  /-- Calls the hash H on `x`. -/
  | hash (x : Bytes)
  /-- Moves attempt `i` to its next opening. -/
  | step (i : ℕ)
  /-- Gives the prepared attempt `i` the message `m` and runs it to its next opening. -/
  | message (i : ℕ) (m : Bytes)
/-- Gives the reply to a call: an output of H for a hash call, and the opened values otherwise. -/
abbrev Call.Reply : Call → Type | hash _ => Out | _ => List Fq
/-- Describes an adversary. It starts from rho, A, t and the other two openings of key generation, makes calls and returns
a forgery. ExpandA and the hash that gives rho are random oracles apart from H, so rho and A are uniform. -/
abbrev Attacker := (Fin 32 → Fin 256) → Mat → Vec 6 Fq → List (List Fq) → Coin.Prog Call Call.Reply Forgery
abbrev Attempt := Circ Fq (Option (Ready Fq))
/-- Holds the state of a run. -/
structure St where
  /-- Holds the rest of the circuit of each attempt. -/
  (attempts : ℕ → Attempt)
  /-- Holds the messages given to attempts, newest first. -/
  (msgs : List Bytes)
  /-- Holds the answers of H that a reduction fixes. Only reductions change it. -/
  (set : Bytes → Option Out)
/-- Answers a hash call from `set` where a reduction has fixed the answer, and from the random oracle H otherwise. -/
def St.hash (s : St) (x : Bytes) : Coin.P Out := (s.set x).elim (Coin.call x) pure
/-- Moves attempt `i` to its next opening under the ideal arithmetic. It returns the opened values and the updated state. -/
def St.step (s : St) (i : ℕ) : Coin.P (List Fq × St) :=
  (fun (v, c) => (v, { s with attempts := Function.update s.attempts i c })) <$> next s.hash (s.attempts i)
/-- Says how a prepared attempt goes on, given mu. It may also change the state. -/
abbrev Finisher := St → Ready Fq → Bytes → Coin.P (Attempt × St)
/-- Answers a call of the adversary. For a message call on a prepared attempt, it takes mu as the first 64 bytes of H on
`tr` followed by the message. It then runs the finisher, records the message and moves the attempt to its next
opening. A message call on an attempt that is not prepared gets an empty reply and changes nothing. -/
def respond (tr : Bytes) (fin : Finisher) : (x : Call) → St → Coin.P (x.Reply × St)
  | .hash x, s => (·, s) <$> s.hash x
  | .step i, s => s.step i
  | .message i m, s => match s.attempts i with
    | .ret (some r) => do
      let (c, s') ← fin s r (take 64 (← s.hash (tr ++ m)))
      St.step { s' with attempts := Function.update s'.attempts i c, msgs := m :: s'.msgs } i
    | _ => pure ([], s)
/-- Makes a key (s1, t) and runs the adversary on rho, A, t and the first two openings of key generation. From the key,
`use` gives the t that the adversary gets and the finisher. The result is `void` if key generation fails, and
otherwise what `last` reads from the end of the run. -/
def game (𝒜 : Attacker) (A : Mat) (use : Vec 5 Fq → Vec 6 Fq → Vec 6 Fq × Finisher) (void : α)
    (last : (Fin 32 → Fin 256) → Vec 6 Fq → Forgery → St → Coin.P α) : Coin.P α := do
  let rho ← Coin.unif (Fin 32 → Fin 256)
  let (masked, c) ← next Coin.call (keygen A); let (cubes, c) ← next Coin.call c; let (_, c) ← next Coin.call c
  let .ret (some (s1, t₀)) := c | pure void
  let (t, fin) := use s1 t₀
  let tr := take 64 (← Coin.call (pkEncode rho t))
  let (f, s) ← (𝒜 rho A t [masked, cubes]).serve (respond tr fin) ⟨fun _ => prepare A, [], fun _ => none⟩
  last rho t f s
/-- Decides whether the adversary wins. It wins with a signature that `verify` accepts on a message that no attempt was
given. -/
def wins (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) (f : Forgery) (s : St) : Coin.P Bool := do
  pure ((← verify s.hash rho A t f) && decide (f.msg ∉ s.msgs))
/-- Runs the real game. A is uniform, and attempts finish with `finish` on the true key. -/
def real (𝒜 : Attacker) : Coin.P Bool := do
  let A ← Coin.unif Mat; game 𝒜 A (fun s1 t => (t, fun s r mu => pure (finish A t s1 r mu, s))) false (wins A)

/-- Holds what an attempt opens after its message: w1, psi and psi'. -/
abbrev View := Vec 6 (ZMod 16) × Vec 5 Fq × Vec 6 Fq
instance (d : Vec 6 Fq) : Nonempty {v : View // ¬ accepts d v.2.1 v.2.2} := ⟨⟨0, fun h => by simpa using (h.1 0).1⟩⟩
/-- Draws an attempt at its message, which fixes H at (mu, w1). It reads (s1, s2, 0) with a key and (0, 0, t) without one.
Attempt j puts `b j` in place of A m - m'. If `swap j` holds, a uniform failing view (w1, psi, psi') replaces a
rejected one. That view is one draw on the set of failing views, which rejection sampling makes in about 1.24 draws on
average. -/
def draw (A : Mat) (s1 : Vec 5 Fq) (s2 t : Vec 6 Fq) (b : ℕ → Option (Vec 6 Fq)) (swap : ℕ → Prop) : Finisher :=
  fun s r mu => do
  let j := s.msgs.length
  let out ← Coin.unif Out
  let c := sampleInBall (← s.hash (take 48 out))
  let lam ← box 5 (-16) 31; let lam' ← box 6 (-64) 127; let xi ← Coin.unif (Vec 5 Fq); let u ← Coin.unif (Vec 6 (ZMod 16))
  let y : Vec 5 Fq := fun i => ((xi i).val / 8 : ℕ) - 523776
  let x := 16 • (A.app y - (b j).getD (A.app lam - lam') - scale c t + const 253696) + fun k => ((u k).val : Fq)
  let v : View := (fun k => u k - lift (r.d k) (x k), xi + 8 • scale c s1, x - 16 • scale c s2)
  let ok := accepts r.d v.2.1 v.2.2
  let v ← if ¬ ok ∧ swap j then Subtype.val <$> Coin.unif {v : View // ¬ accepts r.d v.2.1 v.2.2} else pure v
  let shown : Attempt := do
    discard (reveal (pack 308 5 16 fun k => ((v.1 k + (r.d k).val - 1).val : Fq)))
    discard (reveal v.2.1); discard (reveal v.2.2)
    if ok then discard (reveal (pack 320 4 32 (lam + const 16)))
    pure none
  pure (shown, { s with set := Function.update s.set (mu ++ w1Encode v.1) out })
/-- Gives the reduction to MLWE on the masks. Attempt τ reads a sample b of this problem. Earlier attempts swap, and
attempt τ also swaps in the second reduction. If attempt τ is accepted, it shows a mask m that does not fit b. Both
reductions share that branch, and only rejected views differ, so the branch cancels. -/
def toMasks (𝒜 : Attacker) (τ : ℕ) (second : Bool) (A : Mat) (b : Vec 6 Fq) : Coin.P Bool :=
  game 𝒜 A (fun s1 t => (t, draw A s1 (t - A.app s1) 0 (fun j => if j = τ then some (b + 1) else none)
    fun j => j < τ ∨ j = τ ∧ second)) false (wins A)
/-- Gives the adversary the problem's vector t as its public t. No attempt reads a key. -/
def keyless (A : Mat) (t : Vec 6 Fq) (_ : Vec 5 Fq) (_ : Vec 6 Fq) := (t, draw A 0 0 t (fun _ => none) fun _ => True)
/-- Gives the reduction to MLWE on the key. It runs the game with `keyless` and returns whether the adversary wins. -/
def toKey (𝒜 : Attacker) (A : Mat) (t : Vec 6 Fq) : Coin.P Bool := game 𝒜 A (keyless A t) false (wins A)
/-- Gives the reduction to StMSIS. It runs the game with `keyless` and returns the mu and w1 recomputed from the forgery,
together with its z. -/
def toSis (𝒜 : Attacker) (A : Mat) (t : Vec 6 Fq) : Coin.P (Bytes × Vec 6 (ZMod 16) × Vec 5 Fq) :=
  game 𝒜 A (keyless A t) ([], 0, 0) fun rho t f s => (fun (mu, w1) => (mu, w1, f.z)) <$> recompute s.hash rho A t f
/-- States the claim for one key and an adversary that calls H at most qH times and gives at most N messages. The bound
sums the StMSIS term, the MLWE term on the key, and the MLWE terms on the masks for each attempt and both reductions.
The last two terms pay for an input (mu, w1) of H that is met before its attempt, and for two messages with one mu.
The 2N mask terms are MLWE with secrets on [-16, 15] and errors on [-64, 63]. The claim also bounds the calls of
`toSis` to H by qH + 2N + 4, and counts no calls for the other reductions. -/
def Unforgeable : Prop := ∀ (𝒜 : Attacker) (qH N : ℕ),
  (∀ rho A t v, (𝒜 rho A t v).Calls (· matches .hash _) qH ∧ (𝒜 rho A t v).Calls (· matches .message ..) N) →
  Coin.Pr (real 𝒜) ≤ stmsis (toSis 𝒜) + mlwe (box 5 (-4) 8) (box 6 (-4) 8) (toKey 𝒜)
         + ∑ τ ∈ range N, ∑ second, mlwe (box 5 (-16) 31) (box 6 (-64) 127) (toMasks 𝒜 τ second)
         + N * (qH + 3 * N + 4) / 2 ^ 1023 + (qH + 3 * N + 4) ^ 2 / 2 ^ 512
  ∧ ∀ A t, (toSis 𝒜 A t).Calls (fun _ => true) (qH + 2 * N + 4)
end Gyre.Unfiltered
