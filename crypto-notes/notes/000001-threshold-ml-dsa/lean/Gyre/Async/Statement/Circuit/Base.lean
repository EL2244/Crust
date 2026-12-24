import Common.Coin
import Common.MLDSA
/-! # ML-DSA-65's verifier, ideal shared arithmetic and key generation

Algorithm numbers are those of FIPS 204. A circuit is a program over four operations on shared values: draw, open,
multiply and hash. In the ideal arithmetic a shared value is its own value, and only openings are shown. The functions
of FIPS 204 here are shown equal to those of `Common.MlDsa` in `Proof/Online/Pure`. -/
open Common Common.Coin
noncomputable section
namespace Gyre.Async.Arith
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
  /-- The formatted message M'. -/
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
  /-- The wide nonce xi and the mask m on z (`lam`). The others are x, the digits e and the opened d. -/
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
/-- The square root of g in [0, (q - 1)/2]. -/
def root (g : Fq) : Fq := epsilon fun s => s.val ≤ q / 2 ∧ s * s = g
/-- The exclusive or of the bit vectors u and b, computed as u + b - 2 u b with one shared product. -/
def differ (u b : Vec 6 S) : Circ S (Vec 6 S) := do pure (u + b - 2 • (← product u b))
/-- The test f on 2 b + b' for bits b and b', as a linear form in 1, b, b' and their product m. -/
def two (f : Fin (6 * 256) → ℕ → Prop) (b b' m : Vec 6 S) : Vec 6 S :=
  fun c => ∑ h : Fin 4, if f c h then ![1 - b - b' + m, b' - m, b - m, m] h c else 0
/-- Digits packed m to a value in this base, low digit first. -/
def pack (len m base : ℕ) (v : Fin n → S) : Fin len → S := fun g => ∑ i ∈ range m, base ^ i • nth v (m * g + i)
/-- Key generation. It draws 5,640 values, which include 8 spares, and keeps the first 5,632 whose cube is nonzero as
trits. It returns none if fewer than 5,632 values pass. Each coefficient is 3 t + t' for two trits t and t'. The first
1,280 coefficients form s1 and the next 1,536 form s2. It returns s1 and the opened t = A s1 + s2. -/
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
/-- An adversary of the circuit's game for one key. It starts from rho, A, t and a list of earlier openings, makes calls
and returns a forgery. -/
abbrev Attacker := (Fin 32 → Fin 256) → Mat → Vec 6 Fq → List (List Fq) → Coin.Prog Call Call.Reply Forgery
/-- One signing attempt. It is a circuit over the ideal shared arithmetic on `Fq` whose output is either `none` or a
`Ready` value over `Fq`. -/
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

/-- Holds what an attempt opens after its message: w1, psi and psi'. -/
abbrev View := Vec 6 (ZMod 16) × Vec 5 Fq × Vec 6 Fq
end Gyre.Async.Arith
