import Gyre.Async.Statement.Circuit.Replay
import Gyre.Async.Statement.Circuit.Signing
import Gyre.Async.Statement.Game.Calls
/-! # The fields of the sessions, and the signing circuit on the specification's plan

The specification takes K to be F_q[X]/(X^e - 10), with e = 12 if the session's committee has t + a ≤ 38, and e = 16
otherwise. The game's values lie in one field `L` that holds both fields, and each session draws its values in its own
field.

The signing circuit is `Circuit.prepare` followed by `Circuit.finish` (Gyre.Async.Statement.Circuit.Signing). It runs
in the steps of the step table of bytes A8. Each attempt owns 137,077 fresh values. The module defines the names
`group`, `own` and `calls`, which take the place of those in Gyre.Async.Statement.Game.Values.

The model differs from the specification in one point. Step 7's test reads c, and so reads the message, but the
circuit's values do not carry the message. Step 6 therefore also reveals the 64 bytes of mu, as constants. These bytes
are public, since each party computes mu from the MSG it holds. -/
open Gyre.Async.Circuit Common
noncomputable section
namespace Gyre.Async
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
/-- The step of the step table (bytes A8) that makes call i of prepare. Steps are counted from 0, so the value j names
step j + 1. D is call 3, and group g is call g + 4. Groups 0 to 9 fall in step 5 and groups 10 to 15 in step 6. Steps
7 to 9 take two groups each, and steps 10 and 11 take one group each. -/
def stepAt (i : ℕ) : ℕ := if i < 4 then i else if i < 14 then 4 else if i < 20 then 5 else if i < 26 then i / 2 - 4 else i - 17
/-- The calls of prepare that step j + 1 of the step table makes, in rising order. -/
def group (j : ℕ) : List ℕ := (List.range 28).filter (stepAt · = j)
/-- The values that attempt r owns, in the order in which prepare draws them. Attempt r, counted from 0, owns the values
from 137,077 r on, and `u` indexes them. -/
def own (η : Shape) (r u : ℕ) : Sv := Sc.coord (Plan.wireAt (Plan.placeIn 1 η.eta (r * 137077 + u))) 0
/-- The calls of prepare that step j + 1 makes in τ attempts, each tagged with its pair (r, i). The function `a` gives,
for each pair (r, i), what call i of attempt r opened. -/
def calls (H : Bytes → Common.Out) (k : Key) (η : Shape) (τ j : ℕ) (a : ℕ × ℕ → List Fq) : List ((ℕ × ℕ) × Op Sv) :=
  (List.range τ).flatMap fun r => (group j).filterMap fun i =>
    ((opens H (own η r) (prepare k.A) 0 ((List.range i).map fun i' => a (r, i')))[i]?).map ((r, i), ·)
/-- The 64 bytes of mu as values of F_q. Missing bytes read as 0. -/
def muVals (mu : Bytes) : Fin 64 → Fq := fun i => ((mu.getD i 0).val : Fq)
/-- The inverse of `muVals`: it turns the first 64 values of F_q in a list back into bytes. Missing values read as 0. -/
def muBytes (xs : List Fq) : Bytes := List.ofFn fun i : Fin 64 => .ofNat _ (xs.getD i 0).val
namespace Game
/-- The degree e of the session's field K from the specification. It is 12 if the committee has t + a ≤ 38, and 16
otherwise. -/
def degree (r : Committee ℕ) : ℕ := if r.t + r.a ≤ 38 then 12 else 16
variable (L : Type) [Field L] [Algebra Fq L]
/-- The values x of `L` with x^(q^e) = x. Under `Setup.Ok` this field has degree e, so it is the specification's K up to
isomorphism. -/
def field (e : ℕ) : IntermediateField Fq L :=
  (AlgHom.equalizer (FiniteField.frobeniusAlgHom Fq L ^ e) 1).toIntermediateField fun x hx => by
    rw [AlgHom.mem_equalizer] at hx ⊢
    rw [map_inv₀, map_inv₀, hx]
/-- A fixed linear map from `L` onto `field L e` that fixes that field. It sends a uniform value to a uniform value. -/
def onto (e : ℕ) : L →ₗ[Fq] field L e :=
  ((field L e).val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)).choose
variable {L}
/-- The session that an input of H or an honest draw names. -/
def sidOf {A : Type} : Place A → Sid ℕ A
  | .stream s .. | .deal s .. | .check s .. | .key s .. | .offset s .. => s
  | .kings dg => dg.sid
/-- The table τ with each value of an answer moved into the field of the session that its input names. -/
def inField {X : Type} (sid : X → Sid ℕ (V L)) (τ : X → V L) (x : X) : V L :=
  fun c => onto L (degree (sid x).committee) (τ x c)
/-- The constants of Gyre.Async.Statement.Game.Values, with a few more. Of the inherited constants, `R` and `shown` are
not read, and `K` gives only the coefficient of X^0. -/
structure Setup (L : Type) [Field L] [Algebra Fq L] extends Base.Setup L where
  /-- The cap N_G. -/
  (NG NC eps : ℕ)
  /-- The number that stands for a DEAL's hash. -/
  (tag : Stmts ℕ (V L) → ℕ)
  /-- For each e, a power basis of `field L e` over F_q, which gives the powers of a generator X of the field of degree e.
  A root of X^e - 10 is one possible choice. -/
  (X : ∀ e, PowerBasis Fq (field L e))
variable (p : Setup L) (H : Bytes → Common.Out) (k : Key)
/-- The counts of bytes A7 and A8 for signing, with each session's own degree e. An attempt takes 137,077 values
(`perAttempt`). A signing session has 11 steps and every other session has none. The step lengths are τ times 86088,
11295, 2830, 1536, 15360, 9216, 3072, 3072 and 3072, and τ times 1536 for any later step. -/
def Setup.sizes : Plan.Sizes ℕ (V L) := { p.toSetup.sizes with
  e := fun s => degree s.committee, perAttempt := 137077, nsteps := fun s => if s.hd.kind = .sign then 11 else 0
  len := fun _ τ j => τ * [86088, 11295, 2830, 1536, 15360, 9216, 3072, 3072, 3072].getD j 1536 }
/-- A value of a session's K is the sum of e values of F_q, each times a power of the generator X of that field. -/
def Setup.ways : Plan.Ways Fq (V L) := { p.toSetup.ways with basis := fun e n => diag ((p.X e).gen ^ n : field L e) }
namespace Setup
variable (s : Sid ℕ (V L)) (η : Shape) (vals : List (Step × List (V L)))
/-- What each call opened, read from the taken values of the first j steps. -/
def said : ℕ → ℕ × ℕ → List Fq
  | 0 => fun _ => []
  | j + 1 => split (calls H k η (p.sizes.tau s η) j (said j)) (p.scalars (valsAt vals (.pre j))) (said j)
/-- The calls of step `pre j`, which is step j + 1 of the step table. -/
def step (j : ℕ) : List (Op Sv) := (calls H k η (p.sizes.tau s η) j (p.said H k s η vals j)).map (·.2)
/-- Attempt r as prepare leaves it, if the attempt is live. -/
def ready (r : ℕ) : Option (Ready Sv) :=
  (ends H (own η r) (prepare k.A) 0 ((List.range 28).map fun i => p.said H k s η vals 11 (r, i))).bind id
/-- Call i of finish in attempt r on the message m, with a missing message read as 0. The key's values s1 are the first
1,280 places of chunk 0. -/
def last (m : Option ℕ) (r i : ℕ) : List (Op Sv) := ((p.ready H k s η vals r).bind fun rd =>
  (opens H (own η r) (finish k.A k.t keyS1 rd (p.mu H k (m.getD 0))) 0 ((p.late vals r).take i))[i]?).toList
/-- The constants that step 6 reveals beside its values. These are the 64 bytes of mu, present only if attempt r is live. -/
def told (m : Option ℕ) (r : ℕ) : List (Op Sv) :=
  ((p.ready H k s η vals r).map fun _ => .reveal 64 fun i => muVals (p.mu H k (m.getD 0)) i • 1).toList
/-- Step 7's test. It computes w1 from D and the values of step 6, computes c from mu and w1, and checks them against the
values of step 7 with `Circuit.accepts`. -/
def passes (r : ℕ) (d : Vec 6 Fq) : Prop := let v := p.late vals r; let e := v.getD 0 []
  let w1 : Vec 6 (ZMod 16) := fun i => ((e.getD (i / 5) 0).val / 16 ^ (i % 5 : ℕ) % 16 : ℕ) + 1 - (d i).val
  Circuit.accepts k.t (Arith.sampleInBall (H (take 48 (H (muBytes (e.drop 308) ++ w1Encode w1)))))
    (w1, fun i => (v.getD 1 []).getD i 0, fun i => (v.getD 2 []).getD i 0)
/-- The base circuit, whose numbering `Plan.circ` fills in. Step `pre j` is step j + 1 of the step table. The steps `w`,
`psi` and `lam` are its steps 12 to 14, one of each per attempt. Step 5 does not read D, so it may run beside step 4.
The attempt set is `p.w`. A result marks a signature that Verify accepts (rule R13). This requires that the first 640
values of the mask m (code name `lam`) lie below 1024^2. The result carries only the constant 0, since the signature
follows from opened values. -/
def base : Circ Fq (V L) ℕ where
  npre s η := if 0 < p.sizes.tau s η then 11 else 0
  attemptSet := p.w
  mode _ _ j := if j = 3 then .opn else .mul
  reads s η st := match st with
    | .pre j => if j < 11 ∧ 0 < p.sizes.tau s η then (List.range (if j = 4 then 3 else j)).map .pre else []
    | .pub => if s.fromBlank then [.rho] else []
    | st => if st.attemptNo.any (· < p.sizes.tau s η) then (List.range 11).map .pre ++
        match st with | .psi r => [.w r] | .lam r => [.w r, .psi r] | _ => [] else []
  forms s η m vals st := p.shows <| match st with
    | .pre j => p.step H k s η vals j
    | .w r => p.last H k s η vals m r 0 ++ p.told H k s η vals m r
    | .psi r => p.last H k s η vals m r 1 ++ p.last H k s η vals m r 2
    | .lam r => p.last H k s η vals m r 3
    | _ => []
  prods s η vals j := (p.step H k s η vals j).flatMap fun
    | .multiply _ x y l => List.ofFn fun i => (p.lift (x i), p.lift (y i), p.lift (l i))
    | _ => []
  runs s η vals st := match st with
    | .pre j => j < 11 ∧ 0 < p.sizes.tau s η
    | st => st.attemptNo.any fun r => r < p.sizes.tau s η ∧ (p.ready H k s η vals r).isSome
  live s η vals r := (p.ready H k s η vals r).isSome
  voids _ _ vals r := let e := (p.scalars (valsAt vals (.w r))).take 308
    (e.any fun v => 16 ^ 5 ≤ v.val) || 16 ≤ (e.getD 307 0).val
  accepts s η vals r := (p.ready H k s η vals r).any fun rd => p.passes H k vals r rd.d
  result s η m vals r := (p.ready H k s η vals r).bind fun rd =>
    let lam := (p.scalars (valsAt vals (.lam r))).take 640; let v := p.late vals r
    if (∀ v ∈ lam, v.val < 1024 ^ 2) ∧ PrH H (signature k.A k.t rd.d (p.enc m) (p.mu H k m) (v.getD 0 [])
      (v.getD 1 []) lam >>= Circuit.verify k.rho k.A k.t) = 1 then some 0 else none
  rows := 0; nattempts := 0; maxAttempts := 0; key := 0; omega := []; tee _ := []; attemptWires _ _ _ := []
  zero _ _ _ _ _ _ := .key 0; mu _ _ _ _ _ := .key 0; nu _ _ _ _ := .key 0; coef _ _ _ _ := .key 0
  secret _ _ _ _ := ⟨0, 0⟩; bits _ _ _ _ _ := ⟨0, 0⟩
end Setup
end Game
end Gyre.Async
