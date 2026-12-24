import StagedHelpers.Statement.Translator
/-! # Staged openings on three helpers: honest runs

A coordinator runs one batch with one nonce and one attempt, in any of the four forms. All signers of the pool are honest, and the coordinator plays the third helper
by the protocol, on any named streams. In the late form it can leave the shares `ψ_j` unread, and solve for their sum from the subkeys and five polynomials of the
low part. Stages of top bits, named nonces and pools with a corrupt signer are not covered in this file. `RowsLocal` is proved in `Proof/Identity/Basics`. No
theorem says that an honest run signs. -/
noncomputable section
namespace StagedHelpers
open Classical Finset Function Common Nunatak
open Nunatak.Protocol (Party Role Roles ModPair lacking roleOf)
variable {L : Lock} (Γ : Setting) (H : Bytes → Out) (pk : Key) (named : Party → Vec 5 Fq)

/-- **A helper's rows read its own two pieces alone,** and those of the dealer read no rounding. -/
def RowsLocal : Prop := ∀ (L : Lock) (pk : Key) (rq : Request) (σ σ' : Seeds L) (key key' : Piece → Vec 5 Fq) (v v' : Ix → Parts) (r : Role),
  (∀ K ∈ held r, σ K = σ' K ∧ key K = key' K ∧ ∀ t, (v t).X K = (v' t).X K ∧ (v t).P K = (v' t).P K ∧ (v t).pad K = (v' t).pad K) →
  (r ≠ 0 → ∀ t, (v t).g = (v' t).g) → rowsOf pk rq σ key v r = rowsOf pk rq σ' key' v' r

abbrev Player (L : Lock) := Prog (Move L) Move.Reply
def move (x : Move L) : Player L x.Reply := call x
/-- What a player can read of the random functions: `G`, and nothing hidden. -/
def peek : (z : Table L) → Player L z.Val | .hash z => move (.hash z) | .mac _ => pure 0 | .hidden .. => pure (default, 0)
/-- The sum of the replies of the signers in `S`. -/
def gather {M : Type} [AddCommMonoid M] (S : Finset ℕ) (f : ℕ → Player L (Option M)) : Player L M := (fun l => (l.map (·.getD 0)).sum) <$> S.toList.mapM f
/-- A vector `v` with `2 A v = w` on the five rows other than `r`. It stands for a linear solve, and no reduction uses it. -/
def solve (A : Mat) (r : Fin 6) (w : Vec 6 Fq) : Vec 5 Fq := epsilon fun v => ∀ k : Fin (6 * 256), k.divNat ≠ r → (2 • A.app v) k = w k
/-- The coordinator, on the request `x` and the message `msg`. If `row` names a row, it solves for the response in the late form. -/
def coordinator (x : Batch L) (msg : Bytes) (row : Option (Fin 6)) : Player L (Option Sig) := do
  let rq := x.rq; let S := rq.pool.signers; let form := rq.pool.form; let B : Book L := { batches := [(0, x)] }; let α : Item := (0, 0); let A := pk.1.2
  let _ ← each 3 fun h => S.toList.mapM fun j => move (.list h j)
  let _ ← S.toList.mapM fun j => move (.open j rq.pool rq.plan (rq.salt j))
  let _ ← each 2 fun e => move (.ready e rq.pool rq.plan (rq.fresh e))
  move (.name 0 x)
  let dealt : Option (Rows L) ← move (.deal 0)
  let given ← each 2 fun e => do let _ ← move (.begin e 0 0); (move (.deliver e 0) : Player L (Option (Rows L × Outputs × (Ix → Word) × (ℕ → Word))))
  let out := (← move (.look 0) : Option Outputs).getD 0; let g := out.1 0
  let (σ, _) ← seedsOf Γ peek B 0; let v ← partsOf Γ peek B (known Γ B 0) (fun _ => g) α
  let rows (r : Role) := if rq.pool.roles r = Γ.corrupt then rowsOf pk rq σ (fun K => named (rq.pool.roles (lacking K))) (fun _ => v) r
    else (if r = 0 then dealt else (given (if r = 1 then 0 else 1)).map (·.1)).getD default
  let _ ← S.toList.mapM fun j => move (.accept j 0 out.2 fun e => ((given e).map (·.2.2.2 j)).getD 0)
  let R ← gather S fun j => move (.start j α msg)
  let η ← each 3 fun K => (move (.hash (.eta α K (R K))) : Player L High)
  let w1 := out.2 0 - ∑ K, η K; let mu := muOf H pk msg; let c := cOf H mu w1
  let second ← gather S fun j => move (.fix j α R)
  -- The sums of `ψ_j`, of the pads from the subkeys, and of the shares of `R^V`.
  let third : Vec 5 Fq × Vec 6 Fq × (Piece → L.F) ← gather S fun j => do
    match (← move (.spend j α) : Option (Vec 5 Fq × (Piece → Word) × (Piece → L.F))) with
    | some y => (fun p : Piece → Vec 6 Fq => some (y.1, ∑ K, p K, y.2.2)) <$> each 3 fun K => move (.hash (.sub α K j (y.2.1 K)))
    | none => pure none
  let pad ← each 3 fun K => (move (.hash (.pad α K (if form = .early then R K else third.2.2 K))) : Player L (Vec 6 Fq))
  let sum := if form = .early then second.1 else (row.filter fun _ => form = .late).elim third.1 fun r => solve A r (second.2 - third.2.1)
  let ψ₀ := 8 • scale c ((rows 0).s + (rows 1).s); let V := (rows 0).v 0 + (rows 1).v 0; let ψ := ψ₀ + sum
  let ψ' := if form = .bare then 2 • A.app ψ₀ - 16 • scale c pk.2 + V + second.2
    else 2 • A.app ψ - 16 • scale c pk.2 + offset A g + V + if form = .late then third.2.1 else ∑ K, pad K
  if Passes pk.2 c (w1, ψ', ψ) then do
    let fourth ← gather S fun j => Option.join <$> (move (.release j α (ψ, ψ')) : Player L (Option (Option (Piece → L.F × L.F))))
    let δ : L.F × L.F ← move (.hash (.view α msg R (ψ, ψ')))
    let l (K : Piece) := ∑ r, (rows r).tau K 0 + along c (∑ r, (rows r).sigma K) + dot₂ ((rows (if K = 1 then 2 else 1)).view K) δ
    let m ← each 3 fun K => (move (.hash (.mask α K ((fourth K).1 + l K))) : Player L (Vec 5 (Fin 342)))
    let u ← each 3 fun K => (move (.hash (.digit α K ((fourth K).2 + 2 * l K))) : Player L Top)
    pure (some (signature A pk.2 (ctOf H mu w1) c g (w1, ψ', ψ) (ditherSum u) (maskSum fun K => (m K, 0, 0))))
  else pure none
/-- The request has one nonce and one attempt, and its signers are honest and enough. -/
structure Serves (rq : Request) : Prop where
  (plan : rq.plan = ⟨1, [(none, 0)]⟩) (form : rq.pool.form ∈ Γ.forms)
  (honest : ∀ j ∈ rq.pool.signers, j ∉ Γ.bad) (enough : 1 ≤ Γ.T ∧ Γ.T ≤ #rq.pool.signers) (cap : 1 ≤ Γ.cap)
/-- The law of an honest run under the key `s`. -/
def honestRun (a : Rho × Mat) (s : Pair) (x : Batch L) (msg : Bytes) (row : Option (Fin 6)) : PMF (Option Sig × Book L × Log) :=
  (Env.random Table.law).law (run Γ allRules H a s (fun pk => pure (named, pk)) fun pk => coordinator Γ H pk named x msg row)

end StagedHelpers
