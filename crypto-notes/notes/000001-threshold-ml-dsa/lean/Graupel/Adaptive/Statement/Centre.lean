import Graupel.Statement.LockHides
import Graupel.Adaptive.Statement.Simulator
/-! # Graupel under adaptive corruption: the lock hides its centre

In the static claim `Graupel.Lock.Hides` a place of the lock shows one noisy symbol modulo 2^11. Under adaptive corruption
the simulator must go on drawing the parties' parts of that noise, so it needs the centre of the draw itself. This file
states the same pair of games with the bare centre as the answer: the mask plus the real error, cut to the grid
1/(N P) and read modulo 1. In the ideal game it is the real error if the lock opens, and uniform otherwise. The bound, the
problem and, but for a request to open the lock and its answer, the reductions are those of the static claim. Two more claims join the answer to the simulator's box.
The caveats of `Graupel.Statement.LockHides` hold here too: four facts of the protocol are taken as given, `lockLwe` has a
distribution of its own, and memory is large. A reduction keeps programmed matrices of 2^31.6 values modulo 769 for each
attempt, so 2^91.6 values (2^95 bits) at 2^60 attempts, and `HidesQuantum` reads them in superposition. So the five advantages
are those of solvers of that size, whatever the adversary's own work.
The folder `Whole` joins `Hides` to the simulator's box. The folder `Quantum` joins `HidesWithin` to it, on the same
reductions, for calls in superposition. -/
noncomputable section
namespace Graupel.Adaptive.Centre
open Classical Finset Function Common Common.Hop Graupel.Lock

/-- The multiples of 1/(N P), modulo 1. -/
abbrev Fine (N : ℕ) := ZMod (N * P)
/-- The real number V, rounded down to this grid. -/
def fine (N : ℕ) (V : ℝ) : Fine N := (⌊N * P * V⌋ : ℤ)
variable (S : Setting)
/-- A request to open the lock: the reported value v' and the number of places. -/
structure Request where (v' : Fin P4) (n : ℕ) (fits : n ≤ 64 * 256)
def Request.place (q : Request) (π : Fin q.n) : LockPlace := π.castLE q.fits
/-- The adversary calls an oracle, has the challenge of an attempt chosen, or asks for the lock of an attempt. -/
inductive Call | oracle (z : Lock.Oracle S) | challenge (τ : S.Attempt) (x : S.Data) | lock (τ : S.Attempt) (q : Request)
/-- The answer of the oracle, the candidates with the choice, or the centres. -/
abbrev Call.Reply : Call S → Type
  | oracle z => z.Ans S | challenge .. => Option ((Fin 16 → S.Value) × Option Picked) | lock _ q => Option (Fin q.n → Fine S.N)
def Call.isOracle {S : Setting} : Call S → Bool | oracle _ => true | _ => false

/-! ## The games -/
/-- The code in which games and reductions differ. It keeps a state `σ`, and data `E` for each attempt. -/
structure Rules (M : Type → Type _) (σ E : Type) where
  (read : σ → (z : Lock.Oracle S) → M (z.Ans S)) (opens : S.Attempt → σ → M ((Fin 16 → S.Value) × σ))
  (select : S.Data → (Fin 16 → S.Value) → M (Option Picked)) (picked : Label S → Picked → σ → M (E × σ))
  (answer : Label S → Picked → E → (q : Request) → σ → M (Fin q.n → Fine S.N))
/-- An attempt gets one challenge, within the cap, and then one lock. Other calls are refused. The adversary sees the 16
candidates, the choice, `v` and the verdicts. -/
def Rules.serve {S : Setting} {M : Type → Type _} [Monad M] {σ E : Type} (C : Rules S M σ E) :
    (x : Call S) → Attempts S E × σ → M (x.Reply × Attempts S E × σ)
  | .oracle z, s => (·, s) <$> C.read s.2 z
  | .challenge τ x, (t, s) => match t.stage τ with
    | .new => if t.count < S.cap then C.opens τ s >>= fun w => C.select x w.1 >>= fun
        | none => pure (some (w.1, none), ⟨t.count + 1, update t.stage τ .over⟩, w.2)
        | some a => (fun e => (some (w.1, some a), ⟨t.count + 1, update t.stage τ (.ready (S.hash (w.1 a.pick)) a e.1)⟩,
            e.2)) <$> C.picked (τ, S.hash (w.1 a.pick)) a w.2
      else pure (none, t, s)
    | _ => pure (none, t, s)
  | .lock τ q, (t, s) => match t.stage τ with
    | .ready c a e => (fun y => (some y, ⟨t.count, update t.stage τ .over⟩, s)) <$> C.answer (τ, c) a e q s
    | _ => pure (none, t, s)
/-- The centres under the mask M: mask plus real error at each place. -/
def masked (q : Request) (M : LockPlace → ℝ) : PMF (Fin q.n → Fine S.N) :=
  each q.n fun π => (realError S.N).map fun w => fine S.N (M (q.place π) + (gridPoint w.1 + w.2) / P)
/-- A game from its first state and its answer to a request. The adversary's output is the verdict. -/
def game {σ : Type} (start : PMF σ) (answer : Label S → Picked → (q : Request) → σ → GameCode S (Fin q.n → Fine S.N)) :
    Game Unit (Call.Reply S) Bool :=
  .on (Lock.Oracle.law S) ((fun s => ((), .start, s)) <$> sample start) (Rules.serve (E := Unit)
    { read _ := call, opens _ s := (·, s) <$> sample (values S),
      select x w := (S.select x w).via fun z => call (Sum.inl z),
      picked _ _ s := pure ((), s), answer k a _ := answer k a }) fun b _ => pure b
/-- The real game draws the secrets and reads the five matrices that v' names. -/
def real (law : PMF (Fin 5 → LockSecret) := secrets) : Game Unit (Call.Reply S) Bool := game S law fun k a q g => do
  let B ← each 5 fun j => call (Sum.inr ⟨k, lockTag j q.v'⟩)
  sample (masked S q (Lock.mask B g (a.delta q.v') (a.rejected q.v')))
/-- The ideal game has no secrets. It shows no mask if the lock opens, and uniform centres otherwise. -/
def ideal : Game Unit (Call.Reply S) Bool := game S (pure ()) fun _ a q _ =>
  sample (if a.delta q.v' = 0 ∧ a.rejected q.v' = 0 then masked S q 0 else unif _)

/-! ## The reductions -/
/-- How the reduction for g_m answers a request, as in the static claim. -/
def planted (m : Fin 5) (a : Picked) (F : Family) (kept : LockTag → Fin 64 → GridSample S.N) (q : Request)
    (g : Fin 5 → LockSecret) : PMF (Fin q.n → Fine S.N) :=
  let d := a.delta q.v'; let r := a.rejected q.v'; let M := Lock.mask (fun j => F (lockTag j q.v')) g d r
  if ∃ k ∈ lead d r, turn k < turn m then unif _
  else if lead d r = some m then each q.n fun π => let x := q.place π; let y := kept (lockTag m q.v') x.divNat
    .pure (fine S.N (M x + (gridPoint (y.2.1 x.modNat) + (y.2.2 x.modNat).val) / P))
  else masked S q M
/-- When a challenge is chosen, the reduction programs fresh matrices for all 16 candidates. For the chosen one it
programs them again, with its samples planted. -/
def planting (m : Fin 5) :
    Rules S (ReductionCode S) ((Fin 5 → LockSecret) × Written S) (Family × (LockTag → Fin 64 → GridSample S.N)) where
  read s := readCell S s.2
  opens τ s := do
    let w ← sample (values S); let o ← sample (unif (Fin 16 → Family))
    pure (w, s.1, s.2.put (fun j => (τ, S.hash (w j))) o)
  select x w := (S.select x w).via fun z => call (Sum.inr (Sum.inl z))
  picked k a s := do
    let rows ← each (plantCount m) fun _ => each 64 fun _ => call (Sum.inl ())
    let F := plant m a.v (← sample (unif Family)) fun e r => (rows e r).1
    pure ((F, extend (plantTag m a.v) rows (blank S.N)), s.1, update s.2 k (some F))
  answer _ a e q s := sample (planted S m a e.1 e.2 q s.1)
/-- The reduction for `g_m` draws the other four secrets and runs the adversary once. -/
def reduction (m : Fin 5) : Layer Unit (Call.Reply S) Bool Unit (fun _ : Unit => GridSample S.N) Bool where
  σ := Attempts S (Family × (LockTag → Fin 64 → GridSample S.N)) × (Fin 5 → LockSecret) × Written S
  Z := Lock.Oracle S
  V := Lock.Oracle.Ans S
  ν := Lock.Oracle.law S
  first _ := (fun g => ((), .start, update g m 0, fun _ => none)) <$> sample secrets
  host := (planting S m).serve
  last b _ := pure b

/-! ## Claims -/
/-- The sum of the five reductions' advantages. -/
def advantages (A : Caller (Call.Reply S)) : ℝ := ∑ m, advantage S.N ((reduction S m).run A ())
/-- The lock hides from a classical adversary with `n` oracle calls. -/
def Hides : Prop := ∀ S : Setting, S.Fits → ∀ A (n : ℕ), Law.Calls Call.isOracle (A ()) n →
  (real S).chance A ≤ (ideal S).chance A + 2 * ((n + S.cap) * S.cap * mass) + advantages S A
/-- The lock hides from a quantum adversary with `n` quantum calls in `d` layers and `h` classical calls.
`Near a b x e` says `√a ≤ √(b + e) + x`. -/
def HidesQuantum : Prop := ∀ S : Setting, S.Fits →
  ∀ (A : Quantum.Attacker Unit (Call S) (Call.Reply S) Bool) (n d h : ℕ),
  A.Caps Call.isOracle 1 n d h → let e := (n + h + S.cap) * S.cap * mass
  Near ((real S).chance A.shadow) ((ideal S).chance A.shadow) (2 * √e) (2 * e + advantages S A.shadow)
/-- Both are cases of one bound, for an adversary whose gains from oracle calls `v` bounds. -/
def HidesWithin : Prop := ∀ S : Setting, S.Fits → ∀ A (v : Gains), v.Bounds Call.isOracle A →
  let x := v.freshX 1 S.cap S.cap mass; let e := v.freshE 1 S.cap S.cap mass
  0 ≤ x → 0 ≤ e → Near ((real S).chance A) ((ideal S).chance A) (2 * x) (2 * e + advantages S A)
/-- Each game forwards an oracle call unchanged, and the ideal game reads no matrix in its own steps. -/
def Forwards : Prop := ∀ S : Setting, (∀ z s, (real S).host (.oracle z) s = .ask (.inr z) fun o => .ret (o, s)) ∧
  (∀ z s, (ideal S).host (.oracle z) s = .ask (.inr z) fun o => .ret (o, s)) ∧
  (ideal S).Steps Call.isOracle (onSide (· matches .inr _)) (fun _ => True) 0
/-- How a reduction answers an oracle call. -/
def answering (T : Written S) : (x : Call S) → ReductionCode S x.Reply
  | .oracle z => readCell S T z | .challenge .. | .lock .. => pure none
/-- The cost of a reduction. It answers an oracle call from its programmed matrices or by one call, a step makes no more
calls than `select` does, and it asks for 64 samples for each plant and attempt: under `2 ^ 83.6` scalars at `2 ^ 60`
attempts. -/
def Cost : Prop := (∀ (S : Setting) m,
  (reduction S m).Reads Call.isOracle (fun _ => false) (·.2.2) (answering S) (fun _ => 1) ∧
  (∀ w, (∀ x y, Law.Calls (fun _ => true) (S.select x y) w) →
    (reduction S m).Steps Call.isOracle (Sum.elim (fun _ => false) fun _ => true) (Few S) w) ∧
  ∀ A, Sends (fun _ => false) ((reduction S m).run A) (S.cap * (plantCount m * 64))) ∧
  (∀ m, plantCount m ≤ 768) ∧ (2 ^ 60 * (768 * 64) * 256 : ℝ) ≤ 2 ^ (83.6 : ℝ) ∧ mass = 1 / 2 ^ 380

/-- The centre that the simulator's box gets at a place, from the answer Y and a known offset o. -/
def centre (N : ℕ) (Y : Fine N) (o : ℝ) : ℝ := wrap (2 ^ 11) (2 ^ 11 * Y.val / (N * P) + o)
/-- On a real answer it is the mask, rounded to the grid, plus the offset and the hidden part, as `explain` forms it. -/
def Feeds : Prop := ∀ (N : ℕ) [NeZero N] (M o : ℝ),
  (realError N).map (fun w => centre N (fine N (M + (gridPoint w.1 + w.2) / P)) o) =
    (lockError N).map fun V => wrap (2 ^ 11) (2 ^ 11 * ⌊N * P * M⌋ / (N * P) + o + V)
/-- On a uniform answer it hides each integer z in the offset, such as the encoding of an unlock string. -/
def Masks : Prop := ∀ (N : ℕ) [NeZero N] (o : ℝ) (z : ℤ), 2 ^ 11 ∣ N →
  (unif (Fine N)).map (centre N · (o + z)) = (unif (Fine N)).map (centre N · o)
end Graupel.Adaptive.Centre
