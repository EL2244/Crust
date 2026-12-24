import Common.Hops.Statement.ExpandA
import Common.Hops.Statement.Reduction
/-! # The price of streams that run out

A bound for a game with an oracle for whole matrices carries over to the game on streams of SHAKE128. As long as no stream
runs out the two games are equal, and a uniform stream runs out with probability below `2^-1400`. The price is one use of
hiding (`plusShort`), for classical and for quantum adversaries, and the reduction makes two calls for each call. Only this
direction is stated, from whole matrices to streams. -/
noncomputable section
namespace Common.ExpandA
open Classical Function Hop
variable {I Q α Z : Type} {R : Q → Type} {V : Z → Type}

/-- The bound `x` after one use of hiding on the streams that run out, where honest code makes `n` calls of SHAKE128. -/
def plusShort (v : Gains) (n : ℕ) (x : ℝ) : ℝ := (√(x + v.hideE 1 n (1 / 2 ^ 1400)) + v.hideX 1 n (1 / 2 ^ 1400)) ^ 2
/-- The oracles `V`, with a table of whole matrices beside them. -/
abbrev Apart (V : Z → Type) : Rho ⊕ Z → Type := Two (fun _ => Mat) V
/-- A matrix is computed from streams, and all else is forwarded. -/
def expands : (y : Rho ⊕ Z) → Prog (Spot ⊕ Z) (With V) (Apart V y) | .inl rho => expandA shake rho | .inr z => .ask (.inr z) .ret
/-- The shape that the first game must have. The map `σ` sorts the game's oracle calls into calls for a matrix and all
others. -/
structure Slots (Γ : Game I R α) (o : Q → Bool) (ok : Q → Prop) (τ : (z : Γ.Z) → Prog (Spot ⊕ Γ.Z) (With Γ.V) (Γ.V z))
    (ask : Rho → Q) (read : (rho : Rho) → R (ask rho) → Mat) (σ : (z : Γ.Z) → Prog (Rho ⊕ Γ.Z) (Apart Γ.V) (Γ.V z)) (w : ℕ) : Prop where
  count : ∀ z, Countable (Γ.V z)
  some : Nonempty Γ.σ
  /-- The game on streams reads as `σ` does, with each matrix computed. -/
  through : ∀ z, τ z = (σ z).via expands
  /-- Sorting changes no distribution, so the game's matrices are uniform and independent of its other oracles. -/
  law : ∀ (β : Type) (p : Prog Γ.Z Γ.V β), lazy (laws (fun _ => unif Mat) Γ.ν) (p.via σ) (fun _ => none) = lazy Γ.ν p fun _ => none
  /-- The call `ask ρ` returns the matrix of `ρ` and keeps the state. -/
  asks : ∀ rho s, ∃ back : Mat → R (ask rho), (raise (Γ.host (ask rho) s)).via σ = .ask (.inl rho) (fun A => .ret (back A, s)) ∧ ∀ A, read rho (back A) = A
  /-- Each other oracle call of the adversary is one call at a point that is no matrix, and keeps the state. -/
  plain : ∀ c s, ok c → o c → ∃ (z : Γ.Z) (m : Γ.V z → R c), (raise (Γ.host c s)).via σ = .ask (.inr z) fun r => .ret (m r, s)
  /-- The first step, the answer to a message and the last step each read at most `w` matrices. -/
  first : Law.Calls Sum.isLeft ((raise (Γ.first ())).via σ) w
  host : ∀ c s, ¬ o c → Law.Calls Sum.isLeft ((raise (Γ.host c s)).via σ) w
  last : ∀ a s, Law.Calls Sum.isLeft ((raise (Γ.last a s)).via σ) w

/-- If the reduction wins the first game with probability at most `x`, then an adversary that sends `N` messages wins the
game on streams with probability at most `plusShort … x`. -/
def Lifts : Prop := ∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) o ok τ ask read σ w A (v : Gains) N,
  Slots Γ o ok τ ask read σ w → v.Bounds (Ask.isOra o) A → Sends (Ask.isOra o) A N →
  ∀ x, Γ.chance ((narrow I R α ok ask read).run A) ≤ x → (widen Γ ok τ).chance A ≤ plusShort v (30 * (w * (N + 2))) x
/-- The reduction gains what the adversary gains with one more call for each call, and sends as many messages. -/
def Passes : Prop := ∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool) ok ask read A (v : Gains) N, (∀ rho, o (ask rho)) →
  v.Bounds (Ask.isOra o) A → Sends (Ask.isOra o) A N →
  let B := (narrow I R α ok ask read).run A; (v.under (· + 1) 0).Bounds o B ∧ Sends o B N
/-- The reduction is a quantum algorithm around the adversary: two calls for an oracle call, none of its own, a private oracle
that is uniform on `Full`, and four calls for a slot in the usual model. -/
def Cheap : Prop := ∀ (I Q α : Type) (R : Q → Type) [Nonempty α] (o : Q → Bool) ok ask read, (∀ rho, o (ask rho)) → Small o R →
  let L := narrow I R α ok ask read
  Reduction L (Ask.isOra o) o L.run (fun _ => ()) (fun _ => True) (narrowAns ask read) [Full] 2 0 4
/-- The price in numbers: a sum for a classical adversary with `k` oracle calls, and at most `2^-440` for a quantum one with up
to `2^256` calls and layers. -/
def Price : Prop := (∀ (k n : ℕ) (x : ℝ), 0 ≤ x → plusShort (Gains.counted k) n x = x + (k + n) / 2 ^ 1400) ∧
  ∀ (k d h n : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → k ≤ 2 ^ 256 → d ≤ 2 ^ 256 → n + h ≤ 2 ^ 262 →
    plusShort (Gains.quantum k d h) n x ≤ x + 1 / 2 ^ 440
/-- Control: the game on streams can be won. Let `lift` forward each call that `ok` admits, and answer a call for a matrix as the
game does, from 30 calls of SHAKE128. Then a probability above zero in the first game stays above zero here, through `lift`.
No bound on its size is stated. -/
def Carries : Prop := ∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) o ok τ ask read σ w, Slots Γ o ok τ ask read σ w →
  ∀ lift : (c : Q) → Prog (Ask ok) (Ask.Reply R) (R c), (∀ c, (∃ h, lift c = .ask (.send c h) .ret) ∨ ∃ rho, ask rho = c) →
  (∀ rho back s, (raise (Γ.host (ask rho) s)).via σ = .ask (.inl rho) (fun A => .ret (back A, s)) →
    (∀ A, read rho (back A) = A) → lift (ask rho) = back <$> expandA (fun p => .ask (.x p) .ret) rho) →
  ∀ B : I → Prog Q R α, 0 < Γ.chance B → 0 < (widen Γ ok τ).chance fun i => (B i).via lift
end Common.ExpandA
