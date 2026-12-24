import MoulinTables.Statement.Claims
import Common.KeyOnly.Statement.Released
import Common.Ladder.Statement.Forgery

/-! # Frazil after a late approval: what both simulators share, and the bound

A simulator of `Common/KeyOnly/Statement/Released` opens an attempt on a message, reads the true hash at its candidates and names values to write over them.
Here an attempt has a hidden bit `b⁺`, which is 1 with the chance `p̄₀`. Only an attempt with `b⁺ = 1` can pass, and the hash is written only at its live position.

**Against Theorem 26.** The route is that of Theorem 26 (a) in proofs/resets-lift-seeds-options.md. All positions of a complete list are opened at once, and the 16 values
that were drawn at Commit are written, as in `MoulinTables`. Sixteen writes are not the one write of form (A4) in proofs/key-only.md, so these
simulators do not serve the strong notion. The terms outside
the power are those of `MoulinTables`. Under the power stand collisions of `μ` and fresh and shared points, which Theorem 26 (a) pays outside it, and matrices that do not spread
the candidates. They read `n = h + 2^22 (m + 1)` for `h` calls of the hash and `m` other moves, and are about `2^-211` at `h = m = 2^128`. -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical
open MoulinTables
open MoulinCores (Chal bits smoothFactor)
variable {p : Profile}

/-- `p̄₀ = exp(-Λ)`, the largest chance of a pass. -/
def most (r : Row) : ℝ := Real.exp (-r.level)
/-- The private data of an opening: the shift, and the values to write, if any. -/
abbrev Side := Plus × Option (Fin 16 → Out)
/-- Code that opens attempts and calls the hash at commitment hashes. -/
abbrev Opens := Prog (KeyOnly.Ask Side) KeyOnly.Ask.Ans
/-- The first admitted challenge among 16 values of the hash. -/
def picked (o : Fin 16 → Out) : Opens (Option Chal) := firstAdmitted <$> each 16 fun j =>
  sampleInBall <$> call (R := KeyOnly.Ask.Ans) (KeyOnly.Ask.ball (S := Side) fun i => o j (i.castLE (by norm_num)))
/-- Opens a position on a fresh shift, with the values `v` to write. It gives the shift and the pick. -/
def opens (A : Mat) (l : Listing p) (x : Position) (v : Option (Fin 16 → Out)) : Opens (Option (Plus × Option Chal)) := do
  match ← call (R := KeyOnly.Ask.Ans) (KeyOnly.Ask.attempt l.msg ((fun y => (List.ofFn (p.candidate A x.commit y), y, v)) <$> unif Plus)) with
  | none => pure none
  | some ((o : Opened), y, _) => (fun c => some (y, c)) <$> picked fun j => (o[j.val]?.map Prod.snd).getD 0
/-- The values to write at the candidates. -/
def writes (s : Side) (o : Opened) : Opened := s.2.elim [] fun v => List.zipWith (fun e y => (e.1, y)) o (List.ofFn v)
/-- The caps of the forger for `m` moves. It reads the first two alone. -/
def caps (m : ℕ) : Caps := ⟨512 * m + 16, 16, bits 500⟩

/-- The terms beside the advantage, under the power. -/
def added (h m : ℕ) : ℝ := let n : ℝ := h + 2 ^ 22 * (m + 1); n ^ 2 * bits 512 + n * (m + 1) * bits 490 + bits 300
/-- The bound for `Q` attempts and the advantage `x` in key-only forgery, at the order 256. -/
def bound (r : Row) (Q h m : ℕ) (x : ℝ) : ℝ :=
  r.floor Q h m + smoothFactor ^ (3 * Q) * Real.exp (Q * r.loss) * ((x + added h m) / (1 - most r)) ^ (1 - 1 / 256 : ℝ)
/-- The loss in bits, beside `a/256`. It is 1.28 above that of `MoulinTables`. -/
def extra : Row → ℝ | .three => 1.47 | _ => 1.49
/-- The bound in numbers. Beside the floor, the end term is raised by at most `extra + a/256` bits from `2^-a` on, so by 1.99 at `a = 128` and 2.24 at `a = 192`. On
rows 3 and 2s the floor holds `2^-159` for each attempt, so `2^-94` at `2^65` attempts. There `2^-128` lies under it from `2^31` attempts on, and `2^-192` from one attempt on. `Q`
also counts the attempts of lists that are never approved. On rows 2 and 2f the floor is under `2^-204` for `h` and `m` up to `2^128`. -/
def numbers (r : Row) (Q h m : ℕ) (a x : ℝ) : ℝ := r.floor Q h m + 2 ^ (extra r + a / 256) * max (x + added h m) (bits a)
/-- The chance `y` meets both forms of the bound, beside the term `e`. -/
def Within (y e : ℝ) (r : Row) (Q h m : ℕ) (x : ℝ) : Prop := y ≤ e + bound r Q h m x ∧ ∀ a, y ≤ e + numbers r Q h m a x

/-- **The figures:** `π₀ > 0.412` on each row, the bound in numbers up to `2^65` attempts, and the added terms. -/
def Figures : Prop := (∀ r, 0.412 < 1 - most r) ∧ (∀ r Q h m a x, Q ≤ 2 ^ 65 → 0 ≤ x → bound r Q h m x ≤ numbers r Q h m a x) ∧
  ∀ h m, h ≤ 2 ^ 128 → m ≤ 2 ^ 128 → added h m ≤ bits 210
/-- **The floors,** and the added terms at the counts on messages for `h = m = 2^128`. -/
def Floors : Prop := (∀ r ∈ [Row.three, .twoSmall], ∀ (Q : ℕ) h m, Q * bits 159 ≤ r.floor Q h m) ∧
  (∀ r ∈ [Row.two, .twoFine], r.floor (2 ^ 65) (2 ^ 128) (2 ^ 128) ≤ bits 204 ∧ r.floor (2 ^ 65) (1089 * 2 ^ 128) (49 * 2 ^ 128) ≤ bits 199) ∧
  added (545 * 2 ^ 128) (33 * 2 ^ 128) ≤ bits 200 ∧ added (1089 * 2 ^ 128) (49 * 2 ^ 128) ≤ bits 199
/-- **Each bound of the shape `Within` ends in the lattice problems,** at the two solvers of `MoulinTables/Statement/Lattices`, with the limits named there. These are the
bounds for one key over the ideal steps, on messages and on the engine with exact noise. The step to the published SelfTargetMSIS is not joined. It adds `(n + 2)² 2^-384` for `n`
calls of the solver: with the counts of `Fine` and `h = m = 2^128` about `2^-110` over the ideal steps, `2^-107.8` and `2^-106.7` on messages, and on the engine `2^-123.2` at the caps of `EngineNumbers` and `2^-107.8` at `2^128` for each count. -/
def ToLattices : Prop := ∀ y e r Q h m (B : Public → P (Bytes × Sig)), Within y e r Q h m (World.rom.nma65 true B) →
  Within y e r Q h m (World.rom.mlwe65 (Ladder.toMlwe .rom true 55 B) + World.rom.stmsis65 (Ladder.toStmsis .rom true B))

end LateApproval
