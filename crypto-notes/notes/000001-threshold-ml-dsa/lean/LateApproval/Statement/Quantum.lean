import LateApproval.Statement.Keys
import MoulinTables.Statement.Quantum

/-! # Frazil after a late approval: adversaries with quantum calls of the hash

This file goes beyond proofs/one-round-on-seeds.md, which treats classical calls alone. The adversary's gains from calls of the hash of FIPS 204 (`Common/Hops/Gains`) are the only premise on
these calls. The model, its limits and the costs of the forger are those of `MoulinTables/Statement/Quantum`: **all other oracles stay classical,** calls are
counted and work is not, and nothing here is joined with the messages, the samplers or the engine. Approvals are classical moves, and count among the `m` moves.

**Against `MoulinTables`.** Values at fresh inputs are drawn again twice: for the attempts of the signers, and for those of the simulator, which reads the true
hash at the candidates. So one root form stands around the power, and a second one under it. -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Common.Ladder Finset Function Classical Keys
open MoulinTables (Setup)
open MoulinCores (bits lifted Hosts)

/-- The bound for the end term `y`, `m` moves and the two gains `x` and `e` on fresh inputs. -/
def boundAt (s : Setup) (m : ℕ) (y x e : ℝ) : ℝ := bits 217 + bits 300 + 32 * m * bits 512 +
  lifted (s.factor * ((lifted y x e + 2 ^ 12 * (32 * m + 1) ^ 2 * bits 500) / (1 - most s.row)) ^ (1 - 1 / 256 : ℝ) +
    2 * s.tries * bits s.row.farBits + (m + 1) * bits 333 + bits 300) x e
/-- The advantage of the key-only forger around the adversary and its gate. -/
def advantage (s : Setup) (m : ℕ) (A : Announcer (profile s) s.Reply (Bytes × Sig)) : ℝ := World.rom.nma65 true (forger m s ((door s).shut A))
/-- **The theorem, for any gains.** The adversary makes at most `m` calls beside those of the hash, `n` bounds the calls of honest code and of the reduction, and
values are drawn again at up to `512 m + 16` positions. -/
def AnyGains : Prop := ∀ (s : Setup) (ν : Notion) (A : Announcer (profile s) s.Reply (Bytes × Sig)) (v : Gains) (m : ℕ) (y : ℝ), s.Ok →
  v.Bounds Sum.isLeft (fun _ : Unit => A) → Sends Sum.isLeft (fun _ : Unit => A) m → let n := 2 ^ 22 * (m + 1)
  let x := v.freshX 1 n (512 * m + 16) (bits 500); let e := v.freshE 1 n (512 * m + 16) (bits 500)
  0 ≤ x → advantage s m A + bits 300 + v.collide 1 n (bits 512) + bits 512 ≤ y → Pr (game ν s A) ≤ boundAt s m y x e

/-- A quantum adversary that also gives approvals. -/
abbrev Attacker (s : Setup) := Quantum.Attacker Unit (Bytes ⊕ Call s) (Two (fun _ => Out) (Reply s)) (Bytes × Sig)
/-- **For quantum adversaries** with `q` quantum calls in `d` layers, `h` classical calls of the hash and `m` other calls. -/
def QuantumBound : Prop := ∀ (s : Setup) (ν : Notion) (F : Attacker s) (q d h m : ℕ), s.Ok → F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow m →
  let n : ℝ := 2 ^ 22 * (m + 1); let e := (q + h + n) * (512 * m + 16) * bits 500
  Pr (game ν s (F.shadow ())) ≤ boundAt s m (advantage s m (F.shadow ()) + bits 300 +
    (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512) (√e) e
/-- The bound in numbers for the advantage `x`, where `W` bounds all counts of calls. -/
def numbersAt (s : Setup) (W m : ℕ) (a x : ℝ) : ℝ := bits 217 + bits 298 + (m + 1) * bits 332 + W * (m + 1) * bits 467 +
  2.001 * s.tries * bits s.row.farBits + 2 ^ (extra s.row + a / 256) * max (x + W ^ 3 * bits 504 + bits 300) (bits a)
/-- **In numbers.** Let `W` bound `q`, `d`, `h` and `2^22 (m + 1)`. The loss is that of `numbers`, and the floor is about `2^-94` at `2^65` attempts on rows 3 and 2s. All terms for
oracles under the power are at most `W³/2^504`, which is `2^-216` at `W = 2^96`, where `m` is under `2^74`, and 1 at `2^168`. In moves alone it passes `2^-94` near `m = 2^115`, is `2^-54`
at `2^128` and 1 at `2^146`. With no cap on the depth these terms do not lead, since a generic search among the challenges makes the end term at least about `q d 2^-225`: `2^-33` at
`q = d = 2^96`, and large near `2^113` queries. The floor `2^-94` leads only for `q d` under about `2^131`. -/
def QuantumNumbers : Prop := ∀ (s : Setup) (ν : Notion) (F : Attacker s) (q d h m W : ℕ) (a : ℝ), s.Ok → F.Caps Sum.isLeft 1 q d h →
  Sends Sum.isLeft F.shadow m → q ≤ W → d ≤ W → h ≤ W → 2 ^ 22 * (m + 1) ≤ W →
  Pr (game ν s (F.shadow ())) ≤ numbersAt s W m a (advantage s m (F.shadow ()))
/-- **The bound in numbers ends in the lattice problems,** with SelfTargetMSIS in the form with two calls of the hash. The distinguisher for MLWE calls the hash in superposition,
and the step that removes this oracle (`Quantum.Unaided`, for capped lengths or with a PRF) is not joined. Nor is the step to the published form, which adds about `2^-58` at `2^96`
queries, above the floor. -/
def QuantumLattices : Prop := ∀ (s : Setup) (ν : Notion) (F : Attacker s) (q d h m W : ℕ) (a : ℝ), s.Ok → F.Caps Sum.isLeft 1 q d h →
  Sends Sum.isLeft F.shadow m → q ≤ W → d ≤ W → h ≤ W → 2 ^ 22 * (m + 1) ≤ W → let B := forger m s ((door s).shut (F.shadow ()))
  Pr (game ν s (F.shadow ())) ≤ numbersAt s W m a (World.rom.mlwe65 (toMlwe .rom true 55 B) + World.rom.stmsis65 (toStmsis .rom true B))
/-- **The game, the forger and the solvers behind it are quantum programs around the adversary.** -/
def QuantumHosts : Prop := ∀ (s : Setup) (ν : Notion) (F : Attacker s) (q d h m : ℕ), Sends Sum.isLeft F.shadow m →
  let B (A : Announcer (profile s) s.Reply (Bytes × Sig)) := forger m s ((door s).shut A)
  Hosts F q d h (544 * m + 4) (fun A (_ : Unit) => game ν s A) ∧ Hosts F q d h (544 * m) B ∧
  Hosts F q d h (544 * m + 4) (fun A => uncurry (toMlwe .rom true 55 (B A))) ∧ Hosts F q d h (544 * m + 3) fun A => uncurry (toStmsis .rom true (B A))
/-- **Many keys.** Let `W` bound `q`, `d`, `h` and `2^23 (m + 1)`. The bounds in numbers add over the keys, and the game and the forger for each key are quantum programs
around the adversary. At `W = 2^96`, `m` is under `2^73`. The gain from a smaller depth and the solvers behind the forger are stated for one key alone. -/
def QuantumKeyed : Prop := ∀ (G : ℕ) (s : Fin G → Setup) (ν : Notion)
  (F : Quantum.Attacker Unit (Bytes ⊕ (g : Fin G) × Call (s g)) (Two (fun _ => Out) fun x => Reply (s x.1) x.2) (Fin G × Bytes × Sig)) (q d h m : ℕ),
  Sends Sum.isLeft F.shadow m →
  (Hosts F q d h (544 * m + 4) (fun A (_ : Unit) => gameKeyed s ν A) ∧
    ∀ g, Hosts F q d h (544 * m) fun A => forger m (s g) ((door (s g)).shut (atKey s g A))) ∧
  ∀ (W : ℕ) (a : ℝ), (∀ g, (s g).Ok) → F.Caps Sum.isLeft 1 q d h → q ≤ W → d ≤ W → h ≤ W → 2 ^ 23 * (m + 1) ≤ W →
    Pr (gameKeyed s ν (F.shadow ())) ≤ ∑ g, numbersAt (s g) W m a (advantage (s g) m (atKey s g (F.shadow ())))

end LateApproval
