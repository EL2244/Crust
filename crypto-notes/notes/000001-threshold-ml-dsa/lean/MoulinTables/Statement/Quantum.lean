import MoulinTables.Statement.Keys
import MoulinCores.Statement.Quantum

/-! # Frazil: adversaries with quantum calls of the hash

The theorem of proofs/frazil.md treats classical calls alone. Here the adversary's gains from calls of the hash of FIPS 204 (`Common/Hops/Gains`) are the only premise on these
calls, as in `MoulinCores/Statement/Quantum`, which explains shadows, the root form, `Hosts`, the end term and the steps that lead on from it.

**Model.** It is that of `Claims` and `Two/Claims`. **All other oracles stay classical.** Calls of `H₊` and looks at items, which stand for calls of `F` and
`H'`, are moves of the game, counted in `m`. A quantum search for the coin of a list or for an item with a large known error is not covered. These claims are not
joined with the messages, the samplers or the engine. Section 5 of proofs/frazil-adaptive.md bounds the whole signer, for one profile, a fixed turn of garblers
and streams of their own for each value of a name, with all oracles in
superposition. With the advantages put to zero it finds `2^-86.3` at `2^96` queries in depth `2^64`, led by the checks, keys and shut values of engine and
messages, which lie outside this model.
That term grows with queries times depth, and is larger at the depth `2^96` that `W = 2^96` admits below.

**Against three and two rounds with classical calls.** The step that sets values at fresh inputs comes first, so its root form stands around the power.

**Cost.** Calls are counted, and work is not. The forger compares each query with the points that it has set, at most 256 for each complete list.
At `2^65` lists these are `2^73` points of 832 bytes, so a scan of about `2^86` gates for each query, or `2^83` bytes of memory with quantum access. The loss in
bits leaves this out. The step to the published form of SelfTargetMSIS is not joined, and adds about `2^-58` at `2^96` queries. The term for collisions is
cubic in all calls and moves, and classical adversaries are better served by `Unforgeable`. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Common.Ladder Finset Function Classical
open MoulinCores (bits lifted Hosts)

/-- The bound for the end term `y`, `m` moves and the two gains `x` and `e` on fresh inputs. -/
def Setup.boundAt (s : Setup) (m : ℕ) (y x e : ℝ) : ℝ := bits 217 + bits 300 + 32 * m * bits 512 +
  lifted (s.factor * y ^ (1 - 1 / 256 : ℝ) + 2 * s.tries * bits s.row.farBits + (m + 1) * bits 333 + bits 300) x e
/-- **The theorem, for any gains.** The adversary makes at most `m` calls beside those of the hash, `n` bounds the calls of honest code and of the
reduction, and values are set at up to `512 m + 16` positions. -/
def AnyGains : Prop := ∀ (s : Setup) (A : s.Adversary) (v : Gains) (m : ℕ) (y : ℝ), s.Ok → v.Bounds Sum.isLeft (fun _ : Unit => A) →
  Sends Sum.isLeft (fun _ : Unit => A) m → 0 < y → let n := 2 ^ 18 * (m + 1)
  World.rom.nma65 true (s.forger A) + v.collide 1 n (bits 512) + bits 512 ≤ y →
  Pr (s.game A) ≤ s.boundAt m y (v.freshX 1 n (512 * m + 16) (bits 500)) (v.freshE 1 n (512 * m + 16) (bits 500))

/-- A quantum adversary. -/
abbrev Setup.Attacker (s : Setup) := Quantum.Attacker Unit (Bytes ⊕ s.Call) (Two (fun _ => Out) s.Reply) (Bytes × Sig)
/-- **For quantum adversaries** with `q` quantum calls in `d` layers, `h` classical calls of the hash and `m` other calls. -/
def QuantumBound : Prop := ∀ (s : Setup) (F : s.Attacker) (q d h m : ℕ), s.Ok → F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow m →
  let n : ℝ := 2 ^ 18 * (m + 1); let e := (q + h + n) * (512 * m + 16) * bits 500
  Pr (s.game (F.shadow ())) ≤ s.boundAt m (World.rom.nma65 true (s.forger (F.shadow ())) +
    (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512) (√e) e
/-- The bound in numbers for the advantage `x`, where `W` bounds all counts of calls. -/
def Setup.numbers (s : Setup) (W m : ℕ) (a x : ℝ) : ℝ := bits 217 + bits 298 + (m + 1) * bits 332 + W * (m + 1) * bits 467 +
  2.001 * s.tries * bits s.row.farBits + 2 ^ (s.extra + a / 256) * max (x + W ^ 3 * bits 504) (bits a)
/-- **In numbers.** Let `W` bound `q`, `d`, `h` and `2^18 (m + 1)`. The far end and the loss are those of `InNumbers`, so the floor is `2^-94` at `2^65` attempts on rows 3
and 2s. The term for collisions is at most `W³/2^504`, which is `2^-216` at `W = 2^96`, where `m` is under `2^78`, and 1 at `2^168`. In moves alone it passes `2^-94` near
`m = 2^119`, is `2^-66` at `2^128` and 1 at `2^150`. With no cap on the depth, a generic search among the challenges makes the end term large near `2^113` queries. -/
def QuantumNumbers : Prop := ∀ (s : Setup) (F : s.Attacker) (q d h m W : ℕ) (a : ℝ), s.Ok → F.Caps Sum.isLeft 1 q d h →
  Sends Sum.isLeft F.shadow m → q ≤ W → d ≤ W → h ≤ W → 2 ^ 18 * (m + 1) ≤ W →
  Pr (s.game (F.shadow ())) ≤ s.numbers W m a (World.rom.nma65 true (s.forger (F.shadow ())))
/-- **The game, the forger and the solvers behind it are quantum programs around the adversary.** -/
def QuantumHosts : Prop := ∀ (s : Setup) (F : s.Attacker) (q d h m : ℕ), Sends Sum.isLeft F.shadow m →
  Hosts F q d h (544 * m + 4) (fun A (_ : Unit) => s.game A) ∧ Hosts F q d h (544 * m) s.forger ∧
  Hosts F q d h (544 * m + 4) (fun A => uncurry (toMlwe .rom true 55 (s.forger A))) ∧
  Hosts F q d h (544 * m + 3) fun A => uncurry (toStmsis .rom true (s.forger A))
/-- **Many keys.** Let `W` bound `q`, `d`, `h` and `2^19 (m + 1)`. The bounds in numbers add over the keys, and the game and the forger for each key are quantum
programs around the adversary. The gain from a smaller depth and the solvers behind the forger are stated for one key alone. -/
def QuantumKeyed : Prop := ∀ (G : ℕ) (s : Fin G → Setup)
  (F : Quantum.Attacker Unit (Bytes ⊕ (g : Fin G) × (s g).Call) (Two (fun _ => Out) fun x => (s x.1).Reply x.2) (Fin G × Bytes × Sig)) (q d h m : ℕ),
  Sends Sum.isLeft F.shadow m → let B (g : Fin G) (A : Keyed s) := (s g).forger (atKey s g A)
  (Hosts F q d h (544 * m + 4) (fun A (_ : Unit) => gameKeyed s A) ∧ ∀ g, Hosts F q d h (544 * m) (B g)) ∧
  ∀ (W : ℕ) (a : ℝ), (∀ g, (s g).Ok) → F.Caps Sum.isLeft 1 q d h → q ≤ W → d ≤ W → h ≤ W → 2 ^ 19 * (m + 1) ≤ W →
    Pr (gameKeyed s (F.shadow ())) ≤ ∑ g, (s g).numbers W m a (World.rom.nma65 true (B g (F.shadow ())))

end MoulinTables
