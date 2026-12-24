import MoulinCores.Statement.Profiles
import Common.Ladder.Statement.Forgery
import Quantum.Lift.Statement.Lift

/-! # Serac: adversaries with quantum calls of the hash

The theorem of proofs/serac.md treats classical calls alone. Here the adversary's gains from calls of the hash (`Common/Hops/Gains`) are the only premise on these
calls. A quantum adversary calls the hash in superposition, and its other moves are classical. Its *shadow* is the classical program with the
same distribution of moves and output (`Quantum/Statement/Model`). The statistical steps hold for all programs. Two steps read the gains: a
collision of `μ`, and the values that the simulator sets at fresh inputs. The second is in *root form*: it bounds the root of a chance.

**Model.** It is that of `Claims`: key generation, batches, all steps after the message and the noise are ideal. There is one oracle, the hash of
FIPS 204, where that theorem has five. With a further oracle the forger would have to answer it in superposition. These claims are not joined with
`Wire`, `Sampled` or `Joined`.

**The end term** is the advantage of the forger around the shadow, and `QuantumHosts` says in what sense the forger is a quantum program. It is
key-only forgery with `t` given, by a quantum circuit. `Common.Ladder.Main.keyOnlyForgery` bounds it by MLWE and by SelfTargetMSIS in the form with
two calls of the hash. The steps to the published form (`Quantum/Lift`, `oneOracle`) and to the standard's game (`Quantum/LowBits`) have terms of their
own, and no theorem here joins them. At `2^96` queries the first step adds about `2^-58`, above the floor, and it is void from `2^127` on.

**Cost.** Calls are counted, and work is not. The forger compares each query with the points that it has set, at most one for each attempt. At
`2^67` points of 832 bytes this is a scan of about `2^80` gates for each query, or `2^77` bytes of memory with quantum access. The loss in bits
below leaves this out. The term for collisions is cubic in all calls, and classical adversaries are better served by `Unforgeable`. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Common.Ladder Finset Function Classical

/-- What a step in root form makes of a chance `y`. For classical gains `x` is 0. -/
def lifted (y x e : ℝ) : ℝ := (√(y + e) + x) ^ 2
/-- The bound for the end term `y` and the two gains `x` and `e` on fresh inputs. -/
def boundAt (k : ℕ) (N : Counts) (α y x e : ℝ) : ℝ := bits 217 + N.tests * bits 166 +
  smoothFactor ^ (2 * N.tries) * Real.exp (N.tests * loss k α) * lifted (smoothFactor ^ N.tries * y) x e ^ (1 - 1 / α)

/-- **The theorem, for any gains.** The adversary makes at most `m` calls beside those of the hash, and `n` bounds the calls of honest code and
of the reduction. -/
def AnyGains : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (A : Adversary p (Bytes × Sig)) (v : Gains) (m : ℕ) (α y : ℝ),
  p.Ok → #C ≤ p.f → N.tries ≤ 2 ^ 67 → 2 ≤ α → α ≤ 1024 → v.Bounds Sum.isLeft (fun _ : Unit => A) →
  Sends Sum.isLeft (fun _ : Unit => A) m → 0 < y → let n := 64 * (m + 1)
  World.rom.nma65 true (forger N C A) + v.collide 1 n (bits 512) + bits 512 ≤ y →
  Pr (game C N A) ≤ boundAt p.k N α y (v.freshX 1 n N.tries (bits 3072)) (v.freshE 1 n N.tries (bits 3072))

/-- A quantum adversary. -/
abbrev Attacker (p : Profile) := Quantum.Attacker Unit (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply) (Bytes × Sig)

/-- **For quantum adversaries** with `q` quantum calls in `d` layers, `h` classical calls of the hash and `m` other calls. -/
def QuantumBound : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (F : Attacker p) (q d h m : ℕ) (α : ℝ),
  p.Ok → #C ≤ p.f → N.tries ≤ 2 ^ 67 → 2 ≤ α → α ≤ 1024 → F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow m →
  let n : ℝ := 64 * (m + 1); let e := (q + h + n) * N.tries * bits 3072
  Pr (game C N (F.shadow ())) ≤ boundAt p.k N α (World.rom.nma65 true (forger N C (F.shadow ())) +
    (2 * √(2 * (d + h) * (q + h)) + n) ^ 2 * (q + h + n) * bits 512 + bits 512) (√e) e

/-- **In numbers.** Let `W` bound `q`, `d`, `h` and `64 (m + 1)`. The floor and the loss are those of `InNumbers`, and the oracle terms are at most
`W³/2^504`, which is `2^-216` at `W = 2^96`. They reach 1 at `W = 2^168`. With no cap on the depth they do not lead, since a generic search among the
challenges makes the end term large near `2^113` queries. `QuantumBound` keeps the gain from a smaller depth. -/
def QuantumNumbers : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (F : Attacker p) (q d h m W : ℕ) (a : ℝ),
  p.Ok → #C ≤ p.f → N.tries ≤ 2 ^ 67 → N.tests ≤ 2 ^ 65 → F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow m →
  q ≤ W → d ≤ W → h ≤ W → 64 * (m + 1) ≤ W →
  Pr (game C N (F.shadow ())) ≤ bits 217 + N.tests * bits 166 +
    2 ^ (0.185 + a / 1024) * max (World.rom.nma65 true (forger N C (F.shadow ())) + W ^ 3 * bits 504) (bits a)

/-- The reduction `G` is code that runs the adversary `F` once, and answers a quantum call of the hash by one call or by a value that its state fixes, with no
draw and no change of state. So it keeps the `q` quantum calls in `d` layers, and adds at most `n` classical calls to the `h` of `F`. If each quantum call
of `F` is one plain query, so is each one of the circuit, or it adds a known value. In the wider class `Caps` of the bounds a call adds any function
of the answer, and `Quantum.Unrolls` turns it into two plain queries. -/
def Hosts {X α J β : Type} {R : X → Type} (F : Quantum.Attacker Unit (Bytes ⊕ X) (Two (fun _ => Out) R) α) (q d h n : ℕ)
    (G : Prog (Bytes ⊕ X) (Two (fun _ => Out) R) α → J → P β) : Prop :=
  (F.Caps Sum.isLeft 1 q d h → Quantum.Lifts (fun A => G (A ())) F (fun _ => true) (Law.Plain (fun _ => true) · 1) q d (h + n)) ∧
  ∀ enc, F.Usual Sum.isLeft enc q d h →
    Quantum.Lifts (fun A => G (A ())) F (fun _ => true) (Quantum.Known (fun _ => true) fun x => enc (.inl x)) q d (h + n)
/-- **The game, the forger and the solvers behind it are quantum programs around the adversary.** The last two are the distinguisher for MLWE and
the solver of SelfTargetMSIS that `Common.Ladder.Main.keyOnlyForgery` makes of the forger. -/
def QuantumHosts : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (F : Attacker p) (q d h m : ℕ), Sends Sum.isLeft F.shadow m →
  Hosts F q d h (4 * m + 4) (fun A (_ : Unit) => game C N A) ∧ Hosts F q d h (4 * m) (forger N C) ∧
  Hosts F q d h (4 * m + 4) (fun A => uncurry (toMlwe .rom true 55 (forger N C A))) ∧
  Hosts F q d h (4 * m + 3) fun A => uncurry (toStmsis .rom true (forger N C A))

/-- **Many keys,** in the game of `Profiles`. Let `W` bound `q`, `d`, `h` and `68 (m + 1)`. The bounds in numbers add over the keys, and the game and the forger
for each key are quantum programs around the adversary. The gain from a smaller depth and the solvers behind the forger are stated for one key alone. -/
def QuantumKeyed : Prop := ∀ (G : ℕ) (p : Fin G → Profile) (C : (g : Fin G) → Finset (p g).Party) (N : Fin G → Counts)
  (F : Quantum.Attacker Unit (Bytes ⊕ (g : Fin G) × Call (p g)) (Two (fun _ => Out) fun x => x.2.Reply) (Fin G × Bytes × Sig)) (q d h m : ℕ),
  Sends Sum.isLeft F.shadow m → let B (g : Fin G) (A : Keyed p) := forger (N g) (C g) (atKey C N g A)
  (Hosts F q d h (4 * m + 4) (fun A (_ : Unit) => gameKeyed C N A) ∧ ∀ g, Hosts F q d h (4 * m) (B g)) ∧
  ∀ (W : ℕ) (a : ℝ), (∀ g, (p g).Ok ∧ #(C g) ≤ (p g).f ∧ (N g).tries ≤ 2 ^ 67 ∧ (N g).tests ≤ 2 ^ 65) → F.Caps Sum.isLeft 1 q d h →
    q ≤ W → d ≤ W → h ≤ W → 68 * (m + 1) ≤ W → Pr (gameKeyed C N (F.shadow ())) ≤ ∑ g, (bits 217 + (N g).tests * bits 166 +
      2 ^ (0.185 + a / 1024) * max (World.rom.nma65 true (B g (F.shadow ())) + W ^ 3 * bits 504) (bits a))

end MoulinCores
