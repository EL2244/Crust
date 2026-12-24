import Rime.Estimates.Repair.Proof.JoinSpecCd
import Rime.Estimates.Repair.Statement.Claims
/-! # Suites 7 and 11: the claims on the game with the specification's checks, on bytes

bytes reads SHAKE256 as one random function on byte strings, and both also reads SHAKE128 under ExpandA. The bounds
stand on both alone. There the adversary gets the bytes of SHAKE256 that the protocol reads at an input, then zeros.
No claim joins whole streams of SHAKE256 with SHAKE128. Moves stay typed values, and the suite byte is free. The win
on the challenge hash is not bounded here, and Statement.Numbers gives the numbers, for classical adversaries alone.
Each solver sorts byte strings by Coding.sort, which is written by choice on public bytes. The problems and premises
are those of Statement.Claims. -/
open Rime.Estimates.Repair.Whole
noncomputable section
namespace Rime.Estimates.Repair.Plain
open Rime.Estimates.Bound
variable [Caps]
open Classical Finset Shared.Games Common
open Rime.Estimates.Keygen (Pos)
variable {G : Setting} {T : Signer G} (C : Whole.Coding T)
/-- How the game answers on bytes: a move by the game's own steps, which read the hash through the coding C. -/
def onBytes (whole : Bool) : (x : Whole.Ask C) → State T → Prog Whole.Hash (Whole.Hash.Ans C.L) (x.Reply × State T)
  | .send x _, s => (answer x s).via C.text
  | x, s => Whole.answer C whole x s
/-- The game with SHAKE256 on bytes. If whole holds, a call shows the whole stream. -/
def bytes (whole : Bool) (c : Win) : Game (Party G → Option G.W.identity.VK) (Whole.Ask.Reply (C := C)) (Forgery G) :=
  { Whole.game C whole (Repair.game T c).last with host := fun x s => Hop.lower (onBytes C whole x s) }
/-- The game on both hashes, where a call of SHAKE256 shows the bytes that the protocol reads. -/
def both (c : Win) := Wide.widen (bytes C false c) (Wide.Bare C) (Wide.bytes C)
namespace Bytes
/-- Dropping the six checks costs at most zero, on bytes and on both hashes. -/
def Rare : Prop := EachFlags fun ρ W _ _ _ => ∀ w : Encoding.Wire (Masked.setting ρ W), Whole.Wired w "rime/flags-65/" →
  let C := codeFlags w; ∀ c v N,
  (∀ whole A, v.Bounds Whole.Ask.isOra A → Sends Whole.Ask.isOra A N →
    (bytes C whole c).chance A ≤ (Whole.game C whole (Repair.game _ c).last).chance A + zero W v N) ∧
  ∀ A, v.Bounds (Wide.Ask.isOra Whole.Ask.isOra) A → Sends (Wide.Ask.isOra Whole.Ask.isOra) A N →
    (both C c).chance A ≤ (Wide.both C (Repair.game _ c).last).chance A + zero W v N
variable (p : Wide.Route)
/-- For adversaries and gains that meet P, each of the three wins on both hashes is at most the terms on typed oracles at
the program that toWide makes, with the price of inputs that begin like a prefix, of streams of SHAKE128 that run out,
and of zero outputs. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachFlags fun ρ W C' ld x => ∀ wire A v N, Whole.Wired wire "rime/flags-65/" → P (Wide.Ask.isOra Whole.Ask.isOra) A v →
    Sends (Wide.Ask.isOra Whole.Ask.isOra) A N → ∀ c,
    let C := codeFlags wire; let w := Rest.Share.work ρ; let n := Keygen.calls (Masked.setting ρ W) w N; let B := (Wide.toWide C).run A
    (both C c).chance A ≤ Wide.hidden v (30 * n) (Wide.whole p _ w C' ld (Wide.restFlags C' x) c B v N +
      Whole.heading ((Wide.toMat _).run B) (v.under (· + 1) 0) (2 * n)) + zero W v N
/-- The bound for any gains that the program meets. -/
def Bound : Prop := Each p fun o A v => Pos v ∧ v.Bounds o A
/-- The bound for a classical program with at most q calls of the two hashes. -/
def Counted : Prop := Each p fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
/-- The bound for an adversary with q quantum calls in d layers and h classical calls, on the chance of its shadow. -/
def Quantum : Prop := Each p fun {I Q α R} o A v =>
  ∃ (F : Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- A call of a hash is answered as in the inner game on bytes, where it is one call at the same input (Wide.Host). -/
def Host : Prop := ∀ G (T : Signer G) (C : Whole.Coding T) c,
  (∀ whole z s, (bytes C whole c).host (.hash z) s = (Whole.game C whole (Repair.game T c).last).host (.hash z) s) ∧
  (∀ y s, (both C c).host (.x y) s = (Wide.both C (Repair.game T c).last).host (.x y) s) ∧
  ∀ z h s, (both C c).host (.send (.hash z) h) s = (Wide.both C (Repair.game T c).last).host (.send (.hash z) h) s
/-- The bounds on a route through key generation. -/
def Through : Prop := Bound p ∧ Counted p ∧ Quantum p
/-- The game answers a call by one call, the step from bytes to typed calls names its quantum adversary (Lifts), and the
solvers below it, but the key-only forger (End.Rows) and the program of slip, are quantum programs with counted calls (Rows). -/
def Solvers : Prop := Wide.Host ∧ Wide.Rows p ∧ Wide.Lifts
/-- The bounds and the solvers on both routes. -/
def Claims : Prop := Rare ∧ Host ∧ Through Wide.tested ∧ Through Wide.digested ∧ Solvers Wide.tested ∧ Solvers Wide.digested
end Bytes
end Rime.Estimates.Repair.Plain
