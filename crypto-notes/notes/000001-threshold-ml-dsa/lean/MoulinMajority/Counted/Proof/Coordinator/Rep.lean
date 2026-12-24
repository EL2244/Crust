import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Counted.Cheaters
import MoulinMajority.Counted.Proof.Programs.AlgTab
import MoulinMajority.Counted.Proof.Programs.Port
import MoulinMajority.Proof.Packed.Base
open Cost MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.OnBytes (Play Question Aim End)
open MoulinMajority.Approvals (Report)
variable {G : Setup}

class Searches (E : Library) (z : outParam (ℕ → Search G)) (b ψ : outParam ℕ) : Prop where
  cover : ∀ (i : ℕ) (l : List (Finset (Party G))) (n : ℤ), (code i).size ≤ b → (code (l, n)).size ≤ 2 ^ 25 → Spare l n →
    Ev E (code (i, l, n)) ((z i).cover l n) (fun a w => w = code a) (.box 14) ψ
  pairs : ∀ (i : ℕ) (U : Finset (Party G)) (l : List (Finset (Party G))), (code i).size ≤ b → (code (U, l)).size ≤ 2 ^ 25 → Near l →
    Ev E (code (i, U, l)) ((z i).pairs U l) (fun a w => w = code a) (.box 15) ψ

def seatsOn (ρ n : ℕ) : _root_.Cost.Rep (List (Party G)) := fun l w => many cnt n l w ∧ ∀ j ∈ l, j ∈ G.members ρ
def pairsOn (ρ n : ℕ) : _root_.Cost.Rep (List (Finset (Party G))) := fun l w => many seatSet n l w ∧ ∀ e ∈ l, #e = 2 ∧ e ⊆ G.members ρ
def found (ρ : ℕ) : _root_.Cost.Rep (Finding G) := fun y w => ∃ a b c d, w = tuple [a, b, c, d] ∧ seatsOn ρ 128 y.blamed a ∧
  pairsOn ρ (2 ^ 14) y.disputes b ∧ seatsOn ρ 128 y.silent c ∧ y.silent.Nodup ∧ maybe (table vals) y.misfit d
def planner (ρ : ℕ) : _root_.Cost.Rep (Selector G) := fun p w => ∃ a b c d e f,
  w = tuple [a, b, c, d, e, code p.wide, code p.stuck, code p.failed, f] ∧ (seatsOn ρ 128 p.blamed a ∧ p.blamed.Nodup) ∧
  (seatsOn ρ 128 p.queue b ∧ p.queue.Nodup) ∧ (seatsOn ρ 128 p.suspects c ∧ p.suspects.Nodup) ∧
  (pairsOn ρ (2 ^ 13) p.disputes d ∧ p.disputes.Nodup) ∧ pairsOn ρ 64 p.matched e ∧ seatsOn ρ 128 p.allowed f ∧ p.allowed.Pairwise (· < ·)
def account (N : ℕ) : _root_.Cost.Rep (ByteBlame.Account G) := fun y w => ∃ a b c d e, w = tuple [a, b, c, d, e] ∧ record y.1.1 a ∧
  planner y.1.1.committee y.1.2.1 b ∧ many (_root_.Cost.both (seatsOn y.1.1.committee 128) (found y.1.1.committee)) N y.1.2.2.1.reverse c ∧
  table (sized 2) (· ∈ y.1.2.2.2) d ∧ many (sized 520) N y.2.reverse e
def ended (b N : ℕ) : _root_.Cost.Rep (End G) := _root_.Cost.both (sized b) (_root_.Cost.both (maybe (account N)) any)

variable (z : ℕ → Search G) (b β N : ℕ) (φ : Fees)
def wide (G : Setup) (N : ℕ) : ℕ := 2 ^ 48 + 2 ^ 10 * G.n + 2 ^ 16 * N
def playPort : Port (Play G) Play.Reply where
  call
    | .inl (.inl w), u => u = .inl (code (.inr (.inl w) : Call G)) ∧ (code (.inr (.inl w) : Call G)).size ≤ b
    | .inl (.inr x), u => u = .inl (pair (num 0) (code x)) ∧ ¬ x.isOra ∧ (code x).size ≤ b
    | .inr a, u => ∃ a' : CorruptReply G, a = a'.up z ∧ u = .inl (code (.inr (.inr a') : Call G)) ∧
        (code (.inr (.inr a') : Call G)).size ≤ b ∧ ¬ Wide (.inr (.inr a'))
  reply | .inl (.inl _) => sized (α := Option Unit) 8 | .inl (.inr x) => (realPort b φ).reply x
        | .inr _ => sized (α := Option (Question G)) (wide G N)
  fee _ := φ.move
def realCall : _root_.Cost.Rep (ByteMove G) := fun x w => w = pair (num (if x.isOra then 0 else 2)) (code x) ∧ match x with
  | .ora (.tie ..) | .fn (.prf ..) => False | .fn (.g ..) => (code x).size ≤ 2 ^ 14
  | .ora _ | .fn _ => (code x).size ≤ big β | _ => (code x).size ≤ β
def realReply : (x : ByteMove G) → _root_.Cost.Rep x.Reply
  | .ora y => oraReply y | .fn f => funReply f | .committee .. => sized (2 ^ 38) | .outside .. => sized (2 ^ 38)
  | .start .. => sized (2 ^ 38) | .reply .. => sized (2 ^ 38) | .abort _ => sized (2 ^ 38) | .sign .. => sized (2 ^ 38)
  | .hedge .. => sized (2 ^ 38) | .refused .. => sized (2 ^ 38)
def realFee : ByteMove G → ℕ | .fn (.g ..) => φ.sec | .ora _ | .fn _ => φ.ora | _ => φ.move
def wiredPort : Port (ByteMove G) ByteMove.Reply := port (realCall β) realReply ByteMove.isOra (realFee φ)
def dutyPort : Port (Approvals.Call G) Approvals.Reply := port
  (fun x w => match x with | .inl y => w.fst = num 1 ∧ sized β y w.snd | .inr y => realCall β y w)
  (fun | .inl _ => sized (α := Option Unit) 8 | .inr y => realReply y) isOra
  fun | .inl _ => φ.move | .inr y => realFee φ y
end MoulinMajority.Counted.Cheaters
