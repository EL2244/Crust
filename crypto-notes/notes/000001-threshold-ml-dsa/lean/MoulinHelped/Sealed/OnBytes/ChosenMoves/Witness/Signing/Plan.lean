import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Statement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Kept
import MoulinHelped.Sealed.OnBytes.Keys.Witness.TestProof
import MoulinHelped.Sealed.OnBytes.Keys.Witness.SignsRun
import MoulinHelped.Sealed.OnBytes.Keys.Witness.WonProof
/-! # The plan of the runs that store and sign -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen

abbrev kem : MoulinHelped.Kem := MoulinHelped.ByteMove.Wit.plainKem
abbrev W : Wire Tri := wire kem Tri
abbrev parts : List Bytes := Keys.Making.Seen.parts
theorem parts_eq : parts = [text "moulin-h-1", [1], [0], zeros 64, counted [1, 2, 3], [], text "sealed"] := Keys.Making.Seen.parts_eq
/-- The bytes of the committee. -/
abbrev roster : Bytes := site.bytes pk
/-- The answers to party i, whose pair keys and hedge are 0. -/
structure Calm (γ : (z : OnBytes.Oracle Tri) → OnBytes.Oracle.Ans Tri z) (T : Table Tri) (i : Sit) (a : (x : Wish Tri) → x.Ans) : Prop where
  (old : ∀ (κ : Ring Tri) x, κ.new = ∅ → a (.old κ x) = Run.asks γ i x) (cts : ∀ c, a (.cts c) = (0 : Dig))
  flow : ∀ j h out, a (.flow j h 0 out ∅) = if out then T i j else T j i
  (wide : ∀ s th, a (.wide s th) = (0 : Vals)) (cohort : ∀ y ρ, a (.cohort y ρ) = (0 : Rear))
abbrev Board := Config (onBytes kem Tri)
abbrev rule : Model (onBytes kem Tri) := .static fun c => c.T - 1
/-- Nobody is corrupt, spare keys and hedges are 0, the machines know the keys, each secret that a machine made and each byte that it noted is 0, and it keeps the bytes of the committee. -/
structure Clear (c : Board) : Prop where
  (clean : ∀ i, ¬ c.log.Corrupt i) (zero : ∀ i, (c.state i).1.1.1 = (0, 0)) (pk : ∀ i, (c.state i).1.2.pk = pk)
  (made : ∀ i, ∀ y ∈ (c.state i).1.2.made, y.2 = 0) (tops : ∀ i, ∀ y ∈ (c.state i).2.1, y.2 = zeros 2)
  (homed : ∀ i, Homed i roster (c.state i).1.1.2) (kept : ∀ i, (c.state i).2.2 = keptOf roster (c.state i).1.1.2)
def start : Board := ⟨⟨([], ()), []⟩, fun i => ((((0, 0), {}), { seed := seed i, pk := pk }), [], []), pk⟩
def opening : Bid := .open 0 (encode parts) 0 0 none roster []
def batching : Bid := .open 1 (encode partsB) 0 0 none [] []
/-- The order that a move of the network gives. -/
def orderOf : Bid → Order Tri | .open p .. => .start p tK (2 ^ 64, 0) parts (roster, roster) | .copy p p' => .copy p p' | .feed p y => .feed p y | .file p .. => .copy p p
def orderBy (key : KeyInfo) : Command (types Tri Unit) ⊕ Bid → Command (types Tri Unit) ⊕ Order Tri
  | .inr (.open 1 ..) => .inr (.start 1 (tb key) (2 ^ 64 * 2, 0) partsB (roster, roster)) | x => x.map id orderOf
/-- The moves of the two runs. -/
def May (key : KeyInfo) (c : Board) (i : Sit) (x : Command (types Tri Unit) ⊕ Bid) : Prop := x = .inr opening ∨ (∃ p y, x = .inr (.feed p y) ∧ ∀ k z, y = .sign k z → ((decodeParts z).getD []).length ≠ 3) ∨
  x = .inr batching ∧ key.committee = 0 ∧ (∃ y, (c.state i).1.1.2.named.lookup (zeros 64) = some (key, y)) ∨ (∃ r, x = .inl r) ∧ ∀ t, ¬ c.log.Started i 0 t
/-- A step of the game is the step of the desk at the answers a. -/
def Follows (key : KeyInfo) (o : (z : Octet Tri) → Octet.Ans Tri z) (a : (i : Sit) → (x : Wish Tri) → x.Ans) : Prop :=
  ∀ (c : Board) i x, Clear c → May key c i x → let y := eval (a i) ((c.state i).1.1.2.step i W (orderBy key x))
    ∃ u v, let c' : Board := ⟨c.log.add (.step i 0 x y.1 []), update c.state i ((((0, 0), y.2), u), v), c.shared⟩
      eval o (rule.answer (.step i 0 x) c) = (some (y.1, []), c') ∧ Clear c'
/-- Some table answers each party calmly. -/
def TablePart : Prop := ∀ g T T' (key : KeyInfo), ∃ f e, ∀ m, ∃ γ, ∃ a : (i : Sit) → (x : Wish Tri) → x.Ans, Valued γ g T T' ∧ (∀ i, Calm γ T i (a i)) ∧
  (∀ p : Prog (Threshold.Move (onBytes kem Tri)) Threshold.Move.Reply Unit,
    eval (tableAt g f e m) (p.serve rule.answer start) ∈ (fixed (tableAt g f e m) (rule.play Tri.corrupt fun _ => p)).support) ∧ Follows key (tableAt g f e m) a
theorem asking_eq {α : Type} (own) (p : PostCommit Tri α) : asking own p = Keys.asking own p := by
  induction p with
  | ask x k ih => cases x <;> simp only [asking, Keys.asking, ih]
  | _ => rfl
theorem onward_eq : @onward Tri = @Keys.onward Tri := by
  funext t m a p; unfold onward Keys.onward; rw [asking_eq]
theorem replied_eq (i : Sit) (t m v rid w r handed tags) : replied i t m v rid w r handed tags = Keys.replied i t m v rid w r handed tags := by
  unfold replied Keys.replied entered Keys.entered; rw [onward_eq]; rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
