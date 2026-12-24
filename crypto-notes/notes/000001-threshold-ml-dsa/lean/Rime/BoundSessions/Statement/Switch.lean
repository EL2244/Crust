import Rime.BoundSessions.Statement.Claims
/-! # Bound sessions as a switch

One text of the bounds for both forms. With the switch off, the games and right sides are those of the masked form. -/
open Rime.Bound Rime.BoundSessions.Whole Rime.Encoding Rime.Recorded Rime.Whole
noncomputable section
namespace Rime.BoundSessions.Switch
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Keygen (Pos)
open Rime.Bound (Choice)
export Rime.Model (setting Tests Keys Counts Output Wired)
variable {ρ : Row} {W : World ρ.n}

/-- The games and right sides of one form. -/
structure Form (ρ : Row) (W : World ρ.n) where
  (Call : Type) (Answer : Call → Type) (isOra : Call → Bool)
  (game : Win → Game (Keys ρ W) Answer (Forgery (setting ρ W))) (four : Game (Keys ρ W) Answer (Forgery (setting ρ W)))
  (terms : PieceSet (setting ρ W) → Choice → Win → Fin ρ.n → (Keys ρ W → Prog Call Answer (Forgery (setting ρ W))) → Gains → ℕ → ℝ)
  (Face : Type 1) (O : Face → Type) (Rep : (Φ : Face) → O Φ → Type)
  (typed : Face) (bytes : Wire (setting ρ W) → Bool → Face) (both : Wire (setting ρ W) → Face) (Move : Type) (Reply : Move → Type)
  (chance : Tests → (Φ : Face) → Counts → Prop → Bool → (Keys ρ W → Prog (O Φ ⊕ Move) (Two (Rep Φ) Reply) (Output ρ W)) → ℝ)
  (onTyped : PieceSet (setting ρ W) → Fin ρ.n → Choice → Bool →
    (Keys ρ W → Prog (O typed ⊕ Move) (Two (Rep typed) Reply) (Output ρ W)) → Gains → ℕ → ℝ)
  (onBytes : PieceSet (setting ρ W) → Fin ρ.n → Choice → Bool → ∀ w whole,
    (Keys ρ W → Prog (O (bytes w whole) ⊕ Move) (Two (Rep (bytes w whole)) Reply) (Output ρ W)) → Gains → ℕ → ℝ)
  (onBoth onFewest : PieceSet (setting ρ W) → Fin ρ.n → Choice → Bool → ∀ w,
    (Keys ρ W → Prog (O (both w) ⊕ Move) (Two (Rep (both w)) Reply) (Output ρ W)) → Gains → ℕ → ℝ)
/-- The switch: the masked form at false, and bound sessions at true. -/
def form (ρ : Row) (W : World ρ.n) : Bool → Form ρ W
  | false => ⟨Rime.Call (Rime.Masked.signer ρ W), Rime.Call.Reply, Rime.Call.isOra, Rime.game (Rime.Masked.signer ρ W),
      Rime.Recorded.game (Rime.Masked.signer ρ W) Released, termsMasked Rime.Keygen.solvers, Rime.Model.Face (Rime.Masked.signer ρ W),
      (·.O), (·.Rep), Rime.Model.typed _, fun w => Rime.Model.bytes (Rime.Whole.codeMasked w),
      fun w => Rime.Model.both (Rime.Whole.codeMasked w), Rime.Model.Move ρ W, Rime.Model.Move.Reply, Rime.Model.chance,
      Rime.Model.onTyped, fun C' ld y weak _ _ => Rime.Model.onBytes C' ld y weak,
      fun C' ld y weak _ => Rime.Model.onBoth C' ld y weak, fun C' ld y weak _ => Rime.Model.onFewest C' ld y weak⟩
  | true => ⟨Call (Masked.signer ρ W), Call.Reply, Call.isOra, game (Masked.signer ρ W),
      Recorded.game (Masked.signer ρ W) Released,
      Bound.termsMasked Keygen.solvers, _root_.Rime.BoundSessions.Model.Face (Masked.signer ρ W), (·.O), (·.Rep), _root_.Rime.BoundSessions.Model.typed _,
      fun w => _root_.Rime.BoundSessions.Model.bytes (Whole.codeMasked w), fun w => _root_.Rime.BoundSessions.Model.both (Whole.codeMasked w), Model.Move ρ W, Model.Move.Reply,
      Model.chance, Model.onTyped, fun C' ld y weak _ _ => Model.onBytes C' ld y weak,
      fun C' ld y weak _ => Model.onBoth C' ld y weak, fun C' ld y weak _ => Model.onFewest C' ld y weak⟩
abbrev Meets := ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop
variable (b : Bool)
/-- The bounds in the inner game on typed oracles, for the adversaries and gains that meet P. -/
def Inner (P : Meets) : Prop := EachMasked fun ρ W C' ld x => let φ := form ρ W b
  ∀ A v N, P φ.isOra A v → Sends φ.isOra A N → (∀ c, (φ.game c).chance A ≤ φ.terms C' x c ld A v N) ∧
    φ.four.chance A ≤ φ.terms C' x .released ld A v N + max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))
/-- The bounds in the forgery game on each face, for the adversaries and gains that meet P. -/
def Core (P : Meets) : Prop := EachMasked fun ρ W C' ld y => let φ := form ρ W b
  ∀ (x : Tests) (k : Counts) weak (v : Gains) N, x.Ok ρ → k.Under W →
    (∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N → φ.chance x φ.typed k False weak A ≤ φ.onTyped C' ld y weak A v N) ∧
    ∀ w, Wired w → (∀ whole A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      φ.chance x (φ.bytes w whole) k False weak A ≤ φ.onBytes C' ld y weak w whole A v N) ∧
    ∀ A, P Sum.isLeft A v → Sends Sum.isLeft A N →
      φ.chance x (φ.both w) k False weak A ≤ φ.onBoth C' ld y weak w A v N ∧
      φ.chance x (φ.both w) k True weak A ≤ φ.onFewest C' ld y weak w A v N
def gains : Meets := fun o A v => Pos v ∧ v.Bounds o A
def counts : Meets := fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def slots : Meets := fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
def Bound : Prop := Inner b gains ∧ Core b gains
def Counted : Prop := Inner b counts ∧ Core b counts
def Quantum : Prop := Inner b slots ∧ Core b slots
/-- With the switch off, the games, the right sides and the bounds are those of the masked form. -/
def Off : Prop := (∀ ρ W, (form ρ W false).game = Rime.game (Rime.Masked.signer ρ W) ∧
    (form ρ W false).chance = Rime.Model.chance ∧ (form ρ W false).terms = termsMasked Rime.Keygen.solvers) ∧
  Core false gains = Rime.Model.Bound ∧ Core false counts = Rime.Model.Counted ∧ Core false slots = Rime.Model.Quantum ∧
  (Inner false gains ↔ EachMasked fun _ _ C' ld x => ∀ A v N, Pos v → v.Bounds Rime.Call.isOra A → Sends Rime.Call.isOra A N →
    UnderMasked C' ld x A v N)
/-- The bounds hold at both settings of the switch, with identity keys in the game with named rnd. -/
def Claims : Prop := Off ∧ ∀ b, Bound b ∧ Counted b ∧ Quantum b
end Rime.BoundSessions.Switch
