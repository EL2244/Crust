import Common.Hops.Statement.Boxes
import Common.OracleGames.Statement.TellBoth
import Rime.Mldsa87.Proof.MarkSpec
/-! # A second bundle of gains on oracles

Gains of Common.Hops.Gains has the step to a function of small range in additive form alone, and hiding in one
direction. More holds that step in root form, the other direction of hiding, and the rule on marks of
Rime.Mldsa87.Proof.MarkSpec. The bounds of the stamped form read it. The bounds of the masked form read it only
through looks of Rime.Mldsa87.Proof.GainsLooksSpec. -/
open Rime.Lemmas.OneRound
noncomputable section
namespace Rime
open Classical Common
variable {I Q α : Type} {R : Q → Type}

/-- The other direction of hiding: under each relay with k calls for a call and n calls of its own, the chance in the
world false is near the chance in the world true. -/
def BackBy (o : Q → Bool) (p : Prog Q R α) (k n : ℕ) (μ x e : ℝ) : Prop := ∀ (Q' X : Type) (R' : Q' → Type) (Y : X → Type)
  (W : Relay R (Hide.Call.Reply R' Y)), W.Fits o (· matches .ask _) (fun c => !c matches .send _) p k n →
  Hide.Returns id (W.run p) μ x e
/-- What an adversary gains behind a relay with k calls for a call and n calls of its own: in the step to a range of M
values (partX and partE), in the other direction of hiding (backX and backE), and in the growth of a run on marks.
Fields that end in X and E are the two terms of Near. -/
structure More where
  (partX partE : (k n M : ℕ) → ℝ) (backX backE : (k n : ℕ) → ℝ → ℝ) (mark : (k n : ℕ) → ℝ)
namespace More
/-- The values for small range and for hiding are not negative, and the adversary A gains no more than they say. -/
def Bounds (w : More) (o : Q → Bool) (A : I → Prog Q R α) : Prop := ∀ k n : ℕ, let o' := Frame.mark o
  (∀ M, 0 < M → 0 ≤ w.partX k n M ∧ 0 ≤ w.partE k n M ∧ SmallRange.Resists o' (framed A) k n M (w.partX k n M) (w.partE k n M)) ∧
  ∀ μ, 0 ≤ μ → 0 ≤ w.backX k n μ ∧ 0 ≤ w.backE k n μ ∧ BackBy o' (framed A) k n μ (w.backX k n μ) (w.backE k n μ)
/-- A meets the rule on marks. It stands apart from Bounds, since it passes only layers with one call below for a call. -/
def Marks (w : More) (o : Q → Bool) (A : I → Prog Q R α) : Prop :=
  ∀ k n : ℕ, Mark.Resists (Frame.mark o) (framed A) k n (w.mark k n)
/-- The values for a classical program with at most q oracle calls. -/
def counted (q : ℕ) : More where
  partX _ _ _ := 0
  partE k n M := (k * q + n) * (k * q + n - 1) / 2 / M
  backX _ _ _ := 0
  backE k n μ := (k * q + n) * μ
  mark _ n := 2 * (q + n)
/-- The values for a quantum adversary with q quantum calls in d layers and h classical calls. partX counts a classical
call as a layer with one call. -/
def quantum (q d h : ℕ) : More where
  partX k n M := 2 * Real.pi * √(3 * (2 * k * q + (n + k * h)) / M) * (2 * k * √(d * q) + (n + k * h))
  partE _ _ _ := 0
  backX k _ μ := 2 * √(k * d * q * μ)
  backE k n μ := (n + k * h) * μ
  mark _ n := 8 * (√(d * q) + √(n + h) / 2) ^ 2
/-- The values for the program that a layer with profile c and n₀ calls of its own makes of an adversary with values w. -/
def under (w : More) (c : ℕ → ℕ) (n₀ : ℕ) : More where
  partX k n := w.partX (c k) (n + k * n₀)
  partE k n := w.partE (c k) (n + k * n₀)
  backX k n := w.backX (c k) (n + k * n₀)
  backE k n := w.backE (c k) (n + k * n₀)
  mark k n := w.mark (c k) (n + k * n₀)
/-- The values w for A give the values w' for B. For marks this needs a weight c k below 2 k at some k, which leaves room
for one call below. -/
def Gives {I' Q' α' : Type} {R' : Q' → Type} (w : More) (o : Q → Bool) (A : I → Prog Q R α) (c : ℕ → ℕ) (w' : More)
    (o' : Q' → Bool) (B : I' → Prog Q' R' α') : Prop :=
  (w.Bounds o A → w'.Bounds o' B) ∧ ((∃ k, c k < 2 * k) → w.Marks o A → w'.Marks o' B)
/-- The bundle passes through a layer with a profile and n₀ calls of its own. -/
def Passes : Prop := ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o' c A (w : More) n₀,
  L.Profile o o' c → Nonempty L.σ → L.Own o (onBelow o') A n₀ → w.Gives o A c (w.under c n₀) o' (L.run A)
/-- The same, for an adversary with N messages and a layer whose steps make at most m oracle calls below. -/
def Through : Prop := ∀ (I Q α I' Q' α' D : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o'
  (data : L.σ → D) ans c Inv (m N : ℕ) A (w : More), L.Reads o o' data ans c → L.Steps o (onBelow o') Inv m → Nonempty L.σ →
  Sends o A N → w.Gives o A c (w.under c (m * (N + 2))) o' (L.run A)
/-- Classical programs with q calls and quantum adversaries meet their values. The parts on marks take the rules of
Rime.Mldsa87.Proof.MarkSpec as premises. -/
def Meets : Prop := ∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool),
  (∀ (A : I → Prog Q R α) q, (∀ i, Law.Calls o (A i) q) → (counted q).Bounds o A ∧ (Mark.Counted → (counted q).Marks o A)) ∧
  ∀ (A : Quantum.Attacker I Q R α) q d h, A.Caps o 1 q d h →
    (quantum q d h).Bounds o A.shadow ∧ (Mark.MarkRule → (quantum q d h).Marks o A.shadow)
/-- The rule on marks itself, for a program that calls the marks. -/
def Marked : Prop := ∀ (I E : Type) [Fintype E] (B : I → Prog E (fun _ => Bool) Bool) (w : More),
  w.Marks (fun _ => true) B → ∀ i, Mark.Grows (Mark.val (B i)) (w.mark 1 0)
end More
end Rime
