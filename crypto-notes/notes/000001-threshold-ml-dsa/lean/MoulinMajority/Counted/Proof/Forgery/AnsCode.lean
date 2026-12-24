import Cost.Proof.Sound
import Quantum.Proof.WalkChainRuleCut
import Moulin.Counted.Absorb.Find
import Moulin.Counted.GameAAnswer
import Moulin.Counted.GameAOpen
import Moulin.Counted.MainLow
import Moulin.Counted.PhiKept
import Moulin.Counted.Stream.Ops
import Moulin.Counted.ToAllLead
import Moulin.Counted.ToAllMemberAnswer
import MoulinMajority.Counted.Proof.Forgery.Flat
import MoulinMajority.Counted.Proof.Programs.AnsKinds
import MoulinMajority.Counted.Proof.Programs.AnsShelf
import MoulinMajority.Counted.Proof.Programs.AnsTest
open Cost Moulin
noncomputable section
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 2100
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Forgery.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common Cost.Circuit Cost.Circuit.Ab'
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Ans (rest both' tailC tail Tied tied_iff)
open MoulinMajority.Counted.Programs.Ans renaming cut → cutN
open MoulinMajority.Counted.Programs.Ans renaming past → pastN

abbrev callAt (k : Code) : Code := .comp (.keep 1) (.comp k .fst)
abbrev topped (c : Code) (n : ℕ) : Code := ap .add c (.num (2 ^ n))
abbrev staged (fin keys : Code) : Code := .comp fin (.pair keys (.num 0))
abbrev hashC : Code := staged (topped (callAt .id) 512) (.pair (.pair (.num 3) (.pair (.num 0) (.pair (.num 0) rest))) (.num 512))
abbrev ownH : Code := staged (topped (callAt .id) 2048) (.pair (.pair (.num 1) rest) (.num 2048))
abbrev ownA : Code := .comp (.keep 2) rest
abbrev joinC (lo hi : Code) : Code := ap .add lo (ap .shl hi (.num 10240))
abbrev twoC : Code := joinC (callAt .fst) (callAt .snd)
abbrev prfC : Code := staged twoC (.pair (.pair (.pair (.num 5) rest) (.num 10240)) (.pair (.pair (.num 5) rest) (.num 268425216)))
abbrev tieK : Code := both' (ap .eq .fst (.num 7249175142880567716409634230464365)) (both' (ap .eq (ap .low .snd (.num 24)) (.num 514))
  (both' (ap .eq (ap .shr .snd (.num 1120)) (.num 1)) (.comp tailC (.pair (ap .low (ap .shr .snd (.num 536)) (.num 584)) (.num Moulin.P)))))
abbrev keysK : Code := .pair (.pair (.pair (.ite tieK (.num 2) (.num 4)) (.pair (.num 0) .id)) (.num 10240))
  (.pair (.pair (.num 4) (.pair (.num 0) .id)) (.num 268425216))
abbrev genK : Code := staged twoC (.comp keysK rest)
abbrev flag : Code := ap .low .snd (.num 1)
abbrev setX : Code := .ite (ap .eq (ap .shr rest (.num 6656)) (.num 1))
  (.comp (.op .get) (.pair (.comp .snd (.comp .snd (.comp .snd .snd))) (ap .low rest (.num 6657)))) (.num 0)
abbrev keyH : Code := .comp (topped (.ite flag (ap .shr .snd (.num 1)) (callAt (.pair (.pair (.num 0) .id) (.num 2048)))) 2048) (.pair rest setX)
abbrev sisH : Code := .comp (.ite flag (topped (ap .shr .snd (.num 1)) 2048) (.comp .ask (.comp .id .fst))) (.pair rest setX)
abbrev planted : Code := .comp .fst (.comp .snd (.comp .snd .snd))
abbrev plantA : Code := .ite (ap .eq rest (.comp .fst planted)) (.comp .snd planted) ownA

variable {α Q' Z : Type} {V : Z → Type} [Data Q'] (R' : Q' → Type) [∀ x, Data (R' x)] (E : Library) (π : Prices) (l : ℕ → ℕ)
  (e : Z → ℕ × Val) (f : (z : Z) → Val → V z) (t : Val)
def Does [Data α] (z : Val) (p : Prog (Q' ⊕ Z) (Two R' V) α) (c : Code) (j : ℕ) : Prop :=
  ∃ n, Cost.Ex E 0 (Port.low E R' (2 ^ 14) e f) (pair z t) p (sized (2 ^ 29)) c n ∧ n + 60 + z.size ≤ steps π l j z.size
def Lays (below : Bool) (b : ℕ) (T : Shape) (c : Code) (j : ℕ) : Prop := ∀ a ≥ b, ∀ g u v w,
  ∃ x ∈ lay (lends below) a g c (.node (site j u v w) T), ∀ d, x.pre + (x.back d).1 + 60 ≤ units l a g j (u + v + w) (perms j d)
def dig {n : ℕ} : Cost.Rep (Fin n → Fin 256) := fun u w => w = num (digits u)
def part : (p : Part) → Cost.Rep p.Ans | .hash => dig | .low => dig | .high => dig
def byLength (g ℓ : ℕ) : ℕ := g * (ℓ / 1088)
def Keeps (p : Prog (Q' ⊕ Z) (Two R' V) α) (r : Cost.Rep α) (v : Val) (n : ℕ) : Prop := ∀ ℓ, v.size ≤ ℓ + 1088 →
  Cost.Ex E 0 (Port.low E R' (2 ^ 14) e f) v p r (.keep 1) (2 * v.size + n + ((n / 1088 + 2) * π.g + byLength π.g ℓ))
def Row (j : ℕ) (r : List ℕ) : Prop := ∀ i : Fin 16, l (48 + 16 * j + i) = r.getD i 0
variable {l} {j s₀ s₁ s₂ u₀ u₁ r₀ r₁ r₂ r₃ c₀ c₁ c₂ p₀ p₁ p₂ k : ℕ} (h : Row l j [s₀, s₁, s₂, u₀, u₁, r₀, r₁, r₂, r₃, c₀, c₁, c₂, p₀, p₁, p₂, k])
include h
theorem Row.units (a g ℓ p : ℕ) : Forgery.units l a g j ℓ p = u₀ + u₁ * ℓ + (if ℓ < k then 0 else (r₀ + r₁ * min ℓ r₂ + r₃ * a) * a) +
    (if 2 < j ∧ 9 < p then 2 else 1) * (c₀ * g + c₁ * g * ((ℓ + c₂) / 1088)) + (p₀ + p₁ * a + p₂ * g) * (p - 1) := by
  have at' (i : Fin 16) (k : ℕ) (e : k = 48 + i := by rfl) : l (k + 16 * j) = _ := (congrArg l (by omega)).trans (h i)
  unfold Forgery.units; dsimp only
  simp only [at' 3 51, at' 4 52, at' 5 53, at' 6 54, at' 7 55, at' 8 56, at' 9 57, at' 10 58, at' 11 59, at' 12 60, at' 13 61, at' 14 62, at' 15 63]
  rfl
omit h

instance gt_tail {L : Lent} {a g : ℕ} : Gt' L a g tailC (node (Ab'.nat 584 0) (kn (num Moulin.P))) (Ab'.nat 1 1) 3000 :=
  (Gt'.into (by unfold tailC; infer_instance) (nat_le (by decide +kernel) (by decide +kernel))).le (by decide +kernel)
def tieP (w y : ℕ) (head : Prop) : Prop := w = 7249175142880567716409634230464365 ∧ head ∧ pastN y 1120 = 1 ∧ tail (cutN (pastN y 536) 584) Moulin.P
theorem tieP_iff (w y : Bytes) : tieP (Cost.pack w) (Cost.pack y) (cutN (Cost.pack y) 24 = 514) ↔ rowAt w y ≠ none := by
  have e : Cost.pack w = Cost.pack (label "tie") ↔ w = label "tie" := ⟨Programs.Ans.pack_inj, fun e => e ▸ rfl⟩
  have b : pastN (Cost.pack y) 1120 = 1 ↔ bitsOf (Cost.pack y) = 1121 := by
    have h1 := @Nat.size_le (Cost.pack y) 1121; have h2 := @Nat.lt_size 1120 (Cost.pack y)
    unfold pastN bitsOf; omega
  rw [tieP, ← show Cost.pack (label "tie") = 7249175142880567716409634230464365 by decide +kernel, e, b, rowAt]
  have := tied_iff y
  unfold Tied at this
  split_ifs with c <;> tauto
theorem rowAt_some {w y x} (h : rowAt w y = some x) : pieceAt (.tie x.1 x.2.1 x.2.2) = spot 2 (num 0) (code w) (code y) 10240 := by
  unfold rowAt at h
  split_ifs at h with e
  cases h
  simp only [pieceAt, ← e.2.choose_spec, ← e.1]
end MoulinMajority.Counted.Forgery.Ans
