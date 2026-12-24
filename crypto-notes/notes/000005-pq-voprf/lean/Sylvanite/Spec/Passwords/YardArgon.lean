import Sylvanite.Spec.Passwords.YardOffline
import Sylvanite.Spec.Lemmas.Math.Protocol.ConcreteSmall
import Sylvanite.Spec.Passwords.HardenArgon
/-!
The raid on the whole web server with Argon2id as a random function, for classical adversaries. From the corruption of
an exposed key each call of Argon2id by the adversary is a guess, and each answer counts two as in YardOffline.lean; hash
queries count nothing. The bounds are those of `Raid.Stretched` at `thief tenant A`, which plays the calls without
the hidden password, hashes for them as in Yard.lean and asks for their Argon2id values.
-/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model

section
variable (dear : Stretch → Bool)
/-- A record that can be read names `dear` costs. -/
def Stored (y : Option Bytes) : Prop := ∀ b ∈ y, ∀ r, Harden.Record.read.all b = .ok r → dear r.stretch

/-- The call brings no setting and plants no record with other costs. -/
def Op.costly : Op → Prop
  | .enrol c .. | .check c .. | .change c .. | .renew c .. => dear c.stretch
  | .plant _ y => Stored dear y
  | _ => True

/-- The same, and the adversary calls Argon2id at `dear` costs only. -/
def fine : Op ⊕ Arg → Prop := Sum.elim (Op.costly dear) (dear ·.1)
end

variable [Raid.Channel] (shape : Bytes → Option Shape) {Leak : Type} {M : Model Bytes H} (Γ : Played M Leak)
  (o : Oprf M Leak) (work : Budget → ℕ) (μ : (g T : ℕ) → ℝ≥0∞) (δ : (calls T : ℕ) → ℝ≥0∞) (β : Budget → ℝ≥0∞)

/-- `A` keeps to `b`, the fees of its calls add up to at most `m`, and it calls Argon2id at most `k` times. -/
def Spends {α} (A : Adv M Leak (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) α) (b : Budget) (m k : ℕ) : Prop :=
  Op.weights.stretched.Bounds A b ∧ Calls A (Sum.elim (Sum.elim Op.fee fun _ => 0) fun _ => 0) m ∧ Raid.Stretching A k

structure Stretched (thief : ∀ {α}, Bytes → Adv M Leak (Op ⊕ Arg) (SumR Op.Ans fun _ => Bytes) α →
    Adv M Leak (Raid.Op ⊕ Arg) (SumR Raid.Op.Ans fun _ => Bytes) α) : Prop where
  covers : ∀ α tenant (A : Adv M Leak _ _ α) b m k T, Spends A b m k →
    o.fits (Op.weights.count (b.playing m)) (Op.weights.extra (b.playing m)) T →
    o.Covers Raid.Op.weights.stretched (b.playing m) T (thief tenant A) ∧ Raid.Stretching (thief tenant A) (k + b.own)
  guessing : ∀ rates tenant g p A b m k T, Spends A b m k →
    let b := b.playing m
    let w := work (b.playing (k + b.own))
    o.fits (Op.weights.count b) (Op.weights.extra b) T →
    Γ (guessingOff shape rates tenant true g p).stretched A true ≤ p + μ (g + 1) w +
      o.at' Raid.Op.weights.stretched b T (Raid.guessing shape rates true g p).stretched (thief tenant A) + δ b.calls w + β b
  forging : ∀ rates tenant g p A b m k T, Spends A b m k →
    let b := b.playing m
    let w := work (b.playing (k + b.own))
    o.fits (Op.weights.count b) (Op.weights.extra b) T →
    Γ (forgingOff shape rates tenant true g p).stretched A true ≤ p + μ g w +
      o.at' Raid.Op.weights.stretched b T (Raid.forging shape rates true g p).stretched (thief tenant A) + δ b.calls w + β b

end Sylvanite.Pw.Yard
