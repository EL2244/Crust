import MoulinMajority.Counted.Forgery
import MoulinMajority.Counted.Witness.Library
/-! # Witnesses and controls for Forgery

No witness has a forged signature, a win at the caps of the concrete bound or beside a corrupt party, a break of a
key, or a win that queries an oracle. None runs a packed batch. None concerns the numbers, the prices, the reductions,
the premises, or the count itself, for which Cost.Statement.Controls has controls. -/
open Cost MoulinMajority.Counted.Witness MoulinMajority.ManyKeys
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Forgery.Witness
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Circuit
open Cost.Data (code)
open MoulinMajority.Counted (Caps)
open MoulinMajority.Counted.Witness (Hyps Opens Fits Inj)

abbrev Quantum (G : Setup) (α : Type) := Quantum.Attacker (Party G → Bytes) (Call G) Call.Reply α
/-- An adversary within the caps wins under both verdicts with a chance above 0: three honest parties make a key, and it
guesses the shares of one. -/
def Wins : Prop := ∃ (G : Setup) (k : Kit G) (D : Val → PMF ℤ) (Q : Quantum G Win), let x : Caps := ⟨85, 2 ^ 30, 1 / 2 ^ 1000⟩
  Hyps k D x ∧ (G.maxRuns ≤ 2 ^ 64 ∧ G.maxKeys ≤ 2 ^ 23 ∧ G.maxBatches ≤ 2 ^ 64 ∧ G.maxAttempts ≤ 2 ^ 60) ∧ Brief x Q.shadow ∧ Q.Caps Call.isOra 1 0 0 0 ∧
  (∀ i, Law.Calls Call.isOra (Q.shadow i) 0) ∧ ∀ b, 0 < win k (adversaryWins b) Q.shadow
/-- A quantum adversary that needs one query slot meets the premises. -/
def Slot : Prop := ∀ (G : Setup) (α : Type) [Data α] (a : α) (x : Caps), (code a).size ≤ x.B → ∃ Q : Quantum G α,
  Q.Caps Call.isOra 1 1 1 0 ∧ ¬ Q.Caps Call.isOra 1 0 1 0 ∧ Brief x Q.shadow ∧
  ∀ i, ¬ Law.Calls Call.isOra (Q.shadow i) 0 ∧ Leaves (· = a) (Q.shadow i)
/-- Each code is one to one. -/
def Apart : Prop := ∀ G : Setup, Inj (Call G) ∧ (∀ z : Call G, Inj z.Reply) ∧ ∀ n, Injective (digits (n := n))
/-- Each query lies in each register of its kind that holds its strings. A string of n bytes is a number of 8 n + 1 bits. -/
def Sites : Prop := ∀ (G : Setup) u v w, let fits (y : Bytes) (n : ℕ) := 8 * y.length + 1 ≤ n
  let lies (z : Call G) := (site z.kind u v w).Holds (code z)
  (∀ y, fits y u → lies (.h y) ∧ lies (.hash y)) ∧ (∀ r, 257 ≤ u → lies (.a r)) ∧
  (∀ s y, fits s u → fits y v → lies (.g s y)) ∧ ∀ key s y, fits key u → fits s v → fits y w → lies (.prf key s y)
/-- The shapes of answers hold each reply of an oracle. -/
def Answers : Prop := ∀ (G : Setup) (z : Call G), z.isOra → Leaves (fun r => (answer z.kind).Holds (code r)) z.read
/-- The library of the claims, at the prices y. -/
abbrev setting {G : Setup} (k : Kit G) (D : Val → PMF ℤ) (y : Prices) : Library := { Counted.library k D y with toll := toll y }
/-- The lent shapes hold the values of private oracles and the replies of the hash below. -/
def Lends : Prop := (∀ (G : Setup) (k : Kit G) D y below j t u, (lends below).out (some j) t = some u →
    ∀ v, t.Holds v → ∀ w ∈ ((setting k D y).law j v).support, u.Holds w) ∧ (∀ t, (lends false).out none t = none) ∧
  ∀ t u, (lends true).out none t = some u → ∀ x : Bytes, t.Holds (code x) → ∀ r : Out, u.Holds (code r)
/-- The lent shapes exist, and digits puts the low byte first. -/
def Gives : Prop := (∀ below t, (lends below).out (some 2) t = some (answer 1)) ∧
  (∀ below t, ∀ n < 2 ^ 32, (lends below).out (some 1) (.node t (.known (.num n))) = some (.bits n)) ∧
  (∀ w, (lends true).out none (.cell w (.known (.num 0)) (.known (.num 0))) = some (answer 0)) ∧
  ∀ n (s : Fin n → Fin 256) (i : Fin n), digits s / 256 ^ i.val % 256 = s i
/-- The shape that the layout gives holds each result of a run whose calls are codes. -/
def Sound : Prop := ∀ (G : Setup) (k : Kit G) D y a g c t v (z : Laid), t.Holds v → let E := setting k D y
  let sound {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] := Ends R' E (2 ^ 14) (fun _ _ => True) (run E c v) 0 →
    Ends R' E (2 ^ 14) (fun r _ => z.out.Holds r.1) (run E c v) 0
  (z ∈ lay (lends false) a g c t → sound (Ask.Reply (ι := Hosts k)) ∧ sound Nothing) ∧
  (z ∈ lay (lends true) a g c t → sound fun _ : Bytes => Out)
def Claims : Prop := (Opens ∧ Figure ∧ Fits) ∧ (Wins ∧ Slot) ∧ Hop.Meets ∧ (Counted.Witness.Apart ∧ Apart) ∧
  (Sites ∧ Answers) ∧ (Lends ∧ Gives) ∧ Sound
end MoulinMajority.Counted.Forgery.Witness
