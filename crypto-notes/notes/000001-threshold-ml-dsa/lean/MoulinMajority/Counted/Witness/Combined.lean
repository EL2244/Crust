import MoulinMajority.Counted.Combined
import MoulinMajority.Counted.Witness.Cheaters
import MoulinMajority.Counted.Witness.Forgery
/-! # Witnesses and controls for the combined claim

Both wins are chances above 0 and state no rate. No witness has a forged signature, a coordinator that moves a party,
calls a search or runs a batch, a claim that fails beside a corrupt party, a win by the events of levels 1 and 2, a
right side under 1, or a win that queries an oracle. None concerns the numbers, the prices, the reductions, the
premises, or the count itself. -/
open Cost MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Cheaters.Witness MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Witness MoulinMajority.ManyKeys MoulinMajority.OnBytes
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Combined.Witness
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Circuit
open Cost.Data (code)
open MoulinMajority.OnBytes (Aim)
open MoulinMajority.Counted (Caps)
open MoulinMajority.Counted.Witness (Hyps Opens Fits Inj)

abbrev Quantum (G : Setup) := Quantum.Attacker (Party G → Bytes) (Call G) Reply Aim
/-- An adversary within the caps replies to the coordinator and wins at each level, by an answer of H on which
SampleInBall runs out of bytes. -/
def Wins : Prop := ∀ (G : Setup) (k : Kit G) z n (x : Caps), 1 ≤ x.M → 2 ^ 20 ≤ x.B → ∃ Q : Quantum G,
  Brief x Q.shadow ∧ Q.Caps Call.isOra 1 0 0 0 ∧ (∀ i, Law.Calls Call.isOra (Q.shadow i) 0) ∧
  (∀ i, ¬ Law.Calls (· matches .inr (.inr _)) (Q.shadow i) 0) ∧
  ∀ level, 0 < (OnBytes.whole k level).chance (met k n (combined z Q.shadow))
/-- An adversary within the caps wins where no rare answer counts: three honest parties make a key, and it guesses the
shares of one. -/
def Fails : Prop := ∃ (G : Setup) (k : Kit G) (D : Val → PMF ℤ) (Q : Quantum G), let x : Caps := ⟨88, 2 ^ 31, 1 / 2 ^ 1000⟩
  Hyps k D x ∧ OnBytes.Caps k x.M ∧ Nonempty (Search G) ∧ Brief x Q.shadow ∧ Q.Caps Call.isOra 1 0 0 0 ∧
  (∀ i, Law.Calls Call.isOra (Q.shadow i) 0) ∧ ∀ z n level,
    0 < Game.chance ((Approvals.approvalLayer k fun o => tested o.1).comp (OnBytes.game k level)) (met k n (combined z Q.shadow))
/-- A quantum adversary that needs one query slot meets the premises. -/
def Slot : Prop := ∀ (G : Setup) (a : Aim) (x : Caps), (code a).size ≤ x.B → ∃ Q : Quantum G,
  Q.Caps Call.isOra 1 1 1 0 ∧ ¬ Q.Caps Call.isOra 1 0 1 0 ∧ Brief x Q.shadow ∧
  ∀ i, ¬ Law.Calls Call.isOra (Q.shadow i) 0 ∧ Leaves (· = a) (Q.shadow i)
/-- Each code is one to one. -/
def Apart : Prop := (∀ G : Setup, Inj (Call G) ∧ ∀ u : Call G, Inj (Reply u)) ∧ Cheaters.Witness.Apart ∧ Forgery.Witness.Apart ∧ Counted.Witness.Apart
/-- Each query lies in its register, under the tag 0. -/
def Sites : Prop := Forgery.Witness.Sites ∧ ∀ (G : Setup) (x : Call G), x.isOra → ∃ y : Forgery.Call G, x = .inl y ∧ x.kind = y.kind ∧
  ∀ u v w, (site y.kind u v w).Holds (code y) → (Shape.node (.known (.num 0)) (site x.kind u v w)).Holds (code x)
/-- The shapes of answers hold each reply of an oracle. -/
def Answers : Prop := ∀ (G : Setup) z (x : Call G), x.isOra → Leaves (fun r => (Forgery.answer x.kind).Holds (code r)) (x.read z)
/-- The library of the claims, at the searches z and the prices y. -/
abbrev setting {G : Setup} (k : Kit G) (D : Val → PMF ℤ) (z : ℕ → Search G) (y : Cheaters.Prices) : Library :=
  { searching z (Counted.library k D y.toPrices) y.ψ with toll := toll y.toPrices }
/-- The lent shapes hold the values of private oracles. -/
def Lends : Prop := Forgery.Witness.Lends ∧ ∀ (G : Setup) (k : Kit G) D z y below j t u, (lends below).out (some j) t = some u →
  ∀ v, t.Holds v → ∀ w ∈ ((setting k D z y).law j v).support, u.Holds w
/-- The shape that the layout gives holds each result of a run whose calls are codes. -/
def Sound : Prop := ∀ (G : Setup) (k : Kit G) D z y a g c t v (l : Laid), t.Holds v → let E := setting k D z y
  let sound {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] := Ends R' E (2 ^ 14) (fun _ _ => True) (run E c v) 0 →
    Ends R' E (2 ^ 14) (fun r _ => l.out.Holds r.1) (run E c v) 0
  (l ∈ lay (lends false) a g c t → sound (Ask.Reply (ι := Hosts k)) ∧ sound Nothing) ∧
  (l ∈ lay (lends true) a g c t → sound fun _ : Bytes => Out)
def Claims : Prop := (Opens ∧ Figure ∧ Fits) ∧ (Wins ∧ Fails ∧ Slot) ∧ Few ∧ Apart ∧ (Sites ∧ Answers) ∧
  (Lends ∧ Gives) ∧ Sound
end MoulinMajority.Counted.Combined.Witness
