import MoulinMajority.Counted.Combined
import MoulinMajority.Counted.Kept.Forgery
/-! # Majority Moulin: the combined claim against adversaries that keep states of a sponge

The claim is that of Counted/Combined, and each reduction is also Linked, with the premises of Kept/Forgery. -/
open Cost Cost.Circuit MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Combined MoulinMajority.Counted.Forgery
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Kept.Combined
open Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority Cost.Val MoulinMajority.Counted.Combined
open Cost.Data (code)
open Common (Nothing)
open MoulinMajority.ManyKeys (Hosts Ask)
open MoulinMajority.OnBytes (Aim)
open MoulinMajority.Counted (Caps)
open MoulinMajority.Counted.Cheaters (Prices searching Family)
variable {G : Setup} (x : Caps) (y : Cheaters.Prices) (E : Library)

/-- Costs, Kept and Wired as in Costed of Combined, with the chains. -/
def Linked (c : ℕ → ℕ) (A : Combined.Adversary G) (M : Reduction) (I' : Type) {Q' : Type} (R' : Q' → Type) (α' : Type) [Data I'] [Data Q']
    [∀ u, Data (R' u)] [Data α'] (below : Bool) : Prop :=
  ∃ (φ : Shape) (Φ : Val → ℕ) (C : ℕ → Chain), M.size + 16 * φ.text + text C ≤ c 0 ∧
  M.Costs I' α' R' E Combined.Call.isOra (2 ^ 14) (c 1 + c 2 * G.n + c 46 * (x.M + 1)) A (2 ^ 20 + 2 ^ 16 * G.n) (Combined.spent x y c G) fun s =>
    Combined.Kept (G := G) x E c R' M φ Φ s ∧ Links x E c R' below (fun z => code (.inl z : Combined.Call G)) C M φ s ∧
    ∀ j < 5, ∀ a ≥ (room x c).size, ∀ g u v w,
      Wired (lends below) a g M φ (.node (.known (num 0)) (site j u v w)) (fun d => units c a g j (u + v + w) (perms j d)) s
/-- One family of programs serves all searches, prices and adversaries, and is linked. -/
def Claims (c : ℕ → ℕ → ℕ) : Prop := Given fun G k x E => OnBytes.Caps k x.M → ∀ n < 2 ^ 256,
  ∃ F : Cheaters.Family, ∀ (z : ℕ → Search G) y A, let E := { searching z (E y.toPrices) y.ψ with toll := toll y.toPrices }
    Combined.Brief x A → Holds z k x y E n c F A ∧
    (∀ level, Linked x y E (c 0) A (F.kem level) (Hosts k → Bytes) (Ask.Reply (ι := Hosts k)) Bool false) ∧ ∀ κ < G.maxKeys,
      Linked x y E (c 1) A (F.mlwe κ) (Mat × Vec 6 Fq) Nothing Bool false ∧
      Linked x y E (c 2) A (F.sis κ) (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution true
end MoulinMajority.Counted.Kept.Combined
