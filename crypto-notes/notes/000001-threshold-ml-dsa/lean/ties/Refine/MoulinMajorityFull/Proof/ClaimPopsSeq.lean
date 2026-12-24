import Refine.MoulinMajorityFull.Proof.ClaimFedOn
import Refine.MoulinMajorityFull.Proof.ClaimStopsSource
import Refine.MoulinMajorityFull.Proof.CodeMath
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.Witness.Runs.Pass
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

def SecStep (x : SecretCall G) (n : ℕ) (b : Option ℕ) (K : ℕ → Option ℕ → Prop) : Prop := match x with
  | .source => 1 ≤ n ∧ K (n - 1) (some (2 ^ 25))
  | .wideMask => 1 ≤ n ∧ K (n - 1) (some (2 ^ 25 - 64))
  | .nonce | .seed => ∃ c, b = some c ∧ 64 ≤ c ∧ K n (some (c - 64))
  | .enc _ => ∃ c, b = some c ∧ 32 ≤ c ∧ K n (some (c - 32))
  | .ask f => isSource (.inr f) = false ∧ K n b
  | _ => K n b
def SS {Z : Type} {V : Z → Type} : ℕ → Option ℕ → Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) α → Prop
  | _, _, .ret _ => True
  | n, b, .draw d k => ∀ x ∈ d.support, SS n b (k x)
  | n, b, .ask (.inr _) k => ∀ r, SS n b (k r)
  | n, b, .ask (.inl x) k => SecStep x n b fun n' b' => ∀ r, SS n' b' (k r)

def VaultStep (x : Vault G) (n : ℕ) (b : Option ℕ) (K : ℕ → Option ℕ → Prop) : Prop := match x with
  | .sec y _ => SecStep y n b K
  | .step .. => 1 ≤ n ∧ K (n - 1) (b.map (min · (2 ^ 25 - 64)))
  | _ => K n b
def SSV : ℕ → Option ℕ → Prog (Vault G) Vault.Reply α → Prop
  | _, _, .ret _ => True
  | n, b, .draw d k => ∀ x ∈ d.support, SSV n b (k x)
  | n, b, .ask x k => VaultStep x n b fun n' b' => ∀ r, SSV n' b' (k r)

def Room (k : Kit G) (b : Option ℕ) (s : ((safeFed k).comp (kemGame k)).σ) : Prop := ∀ c, b = some c → s.1.1.pos + c ≤ 2 ^ 25

theorem secStep_mono {x : SecretCall G} {n : ℕ} {b : Option ℕ} {K K' : ℕ → Option ℕ → Prop} (h : SecStep x n b K)
    (u : ∀ n' b', K n' b' → K' n' b') : SecStep x n b K' := by
  cases x <;> first
    | exact ⟨h.1, u _ _ h.2⟩
    | (obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, u _ _ hk⟩)
    | exact u _ _ h
theorem ss_map {Z : Type} {V : Z → Type} (f : α → β) :
    ∀ (p : Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) α) {n : ℕ} {b : Option ℕ}, SS n b p → SS n b (f <$> p) := by
  intro p
  induction p with
  | ret a => intro n b _; trivial
  | draw d k ih => intro n b h; exact fun x hx => ih x (h x hx)
  | ask q k ih =>
    intro n b h
    rcases q with x | z
    · exact secStep_mono (K := fun n' b' => ∀ r, SS n' b' (k r)) h fun n' b' hk r => ih r (hk r)
    · exact fun r => ih r (h r)
end Refine.MoulinMajorityFull
