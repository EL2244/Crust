import TCB.Claim
import Spec.Real
import Proof.Twin.Fips202
/-! # The claims for the round function of FIPS 202 -/
namespace PQ

theorem Blind.steady {P R api} (h : Blind P R api) (π : Perm) {X Λ} (k : ∀ f μ, R π f μ → Obeys X f μ ∧ Shows Λ f μ) {f μ} (a : api π f μ) (g)
    (like : Like μ.sig g) : Steady P X Λ f { μ with sig := g } :=
  let ⟨shown, h⟩ := h; ⟨fun n x s => shown f g n x s (μ.view s), h π X Λ k f μ a g like⟩

namespace Build
variable (B : Build)

def Real (api : String → Meaning → Prop) : Prop :=
  ∃ (P : Bytes → Prop) (C : Bytes → Bytes → Prop) (R : String → Meaning → Prop),
    (∀ f μ, R f μ → B.Backs P C f μ) ∧ (∀ e ∈ Top.called B.text, B.Stands P C e.1 e.2) ∧ Consistent R ∧
    ∀ X Λ, (∀ f μ, R f μ → Obeys X f μ ∧ Shows Λ f μ) →
      ∀ f μ, api f μ → ∀ g, Like μ.sig g → Steady (Top.linked B.text) X Λ f { μ with sig := g }

theorem Proved.real {B : Build} {api} (h : B.Proved api) : B.Real (api Spec.Keccak.real) :=
  let ⟨P, C, R, a, b, c, d⟩ := h; ⟨P, C, R.at _, a, b, c _, fun _ _ k _ _ a => d.steady _ k a⟩

end Build

end PQ
