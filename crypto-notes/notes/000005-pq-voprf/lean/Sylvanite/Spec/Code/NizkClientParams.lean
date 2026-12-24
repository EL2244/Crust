import Sylvanite.Spec.Code.Hashing
import Sylvanite.Spec.Ext
import Sylvanite.Spec.Code.RingDefs
import Sylvanite.Spec.Nizk.Wire
import Sylvanite.Spec.Nizk.Key
import Sylvanite.Spec.Math.Nizk.Client
import Sylvanite.Gen.T.Params
/-!
When a Rust suite describes a client configuration: `ClNum` for its numbers and `ClAgrees` for the whole
configuration.
-/
open Aeneas Aeneas.Std sylvanite_core Finset
namespace Sylvanite.Impl
open Nizk

/-- The numbers of the Rust suite `s` are those of `P` and of a client configuration, and small enough
for the code. -/
def ClNum (s : params.Suite) (N n m G τe L q logN μ k nr l η g e J₀ J₁ T₀ T₁ zb₀ zb₁ bits B : ℕ) : Prop :=
  (s.deg.val = N ∧ s.n.val = n ∧ s.m.val = m ∧ s.cts.val = G ∧ s.tau.val = τe + 1 ∧ s.weight.val = L ∧
    s.q.val = q) ∧
  (s.client.log_d.val = logN ∧ s.client.mu.val = μ ∧ s.client.k.val = k ∧ s.client.rows.val = nr ∧
    s.client.ell.val = l ∧ s.client.eta.val = η ∧ s.client.grind.val = g ∧ s.e.val = e) ∧
  (s.j1.val = J₀ ∧ s.j2.val = J₁ ∧ s.t1_sq.val = T₀ ∧ s.t2_sq.val = T₁ ∧ s.zb1.val = zb₀ ∧ s.zb2.val = zb₁) ∧
  (N ≤ 1024 ∧ n ≤ 16 ∧ m ≤ 16 ∧ G ≤ 16 ∧ τe ≤ 1 ∧ L < q ∧ s.prim.val < q ∧ s.beta.val < q) ∧
  (logN ≤ 16 ∧ 4 * (k + l + 1) ≤ 2 ^ logN ∧ μ ≤ 11 ∧ k ≤ 2 ^ 10 ∧ nr + e + e ≤ 2 ^ 12 ∧ l ≤ 2 ^ 8 ∧ η ≤ 2 ^ 8 ∧
    g < 64 ∧ 1 ≤ e ∧ e ≤ 8) ∧
  (8 ∣ J₀ ∧ 8 ∣ J₁ ∧ J₀ ≤ 2 ^ 10 ∧ J₁ ≤ 2 ^ 10 ∧ 1 ≤ zb₀ ∧ 1 ≤ zb₁ ∧ zb₀ < 64 ∧ zb₁ < 64 ∧ 2 ^ zb₀ < q ∧ 2 ^ zb₁ < q) ∧
  (G * (n + m + τe * m) * N ≤ 2 ^ 15 ∧ G * (2 * n + 2 * ((τe + 1) * m) + τe * m) * N ≤ 2 ^ 17 ∧
    2 ^ (bits - 1) ≤ q ∧ q < 2 ^ bits ∧ B ≤ 2 ^ 64)

instance (s N n m G τe L q logN μ k nr l η g e J₀ J₁ T₀ T₁ zb₀ zb₁ bits B) :
    Decidable (ClNum s N n m G τe L q logN μ k nr l η g e J₀ J₁ T₀ T₁ zb₀ zb₁ bits B) := by
  unfold ClNum; infer_instance

/-- The Rust suite `s` describes the client configuration `c`. -/
structure ClAgrees (s : params.Suite) {P : Params} {e : ℕ} [NeZero e] {β : ZMod P.q}
    [Fact (Irreducible (Polynomial.X ^ e - Polynomial.C β))] (c : ClientCfg P (Kx e β)) : Prop where
  num : ClNum s P.N P.n P.m P.G P.e P.L P.q c.logN c.μ c.k c.nr c.l c.η c.g c.e c.J₀ c.J₁ c.T₀ c.T₁
    c.zb₀ c.zb₁ c.bits c.B
  e_eq : c.e = e
  beta : (s.beta.val : ZMod P.q) = β
  psi : c.ψ = (s.prim.val : ZMod P.q) ^ ((P.q - 1) / 2 ^ (c.logN + 1))
  basis : HEq c.basis (Kx.basis e β)
  ok : c.Ok

end Sylvanite.Impl
